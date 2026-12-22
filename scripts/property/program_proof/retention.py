"""Certify, retain and audit proof-only packages without persistent certificates.

Before pruning, sealed worker evidence binds sources and input snapshots to the
compilation. After pruning, kernel checks establish the theorem about CaseData.vo;
they cannot reconstruct external P4 provenance or arbitrary source/object equality.
"""
from __future__ import annotations

from dataclasses import dataclass, field
import json
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import time
from typing import Callable, Iterable, Mapping

from . import evidence, shared_spec
from .coq import _sha256, flags
from .process_tree import OwnershipError, ProcessTree


RUN_NAME = re.compile(r'program-proof\.(p4bench_[0-9a-f]{12})\.[A-Za-z0-9_-]+\Z')
LEGACY_IDS = frozenset(('3d20bdf0d049', '4f260b9c8c06', '850e2a91612e', 'd5d94af1ff33'))
LEGACY_NAME = re.compile(r'program-proof\.p4c_([0-9a-f]{12})\.[A-Za-z0-9_-]+\Z')
REQUIRED = {'TraceData', 'CaseData', 'ReplayTactics', 'ProgramProof', 'GoalCheck'}
RESOURCE_ENV = {'JOBS': '1', 'OPAMJOBS': '1', 'PYTHONDONTWRITEBYTECODE': '1'}


class CheckInterrupted(ValueError):
    """A command deadline/cancellation was handled and its owned tree reaped."""


@dataclass(frozen=True)
class RetainedGoal:
    case_id: str
    initial_fresh: int
    final_fresh: int
    outcome_kind: str

    def as_goal(self) -> evidence.Goal:
        return evidence.Goal('Program_ok_eval', 'case_input',
                             {'Success': 'case_expected', 'Unmatch': '', 'Error': 'case_error'}[self.outcome_kind],
                             self.initial_fresh, self.final_fresh,
                             self.case_id + '_Program_ok', self.outcome_kind)


@dataclass(frozen=True)
class RetainedProof:
    path: Path
    goal: RetainedGoal
    mode: str
    kernel_checked: bool
    qualified_checked: bool


@dataclass(frozen=True)
class ResumeScan:
    retained: dict[str, RetainedProof]
    requeue: frozenset[str]


@dataclass
class RetentionContext:
    translation: evidence.TranslationBundle
    cache: Path
    manifest_sha256: str
    proofs_root: Path
    staging_root: Path
    cases: dict[str, dict]
    timeout: int
    coq_env: Path
    paths_unit: str
    dependency_unit: str
    includes: tuple[str, ...] | None
    cancel_requested: Callable[[], bool] | None = None
    deadline: float | None = None
    protected: dict[Path, dict[str, str]] = field(default_factory=dict)
    protected_dirs: dict[Path, frozenset[str]] = field(default_factory=dict)
    legacy_names: frozenset[str] = frozenset()
    recovery: set[Path] = field(default_factory=set)
    approved_prune: dict[Path, dict[str, str]] = field(default_factory=dict)
    certified: dict[Path, dict[str, str]] = field(default_factory=dict)


def _reject_links(path: Path) -> None:
    for child in [path, *path.rglob('*')]:
        mode = child.lstat().st_mode
        if not (stat.S_ISREG(mode) or stat.S_ISDIR(mode)):
            raise ValueError(f'nonregular proof evidence: {child}')


def _snapshot(path: Path) -> dict[str, str]:
    _reject_links(path)
    return {str(p.relative_to(path)): _sha256(p) for p in path.rglob('*') if p.is_file()}


def _directories(path: Path) -> frozenset[str]:
    return frozenset(str(p.relative_to(path)) for p in path.rglob('*') if p.is_dir())


def _protect(ctx: RetentionContext, path: Path) -> None:
    ctx.protected[path] = _snapshot(path)
    ctx.protected_dirs[path] = _directories(path)


def _pure(path: Path) -> bool:
    return {p.name for p in path.iterdir()} == {'proof'}


def _retained_candidate(path: Path) -> bool:
    """Auxiliary files distinguish an interrupted prune from retained artifacts.

    A v/vo-only package with bad pairs is still audited, never silently deleted:
    without old metadata it could be a damaged completed package.
    """
    proof = path / 'proof'
    return _pure(path) and proof.is_dir() and not proof.is_symlink() and all(
        p.is_file() and not p.is_symlink() and p.suffix in ('.v', '.vo') for p in proof.iterdir())


def _unit(bundle: evidence.TranslationBundle, pattern: str) -> str:
    found = [p.stem for p in sorted((bundle.spec_dir / 'Generated').glob('InductiveRelations_*.v'))
             if re.search(pattern, p.read_text(), re.M)]
    if len(found) != 1:
        raise ValueError('missing or ambiguous Program_ok translation unit')
    return found[0]


def _state_directory(path: Path) -> Path:
    path = Path(os.path.abspath(path))
    state = evidence.STATE.resolve()
    if path == state or not path.is_relative_to(state) or path.resolve() != path:
        raise ValueError('retention path must be target-owned nonsymlink ignored state')
    if not path.is_dir():
        raise ValueError('retention directory does not exist')
    return path


def initialize_context(translation: evidence.TranslationBundle, cache: Path,
                       proofs_root: Path, staging_root: Path,
                       cases: Iterable[dict] | Mapping[str, dict], timeout: int = 1800, *,
                       baseline: Mapping[str, dict[str, str]] | None = None,
                       includes: Iterable[Path] | None = None) -> RetentionContext:
    """Validate the fixed cache once; retain all protection state only in memory."""
    if type(timeout) is not int or timeout <= 0:
        raise ValueError('invalid retention timeout')
    proofs_root, staging_root = _state_directory(proofs_root), _state_directory(staging_root)
    checks = evidence.STATE.resolve() / 'checks'
    if not staging_root.is_relative_to(checks) or staging_root == checks or \
            staging_root.is_relative_to(proofs_root.parent):
        raise ValueError('worker staging must be exclusive checks state outside the experiment')
    rows = list(cases.values() if isinstance(cases, Mapping) else cases)
    selected = {row['id']: dict(row) for row in rows}
    if len(selected) != len(rows) or any(not re.fullmatch(r'p4bench_[0-9a-f]{12}', key) for key in selected):
        raise ValueError('duplicate or invalid corpus identity')
    cache = Path(cache).resolve()
    manifest = shared_spec.validate(cache, translation, timeout)
    ctx = RetentionContext(
        translation, cache, manifest, proofs_root, staging_root, selected, timeout,
        Path(os.environ.get('PROGRAM_PROOF_COQ_ENV', evidence.ROOT / 'environment/env.sh')).resolve(),
        _unit(translation, r'^Definition Program_ok_paths\b'),
        _unit(translation, r'^(?:(?:Monomorphic )?Inductive|with) Program_ok_eval :'),
        None if includes is None else tuple(str(Path(p).resolve()) for p in includes))
    legacy = [p for p in proofs_root.iterdir() if p.name.startswith('program-proof.p4c_')]
    identities = [LEGACY_NAME.fullmatch(p.name) for p in legacy]
    if any(m is None for m in identities) or {m[1] for m in identities} != LEGACY_IDS or len(legacy) != 4:
        raise ValueError('the four protected legacy proof directories must be present')
    ctx.legacy_names = frozenset(p.name for p in legacy)
    for path in proofs_root.iterdir():
        if path.name in ctx.legacy_names or path.is_dir() and not path.is_symlink() and _retained_candidate(path):
            _protect(ctx, path)
    if baseline is not None:
        for name, hashes in baseline.items():
            path = proofs_root / name
            if Path(name).name != name or path not in ctx.protected or ctx.protected[path] != hashes:
                raise ValueError('protected baseline proof inventory/hash mismatch')
    return ctx


def _case_id(ctx: RetentionContext, path: Path) -> str:
    match = RUN_NAME.fullmatch(path.name)
    if match is None or match[1] not in ctx.cases:
        raise ValueError(f'unknown proof directory: {path.name}')
    return match[1]


def _readable(ctx: RetentionContext, run: Path) -> Path:
    run = Path(os.path.abspath(run))
    if run.is_symlink() or not run.is_dir() or run.resolve() != run or \
            run.parent not in (ctx.proofs_root, ctx.staging_root):
        raise ValueError('proof directory is outside the registered retention roots')
    _case_id(ctx, run)
    return run


def owned(ctx: RetentionContext, run: Path, *, recovery: bool = False) -> Path:
    """Authorize mutations only on fresh staging or unprotected recovery runs."""
    run = Path(os.path.abspath(run))
    if any(part.startswith('program-proof.p4c_') for part in run.parts):
        raise ValueError('legacy p4c proofs are never mutation-owned')
    run = _readable(ctx, run)
    if run in ctx.protected:
        raise ValueError('completed proof packages are never mutation-owned')
    if run.parent == ctx.proofs_root:
        if not recovery or _retained_candidate(run) and run not in ctx.recovery:
            raise ValueError('only known unpruned runs may be recovered')
        ctx.recovery.add(run)
    return run


def remove_owned(ctx: RetentionContext, run: Path, *, recovery: bool = False) -> None:
    run = owned(ctx, run, recovery=recovery)
    shutil.rmtree(run)
    ctx.recovery.discard(run)
    ctx.approved_prune.pop(run, None)
    ctx.certified.pop(run, None)


def assert_legacy_unchanged(ctx: RetentionContext) -> None:
    """Also preserve every initially completed or newly published package."""
    names = frozenset(p.name for p in ctx.proofs_root.iterdir()
                      if p.name.startswith('program-proof.p4c_'))
    if names != ctx.legacy_names:
        raise ValueError('protected legacy directory set changed')
    for path, hashes in ctx.protected.items():
        if not path.is_dir() or _snapshot(path) != hashes or _directories(path) != ctx.protected_dirs[path]:
            raise ValueError(f'protected completed proof changed: {path.name}')


def _proof_inventory(run: Path, *, pure: bool, hashes: bool = True) -> dict[str, str]:
    if pure and not _pure(run):
        raise ValueError('retained package contains runtime evidence')
    proof = run / 'proof'
    if proof.is_symlink() or not proof.is_dir():
        raise ValueError('missing regular proof directory')
    sources, objects = set(), set()
    for path in proof.iterdir():
        if path.is_symlink() or not path.is_file():
            raise ValueError('invalid proof artifact')
        if path.suffix not in ('.v', '.vo'):
            if pure:
                raise ValueError('retained package contains non-v/vo artifacts')
            continue
        (sources if path.suffix == '.v' else objects).add(path.stem)
    chunks = {name for name in sources if re.fullmatch(r'Proofs_[0-9]{4,}', name)}
    expected_chunks = {f'Proofs_{i:04d}' for i in range(len(chunks))}
    if sources != objects or sources != REQUIRED | chunks or not chunks or chunks != expected_chunks:
        raise ValueError('proof sources/objects must be exact paired required modules')
    return {str(p.relative_to(run)): _sha256(p) if hashes else '' for p in proof.iterdir()
            if p.suffix in ('.v', '.vo')}


def _template(ctx: RetentionContext, goal: RetainedGoal, scope: bool) -> str:
    return ('From Coq Require Import String List ZArith NArith.\n'
            'From ALCoq Require Import Execution.\n'
            'From P4Spec.Generated Require Import ' + ' '.join(dict.fromkeys(
                (ctx.paths_unit, ctx.dependency_unit))) + '.\n'
            'From Replay Require Import TraceData CaseData ProgramProof.\n'
            + ('Open Scope string_scope.\n' if scope else '') +
            'Definition checked_goal : ' + goal.as_goal().statement() + ' := Replay.ProgramProof.' +
            goal.case_id + '_Program_ok.\nPrint Assumptions checked_goal.\n')


def parse_retained_goal(ctx: RetentionContext, run: Path) -> RetainedGoal:
    run = _readable(ctx, run)
    text = (run / 'proof/GoalCheck.v').read_text()
    match = re.search(r'\{\| next_fresh := (0|[1-9][0-9]*) \|\} '
                      r'(\(Success case_expected\)|Unmatch|\(Error case_error\)) '
                      r'\{\| next_fresh := (0|[1-9][0-9]*) \|\}', text)
    if match is None:
        raise ValueError('invalid retained exact goal')
    outcome = 'Success' if match[2].startswith('(Success') else 'Error' if match[2].startswith('(Error') else 'Unmatch'
    goal = RetainedGoal(_case_id(ctx, run), int(match[1]), int(match[3]), outcome)
    if text not in (_template(ctx, goal, False), _template(ctx, goal, True)):
        raise ValueError('retained GoalCheck source is not the exact complete template')
    return goal


def _qualified_script(ctx: RetentionContext, goal: RetainedGoal) -> str:
    result_type = 'P4Spec.Generated.Types_0000.type_p4programIR'
    result = '@ALCoq.Execution.' + goal.outcome_kind + ' ' + result_type
    if goal.outcome_kind == 'Success':
        result += ' Replay.CaseData.case_expected'
    elif goal.outcome_kind == 'Error':
        result += ' Replay.TraceData.case_error'
    return ('From Coq Require Init.Datatypes.\n'
            'From ALCoq Require Execution.\n'
            'From P4Spec.Generated Require ' + ' '.join(dict.fromkeys(
                ('Types_0000', ctx.paths_unit, ctx.dependency_unit))) + '.\n'
            'From Replay Require TraceData CaseData ProgramProof GoalCheck.\n'
            + ('Check (Replay.TraceData.case_error : ALCoq.Execution.ExecutionError).\n'
               if goal.outcome_kind == 'Error' else '') +
            'Check (Replay.GoalCheck.checked_goal : P4Spec.Generated.' + ctx.dependency_unit +
            '.Program_ok_eval Replay.CaseData.case_input (P4Spec.Generated.' + ctx.paths_unit +
            '.Program_ok_paths Datatypes.tt) Datatypes.None '
            f'(ALCoq.Execution.Build_FreshState {goal.initial_fresh}%nat) ({result}) '
            f'(ALCoq.Execution.Build_FreshState {goal.final_fresh}%nat)).\n'
            'Check (eq_refl : Replay.GoalCheck.checked_goal = Replay.ProgramProof.' +
            goal.case_id + '_Program_ok).\n'
            'Print Assumptions Replay.GoalCheck.checked_goal.\n')


def _run_coq(ctx: RetentionContext, argv: list[str], text: str | None = None) -> str:
    limit = time.monotonic() + ctx.timeout
    if ctx.deadline is not None:
        limit = min(limit, ctx.deadline)
    if time.monotonic() >= limit or ctx.cancel_requested is not None and ctx.cancel_requested():
        raise CheckInterrupted('retained proof check cancelled before execution')
    try:
        tree = ProcessTree.spawn(argv, cwd=evidence.ROOT, stdout=subprocess.PIPE,
                                 stderr=subprocess.PIPE, text=True,
                                 stdin=subprocess.PIPE if text is not None else subprocess.DEVNULL,
                                 env={**os.environ, **RESOURCE_ENV})
    except OSError as error:
        if isinstance(error, TimeoutError):
            raise
        raise ValueError(f'cannot start retained proof check: {error}') from error

    def close_completed() -> None:
        tree.close()
        for stream in (tree.process.stdin, tree.process.stdout, tree.process.stderr):
            if stream is not None:
                try:
                    stream.close()
                except BrokenPipeError:
                    pass  # The owned writer was already terminated and reaped.

    first = True
    try:
        while True:
            remaining = limit - time.monotonic()
            if remaining <= 0 or ctx.cancel_requested is not None and ctx.cancel_requested():
                raise CheckInterrupted('retained proof check deadline/cancellation')
            try:
                output, errors = tree.process.communicate(input=text if first else None,
                                                          timeout=min(1.0, remaining))
                break
            except subprocess.TimeoutExpired:
                first = False
    except BaseException:
        # Cleanup failures intentionally replace the command exception and are
        # never normalized to ValueError: callers must preserve the active run.
        tree.terminate()
        close_completed()
        raise
    tree.terminate()  # Reap marked orphaned descendants after ordinary exit too.
    close_completed()
    output += errors
    if tree.process.returncode != 0 or 'Error:' in output:
        raise ValueError('retained proof check failed: ' + output[-1000:])
    return output


def recheck_retained(ctx: RetentionContext, run: Path, mode: str = 'full') -> RetainedProof:
    """Check a pure package; this never recompiles or modifies retained sources."""
    if mode not in ('full', 'coqtop', 'fast'):
        raise ValueError('invalid retained proof check mode')
    run = _readable(ctx, run)
    _reject_links(run)
    _proof_inventory(run, pure=True, hashes=False)
    goal = parse_retained_goal(ctx, run)
    prefix = ['bash', str(ctx.coq_env)]
    mappings = flags(ctx.cache, run / 'proof')
    if mode == 'full':
        output = _run_coq(ctx, [*prefix, 'coqchk', *mappings, 'Replay.GoalCheck'])
        if 'Error:' in output or 'Modules were successfully checked' not in output:
            raise ValueError('retained recursive kernel check is incomplete')
    if mode != 'fast':
        output = _run_coq(ctx, [*prefix, 'coqtop', '-q', '-quiet', *mappings],
                          _qualified_script(ctx, goal))
        if 'Error:' in output or 'Closed under the global context' not in output or \
                re.search(r'\beq_refl\s*:', output) is None or \
                (goal.outcome_kind == 'Error' and re.search(r'\bcase_error\s*:', output) is None):
            raise ValueError('retained qualified goal/identity/assumptions check is incomplete')
    return RetainedProof(run, goal, mode, mode == 'full', mode != 'fast')


def _json(path: Path) -> dict:
    value = evidence._json(path)
    if not isinstance(value, dict):
        raise ValueError(f'evidence must be an object: {path}')
    return value


def _checked_local(run: Path, name: str, digest: str) -> None:
    relative = Path(name)
    if relative.is_absolute() or '..' in relative.parts or not (run / relative).is_file():
        raise ValueError('sealed evidence path is not local')
    if _sha256(run / relative) != digest:
        raise ValueError(f'sealed worker hash mismatch: {name}')


def _validate_worker(ctx: RetentionContext, case: dict, run: Path) -> dict[str, str]:
    _reject_links(run)
    inventory = _proof_inventory(run, pure=False)
    parsed = parse_retained_goal(ctx, run)
    if ctx.cases.get(case['id']) != case or parsed.case_id != case['id']:
        raise ValueError('worker does not bind the selected corpus case')
    report, manifest = _json(run / 'result.json'), _json(run / 'case-bundle.json')
    goal = evidence.Goal(**manifest['goal'])
    if goal != parsed.as_goal() or report.get('statement') != goal.statement() or \
            report.get('theorem_name') != 'Replay.ProgramProof.' + goal.theorem_name or \
            report.get('outcome_kind', 'Success') != goal.outcome_kind:
        raise ValueError('worker proved a different exact goal')
    if report.get('status') != 'proven' or report.get('phase') != 'complete' or \
            report.get('assumptions_closed') is not True or report.get('coqchk_passed') is not True or \
            report.get('specification_method') != 'shared':
        raise ValueError('worker has no complete closed kernel-checked proof')
    expected_shared = {'path': str(ctx.cache), 'key': ctx.cache.name,
                       'manifest_sha256': ctx.manifest_sha256}
    shared = report.get('shared_spec')
    if not isinstance(shared, dict) or any(shared.get(k) != v for k, v in expected_shared.items()):
        raise ValueError('worker shared specification differs from context')
    if manifest.get('schema_version') != 1 or manifest.get('translation') != str(ctx.translation.root) or \
            manifest.get('translation_sha256') != ctx.translation.translation_sha256 or \
            manifest.get('source_provenance_sha256') != ctx.translation.source_provenance_sha256 or \
            manifest.get('completeness') != 'complete':
        raise ValueError('worker bundle differs from the fixed translation')
    sealed = manifest['files']
    expected_sealed = {'data/CaseData.v', 'data/TraceData.v', 'data/events.json', 'provenance.json',
                       *(str(p.relative_to(run)) for p in (run / 'inputs').rglob('*') if p.is_file())}
    if not isinstance(sealed, dict) or set(sealed) != expected_sealed:
        raise ValueError('worker snapshot inventory is incomplete')
    for name, digest in sealed.items():
        _checked_local(run, name, digest)
    provenance = _json(run / 'provenance.json')
    if provenance.get('input_snapshot') != str(run / 'inputs/provenance.json'):
        raise ValueError('worker input provenance points outside its snapshot')
    snapshot = _json(run / 'inputs/provenance.json')
    if snapshot.get('input') != case['path'] or _sha256(Path(case['path'])) != case['sha256'] or \
            (ctx.includes is not None and snapshot.get('include_order') != list(ctx.includes)):
        raise ValueError('worker input/include order differs from the selected corpus case')
    snapshots = set()
    bound_input = False
    for row in snapshot['files']:
        if not isinstance(row, dict):
            raise ValueError('malformed input snapshot row')
        copies = [row['snapshot'], *row.get('alternate_snapshots', [])]
        for copy in copies:
            path = Path(copy)
            if not path.is_absolute() or path.resolve() != path or not path.is_relative_to(run / 'inputs') or \
                    _sha256(path) != row['sha256']:
                raise ValueError('input snapshot copy/hash mismatch')
            snapshots.add(str(path.relative_to(run)))
        if row['original'] == case['path'] and row['sha256'] == case['sha256'] and \
                snapshot.get('snapshot_input') in copies:
            bound_input = True
    expected_snapshots = {name for name in expected_sealed if name.startswith('inputs/') and
                          name != 'inputs/provenance.json'}
    if not bound_input or snapshots != expected_snapshots:
        raise ValueError('input snapshot does not completely bind the corpus input/dependencies')
    sources = {Path(name).name: digest for name, digest in inventory.items() if name.endswith('.v')}
    sources['ProgramComposition.v'] = _sha256(ctx.cache / 'proof-support/ProgramComposition.v')
    if report.get('source_sha256') != sources:
        raise ValueError('proof source changed after worker compilation')
    for module in ('CaseData.v', 'TraceData.v'):
        if _sha256(run / 'data' / module) != sources[module]:
            raise ValueError('compiled data source differs from the sealed case')
    proof_manifest = _json(run / 'proof-manifest.json')
    if proof_manifest.get('source_sha256') != {name: digest for name, digest in sources.items()
                                             if name not in ('GoalCheck.v', 'ProgramComposition.v')} or \
            proof_manifest.get('theorem') != report['theorem_name'] or \
            proof_manifest.get('paths_unit') != ctx.paths_unit or \
            proof_manifest.get('dependency_unit') != ctx.dependency_unit:
        raise ValueError('proof manifest differs from compiled sources')
    commands = report['commands']
    prefix = ['bash', str(ctx.coq_env)]
    mappings = flags(ctx.cache, run / 'proof')
    compile_commands = {name: [*prefix, 'coqc', '-q', '-noglob', *mappings, str(run / 'proof' / name)]
                        for name in sources if name != 'ProgramComposition.v'}
    expected_last = [compile_commands['ProgramProof.v'], compile_commands['GoalCheck.v'],
                     [*prefix, 'coqchk', *mappings, 'Replay.GoalCheck']]
    if not isinstance(commands, list) or len(commands) < 3 or any(not isinstance(row, dict) for row in commands):
        raise ValueError('worker compilation commands are malformed')
    if [row.get('argv') for row in commands[-3:]] != expected_last or \
            any(row.get('returncode') != 0 or row.get('timed_out') is not False for row in commands[-3:]) or \
            any('-norec' in row.get('argv', []) for row in commands):
        raise ValueError('worker final compile/exact-goal/recursive-kernel sequence is invalid')
    for expected in compile_commands.values():
        if not any(row.get('argv') == expected and row.get('returncode') == 0 and
                   row.get('timed_out') is False for row in commands):
            raise ValueError('worker omitted a successful proof source compilation')
    for row in commands[-3:]:
        log = Path(row['log'])
        if not log.is_absolute() or log.resolve() != log or not log.is_relative_to(run / 'logs') or not log.is_file():
            raise ValueError('worker final check log is not local')
        output = log.read_text()
        marker = 'Modules were successfully checked' if row is commands[-1] else 'Closed under the global context'
        if 'Error:' in output or marker not in output:
            raise ValueError('worker final check log lacks successful closed/kernel evidence')
    return inventory


def _delete_entry(path: Path) -> None:
    if path.is_dir() and not path.is_symlink():
        shutil.rmtree(path)
    else:
        path.unlink()


def prune(ctx: RetentionContext, run: Path, *, recovery: bool = False) -> None:
    """Delete result first; only a just-certified worker may lose its evidence."""
    run = owned(ctx, run, recovery=recovery)
    inventory = ctx.approved_prune.get(run)
    if inventory is None:
        raise ValueError('worker has not been certified for pruning')
    (run / 'result.json').unlink()
    for path in list(run.iterdir()):
        if path.name != 'proof':
            _delete_entry(path)
    for path in list((run / 'proof').iterdir()):
        if path.suffix not in ('.v', '.vo'):
            _delete_entry(path)
    if _proof_inventory(run, pure=True) != inventory:
        raise ValueError('proof artifacts changed during pruning')


def certify_and_prune(ctx: RetentionContext, case: dict, run: Path, *,
                      recovery: bool = False) -> RetainedProof:
    run = owned(ctx, run, recovery=recovery)
    try:
        inventory = _validate_worker(ctx, case, run)
    except (TypeError, AttributeError) as error:
        raise ValueError(f'malformed worker evidence: {error}') from error
    ctx.approved_prune[run] = inventory
    prune(ctx, run, recovery=recovery)
    retained = recheck_retained(ctx, run, 'full')
    if _proof_inventory(run, pure=True) != inventory:
        raise ValueError('proof artifacts changed during post-prune recheck')
    ctx.certified[run] = inventory
    return retained


def _preflight(ctx: RetentionContext) -> list[Path]:
    if frozenset(p.name for p in ctx.proofs_root.iterdir()
                 if p.name.startswith('program-proof.p4c_')) != ctx.legacy_names:
        raise ValueError('protected legacy directory set changed')
    runs, seen = [], set()
    for path in sorted(ctx.proofs_root.iterdir()):
        if path.name in ctx.legacy_names:
            continue
        path = _readable(ctx, path)
        case_id = _case_id(ctx, path)
        if case_id in seen:
            raise ValueError(f'duplicate retained corpus identity: {case_id}')
        seen.add(case_id)
        runs.append(path)
    return runs


def resume_scan(ctx: RetentionContext, mode: str = 'full', recheck_sample: int = 1) -> ResumeScan:
    if mode not in ('full', 'coqtop', 'fast') or type(recheck_sample) is not int or recheck_sample < 0:
        raise ValueError('invalid resume recheck mode/sample')
    assert_legacy_unchanged(ctx)
    runs = _preflight(ctx)  # Complete this before any recovery can delete a run.
    retained = {}
    sample = 0
    for run in runs:
        case_id = _case_id(ctx, run)
        if _retained_candidate(run):
            current_mode = 'full' if mode == 'fast' and sample < recheck_sample else mode
            checked = recheck_retained(ctx, run, current_mode)
            sample += current_mode == 'full'
        else:
            ctx.recovery.add(run)
            try:
                checked = certify_and_prune(ctx, ctx.cases[case_id], run, recovery=True)
            except (CheckInterrupted, OwnershipError, TimeoutError):
                raise  # Cleanup uncertainty must never authorize deletion.
            except (ValueError, KeyError, OSError):
                remove_owned(ctx, run, recovery=True)
                continue
        retained[case_id] = checked
        if run not in ctx.protected:
            _protect(ctx, run)
    assert_legacy_unchanged(ctx)
    return ResumeScan(retained, frozenset(ctx.cases.keys() - retained.keys()))


def publish_retained(ctx: RetentionContext, retained: RetainedProof) -> Path:
    run = owned(ctx, retained.path)
    if run.parent != ctx.staging_root or not retained.kernel_checked or not retained.qualified_checked or \
            ctx.certified.get(run) != _proof_inventory(run, pure=True) or \
            parse_retained_goal(ctx, run) != retained.goal:
        raise ValueError('only fully certified staged proof packages may be published')
    if any(_case_id(ctx, path) == retained.goal.case_id for path in _preflight(ctx)):
        raise ValueError('corpus identity already has a retained proof')
    target = ctx.proofs_root / run.name
    if target.exists() or target.is_symlink():
        raise ValueError('retained publication target already exists')
    run.rename(target)  # Same target-owned filesystem; callers hold the manager lock.
    ctx.approved_prune.pop(run, None)
    ctx.protected[target] = ctx.certified.pop(run)
    ctx.protected_dirs[target] = frozenset({'proof'})
    return target
