"""Compile every proof source and accept only closed, kernel-checked results."""

from __future__ import annotations

from dataclasses import asdict, dataclass
from pathlib import Path
import hashlib
import json
import os
import shutil
import signal
import subprocess
import time

from .evidence import CaseBundle, ROOT, load_translation, same_translation
from .reconstruct import ProofSources, emit_case


@dataclass(frozen=True)
class CommandResult:
    argv: tuple[str, ...]
    returncode: int | None
    timed_out: bool
    seconds: float
    log: str


@dataclass(frozen=True)
class VerificationReport:
    status: str
    phase: str
    reason: str
    commands: tuple[CommandResult, ...]
    assumptions_closed: bool
    coqchk_passed: bool
    theorem_name: str
    statement: str
    source_sha256: dict[str, str]


def run_command(argv: list[str], cwd: Path, log: Path, timeout: int) -> CommandResult:
    """Run one command, killing its process group when the limit expires."""
    log.parent.mkdir(parents=True, exist_ok=True)
    start = time.monotonic()
    with log.open('w') as stream:
        process = subprocess.Popen(argv, cwd=cwd, stdout=stream,
                                   stderr=subprocess.STDOUT, start_new_session=True)
        try:
            code = process.wait(timeout=timeout)
            timed_out = False
        except subprocess.TimeoutExpired:
            os.killpg(process.pid, signal.SIGKILL)
            process.wait()
            code = None
            timed_out = True
    return CommandResult(tuple(argv), code, timed_out,
                         time.monotonic() - start, str(log))


def _sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open('rb') as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b''):
            h.update(block)
    return h.hexdigest()


def _copy_sources(source: Path, destination: Path) -> None:
    for path in source.rglob('*.v'):
        target = destination / path.relative_to(source)
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(path, target)


def _generated_units(run: Path) -> list[Path]:
    support, generated = run / 'support', run / 'spec/Generated'
    units = [support / name for name in
             ('Execution.v', 'Values.v', 'Builtins/Common.v', 'Builtins/P4.v')]
    units += [generated / name for name in
              ('Types_0000.v', 'Casts.v', 'References.v', 'Calls.v')]
    external = generated / 'ExternalModels.v'
    if external.exists():
        units.append(external)
    relation_files = sorted(generated.glob('InductiveRelations_*.v'))
    if relation_files:
        units += relation_files + [generated / 'InductiveRelations.v']
    units += [generated / 'Relations_0000.v', run / 'spec/Spec.v']
    if any(not path.is_file() for path in units):
        raise ValueError('generated Coq source is incomplete')
    return units


def _report(run: Path, report: VerificationReport) -> VerificationReport:
    (run / 'result.json').write_text(json.dumps(asdict(report), indent=2) + '\n')
    return report


def verify_case(case: CaseBundle, sources: ProofSources,
                run: Path, timeout: int) -> VerificationReport:
    """Freshly compile the specification, proofs, exact goal, and kernel DAG."""
    run = run.resolve()
    commands: list[CommandResult] = []
    assumptions_closed = False
    coqchk_passed = False
    phase = 'validation'
    statement = (f'{case.goal.entry_relation} {case.goal.input_term} '
                 f'{{| next_fresh := {case.goal.initial_fresh} |}} '
                 f'(Success {case.goal.expected_term}) '
                 f'{{| next_fresh := {case.goal.final_fresh} |}}')
    hashes = dict(sources.source_sha256)

    def finish(status: str, reason: str) -> VerificationReport:
        return _report(run, VerificationReport(status, phase, reason,
                       tuple(commands), assumptions_closed, coqchk_passed,
                       sources.theorem_name, statement, hashes))

    try:
        if run != case.run.resolve() or timeout <= 0:
            raise ValueError('invalid run or timeout')
        current = load_translation(case.translation.root)
        if not same_translation(current, case.translation):
            raise ValueError('fixed translation changed after collection')
        if sources.theorem_name != 'Replay.ProgramProof.' + case.goal.theorem_name:
            raise ValueError('proof theorem does not match case goal')
        if tuple(sources.sources) != tuple([run / 'proof/TraceData.v',
             run / 'proof/CaseData.v', run / 'proof/ReplayTactics.v',
             *sources.proof_modules, run / 'proof/ProgramProof.v']):
            raise ValueError('proof dependency order is inconsistent')
        for path in sources.sources:
            if not path.is_file() or _sha256(path) != hashes.get(path.name):
                raise ValueError(f'proof source hash changed: {path}')
        if (run / 'spec').exists() or (run / 'support').exists():
            raise ValueError('run already contains compiled specification')
        _copy_sources(current.spec_dir, run / 'spec')
        _copy_sources(current.root / 'support', run / 'support')
        for name, digest in current.output_sha256.items():
            if _sha256(run / 'spec' / name) != digest:
                raise ValueError(f'generated source changed during copy: {name}')
        for name, digest in current.runtime_sha256.items():
            if _sha256(run / 'support' / name) != digest:
                raise ValueError(f'runtime source changed during copy: {name}')
        support = run / 'proof-support'
        support.mkdir(exist_ok=False)
        composition = ROOT / 'translator/proofs/p4/ProgramComposition.v'
        shutil.copy2(composition, support / composition.name)
        hashes['ProgramComposition.v'] = _sha256(support / composition.name)
    except (OSError, ValueError, KeyError, TypeError) as error:
        return finish('rejected', str(error))

    coq_env = Path(os.environ.get('PROGRAM_PROOF_COQ_ENV',
                                  ROOT / 'environment/env.sh'))
    flags = ['-Q', str(run / 'support'), 'ALCoq',
             '-Q', str(run / 'spec'), 'P4Spec',
             '-Q', str(run / 'proof-support'), 'ProgramProofSupport',
             '-Q', str(run / 'proof'), 'Replay']

    def execute(name: str, action: str, args: list[str]) -> CommandResult:
        result = run_command(['bash', str(coq_env), action, *args], run,
                             run / 'logs' / (name + '.log'), timeout)
        commands.append(result)
        return result

    try:
        phase = 'specification'
        for index, path in enumerate(_generated_units(run)):
            result = execute(f'spec-{index:03d}-{path.stem}', 'coqc',
                             ['-q', '-noglob', *flags, str(path)])
            if result.timed_out or result.returncode != 0:
                return finish('incomplete', f'specification compile failed: {path.name}')
        phase = 'composition'
        result = execute('composition', 'coqc',
                         ['-q', '-noglob', *flags, str(support / 'ProgramComposition.v')])
        if result.timed_out or result.returncode != 0:
            return finish('incomplete', 'composition proof failed')
        if 'Closed under the global context' not in Path(result.log).read_text():
            return finish('incomplete', 'composition proof has assumptions')
        phase = 'proof'
        generalized = any(event.before == event.after and
                          not event.kind.startswith('cache-hit')
                          for event in case.events)
        for attempt in range(2):
            failure = None
            for index, path in enumerate(sources.sources):
                label = ('proof-final' if path.name == 'ProgramProof.v' else
                         f'proof-{index:03d}-{path.stem}')
                if attempt:
                    label = 'concrete-' + label
                result = execute(label, 'coqc', ['-q', '-noglob', *flags, str(path)])
                if result.timed_out:
                    return finish('incomplete', f'proof compile timed out: {path.name}')
                if result.returncode != 0:
                    failure = path
                    break
            if failure is None:
                break
            if attempt or not generalized or failure not in sources.proof_modules:
                return finish('incomplete', f'proof compile failed: {failure.name}')
            sources = emit_case(case, run, concrete_stable=True,
                                replace_existing=True,
                                fixture_goal=sources.fixture_goal)
            hashes = {'ProgramComposition.v': hashes['ProgramComposition.v'],
                      **sources.source_sha256}
        if 'Closed under the global context' not in Path(result.log).read_text():
            return finish('incomplete', 'top-level proof has assumptions')
        phase = 'exact-goal'
        exact = run / 'proof/GoalCheck.v'
        exact.write_text(
            'From ALCoq Require Import Execution.\n'
            f'From P4Spec.Generated Require Import {sources.dependency_unit}.\n'
            'From Replay Require Import CaseData ProgramProof.\n'
            'Definition checked_goal : ' + statement + ' := ' +
            sources.theorem_name + '.\n'
            'Print Assumptions checked_goal.\n')
        hashes['GoalCheck.v'] = _sha256(exact)
        result = execute('exact-goal', 'coqc', ['-q', '-noglob', *flags, str(exact)])
        if result.timed_out or result.returncode != 0:
            return finish('incomplete', 'exact goal type check failed')
        if 'Closed under the global context' not in Path(result.log).read_text():
            return finish('incomplete', 'exact goal has assumptions')
        assumptions_closed = True
        phase = 'coqchk'
        result = execute('coqchk', 'coqchk', [*flags, 'Replay.GoalCheck'])
        if result.timed_out or result.returncode != 0 or \
                'Modules were successfully checked' not in Path(result.log).read_text():
            return finish('incomplete', 'kernel check did not complete')
        coqchk_passed = True
        phase = 'complete'
        return finish('proven', 'complete proof and kernel check')
    except (OSError, ValueError, KeyError, TypeError) as error:
        return finish('incomplete', str(error))
