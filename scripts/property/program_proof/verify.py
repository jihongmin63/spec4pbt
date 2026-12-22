"""Compile every proof source and accept only closed, kernel-checked results."""

from __future__ import annotations

from dataclasses import asdict, dataclass
from pathlib import Path
import json
import os

from .evidence import CaseBundle, ROOT, load_translation, same_translation
from .reconstruct import ProofSources, emit_case
from .coq import CommandResult, run_command, _sha256, flags as coq_flags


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
    specification_method: str
    shared_spec: dict | None


def _report(run: Path, report: VerificationReport) -> VerificationReport:
    (run / 'result.json').write_text(json.dumps(asdict(report), indent=2) + '\n')
    return report


def verify_case(case: CaseBundle, sources: ProofSources,
                run: Path, timeout: int) -> VerificationReport:
    """Reuse a checked specification; compile each proof and check its full DAG."""
    from . import shared_spec
    run = run.resolve()
    commands: list[CommandResult] = []
    assumptions_closed = False
    coqchk_passed = False
    phase = 'validation'
    base = case.goal.entry_relation.removesuffix('_eval')
    input_term = (' ' + case.goal.input_term) if case.goal.input_term else ''
    statement = (f'{case.goal.entry_relation}{input_term} ({base}_paths tt) None '
                 f'{{| next_fresh := {case.goal.initial_fresh} |}} '
                 f'(Success {case.goal.expected_term}) '
                 f'{{| next_fresh := {case.goal.final_fresh} |}}')
    hashes = dict(sources.source_sha256)
    shared = None
    shared_record = None

    def finish(status: str, reason: str) -> VerificationReport:
        return _report(run, VerificationReport(status, phase, reason,
                       tuple(commands), assumptions_closed, coqchk_passed,
                       sources.theorem_name, statement, hashes,
                       'shared', shared_record))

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
    except (OSError, ValueError, KeyError, TypeError) as error:
        return finish('rejected', str(error))

    coq_env = Path(os.environ.get('PROGRAM_PROOF_COQ_ENV',
                                  ROOT / 'environment/env.sh'))
    try:
        phase = 'specification'
        shared = shared_spec.ensure(current, timeout)
        shared_record = asdict(shared)
        shared_record['path'] = str(shared.path)
        hashes['ProgramComposition.v'] = _sha256(
            shared.path / 'proof-support/ProgramComposition.v')
    except shared_spec.CompilationError as error:
        return finish('incomplete', str(error))
    except (OSError, ValueError, KeyError, TypeError) as error:
        return finish('rejected', str(error))
    flags = coq_flags(shared.path, run / 'proof')

    def execute(name: str, action: str, args: list[str]) -> CommandResult:
        result = run_command(['bash', str(coq_env), action, *args], run,
                             run / 'logs' / (name + '.log'), timeout)
        commands.append(result)
        return result

    try:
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
            'From Coq Require Import String List ZArith NArith.\n'
            'From ALCoq Require Import Execution.\n'
            'From P4Spec.Generated Require Import ' + ' '.join(dict.fromkeys(
                [sources.paths_unit, sources.dependency_unit])) + '.\n'
            'From Replay Require Import TraceData CaseData ProgramProof.\n'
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
