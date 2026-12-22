"""Kernel-check fresh positive and rejected Program_ok executions under eval API v2."""

from __future__ import annotations

import argparse
import hashlib
import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

from scripts.property.program_proof import evidence, native


def _require_p4_table_rows(case: evidence.CaseBundle) -> int:
    metadata = json.loads(case.translation.metadata_path.read_text())
    keys = {(row['call'], row['id'], row['location']) for row in metadata['branches']}
    rows = [event for event in case.events if event.kind == 'clause' and ':row:' in event.source]
    if not rows:
        raise RuntimeError('basic_routing trace contains no actual P4 table row')
    if any((event.target, event.source, event.location) not in keys for event in rows):
        raise RuntimeError('actual P4 table row does not match fixed metadata')
    return len(rows)


def _cli(command: list[str]) -> dict:
    result = subprocess.run([sys.executable, '-B', '-m',
        'scripts.property.program_proof', *command], cwd=ROOT,
        capture_output=True, text=True)
    try:
        report = json.loads(result.stdout)
    except json.JSONDecodeError as error:
        raise RuntimeError(f'program proof command gave no report: {result.stderr}') from error
    if result.returncode != 0 or report['status'] != 'proven':
        raise RuntimeError(f"{report['phase']}: {report['reason']} ({report['evidence_dir']})")
    return report


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--translation', type=Path, required=True)
    corpus = Path('/workspace/spec4pbt/_opam-testing-theorems/p4c-positive-proofs.fooqxq10/corpus')
    parser.add_argument('--basic-input', type=Path, default=
                        corpus / 'testdata/p4_16_samples/basic_routing-bmv2.p4')
    parser.add_argument('--enum-input', type=Path, default=
                        ROOT / 'scripts/tests/fixtures/program_proof/enum_alias.p4')
    parser.add_argument('--reject-input', type=Path, default=
                        ROOT / 'scripts/tests/fixtures/program_proof/type_error.p4')
    parser.add_argument('--include', type=Path, action='append')
    parser.add_argument('--timeout', type=int, default=1800)
    args = parser.parse_args()
    if args.include is None:
        args.include = [corpus / 'p4include']
    common = ['--translation', str(args.translation.resolve()), '--timeout',
              str(args.timeout)]
    translation = evidence.load_translation(args.translation)
    native_run = evidence.create_run(evidence.STATE / 'checks', 'basic_routing_collection')
    collected = native.collect_case(translation, args.basic_input, tuple(args.include),
                                    'basic_routing', native_run, args.timeout)
    _require_p4_table_rows(collected)
    if (collected.goal.initial_fresh, collected.goal.final_fresh) != (0, 46):
        raise RuntimeError('fresh basic_routing state differs from 0→46')
    basic = _cli(['from-replay', *common, '--replay-evidence', str(native_run),
                  '--case', 'basic_routing'])
    enum = _cli(['from-p4', *common, '--input', str(args.enum_input.resolve()),
                 *[part for path in args.include for part in ('--include', str(path.resolve()))],
                 '--case', 'enum_alias'])
    rejection = _cli(['from-p4', *common, '--input', str(args.reject_input.resolve()),
                      *[part for path in args.include for part in ('--include', str(path.resolve()))],
                      '--case', 'rejected_program'])
    for report, case_id, source, collection in (
            (basic, 'basic_routing', args.basic_input, native_run),
            (enum, 'enum_alias', args.enum_input, Path(enum['evidence_dir'])),
            (rejection, 'rejected_program', args.reject_input, Path(rejection['evidence_dir']))):
        source = source.resolve()
        source_hash = hashlib.sha256(source.read_bytes()).hexdigest()
        proof_run = Path(report['evidence_dir'])
        sealed = json.loads((proof_run / 'case-bundle.json').read_text())['files']
        inputs = json.loads((proof_run / 'inputs/provenance.json').read_text())['files']
        for row in inputs:
            for name in [row['snapshot'], *row['alternate_snapshots']]:
                snapshot = Path(name)
                if not snapshot.is_relative_to(proof_run / 'inputs') or \
                        hashlib.sha256(snapshot.read_bytes()).hexdigest() != row['sha256'] or \
                        sealed.get(str(snapshot.relative_to(proof_run))) != row['sha256']:
                    raise RuntimeError(f'{case_id} proof lost its sealed input snapshot')
        if not any(row['original'] == str(source) and row['sha256'] == source_hash
                   for row in inputs):
            raise RuntimeError(f'{case_id} proof does not bind the requested P4 input')
        goal = json.loads((collection / 'case-bundle.json').read_text())['goal']
        if case_id == 'enum_alias' and (goal['initial_fresh'], goal['final_fresh']) != (0, 0):
            raise RuntimeError('enum_alias fresh state differs from 0→0')
        outcome_kind = goal.get('outcome_kind', 'Success')
        if (case_id == 'rejected_program') != (outcome_kind in ('Unmatch', 'Error')):
            raise RuntimeError(f'{case_id} oracle produced the wrong outcome kind')
        outcome = {'Success': '(Success case_expected)', 'Unmatch': 'Unmatch',
                   'Error': '(Error case_error)'}[outcome_kind]
        exact = (f"Program_ok_eval case_input (Program_ok_paths tt) None "
                 f"{{| next_fresh := {goal['initial_fresh']} |}} "
                 f"{outcome} {{| next_fresh := {goal['final_fresh']} |}}")
        result = json.loads((Path(report['evidence_dir']) / 'result.json').read_text())
        if report['theorem_name'] != f'Replay.ProgramProof.{case_id}_Program_ok' or \
                result['statement'] != exact or result.get('outcome_kind', 'Success') != outcome_kind or \
                not result['assumptions_closed'] or \
                not result['coqchk_passed'] or result['phase'] != 'complete':
            raise RuntimeError(f'{case_id} exact goal or kernel check did not complete')

    summary = {'status': 'proven', 'basic_proof': basic['evidence_dir'],
               'enum_proof': enum['evidence_dir'], 'rejection_proof': rejection['evidence_dir'],
               'basic_collection': str(native_run)}
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == '__main__':
    try:
        sys.exit(main())
    except (RuntimeError, ValueError, OSError, native.IncompleteError) as error:
        print(json.dumps({'status': 'incomplete', 'reason': str(error)}))
        sys.exit(2)
