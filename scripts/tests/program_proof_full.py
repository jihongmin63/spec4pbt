"""Prove fresh basic_routing/enum executions and compare the archived oracle data."""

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
from scripts.property.program_proof.comparison import case_terms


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
    parser.add_argument('--legacy-evidence', type=Path, required=True)
    parser.add_argument('--basic-input', type=Path, required=True)
    parser.add_argument('--enum-input', type=Path, default=
                        ROOT / 'scripts/tests/fixtures/program_proof/enum_alias.p4')
    parser.add_argument('--include', type=Path, action='append', required=True)
    parser.add_argument('--timeout', type=int, default=1800)
    args = parser.parse_args()
    common = ['--translation', str(args.translation.resolve()), '--timeout',
              str(args.timeout)]
    translation = evidence.load_translation(args.translation)
    native_run = evidence.create_run(evidence.STATE / 'checks', 'basic_routing_collection')
    collected = native.collect_case(translation, args.basic_input, tuple(args.include),
                                    'basic_routing', native_run, args.timeout)
    if (collected.goal.initial_fresh, collected.goal.final_fresh) != (0, 46):
        raise RuntimeError('fresh basic_routing state differs from 0→46')
    basic = _cli(['from-replay', *common, '--replay-evidence', str(native_run),
                  '--case', 'basic_routing'])
    enum = _cli(['from-p4', *common, '--input', str(args.enum_input.resolve()),
                 *[part for path in args.include for part in ('--include', str(path.resolve()))],
                 '--case', 'enum_alias'])
    for report, case_id, source, collection in (
            (basic, 'basic_routing', args.basic_input, native_run),
            (enum, 'enum_alias', args.enum_input, Path(enum['evidence_dir']))):
        source = source.resolve()
        source_hash = hashlib.sha256(source.read_bytes()).hexdigest()
        inputs = json.loads((collection / 'inputs/provenance.json').read_text())['files']
        if not any(row['original'] == str(source) and row['sha256'] == source_hash
                   for row in inputs):
            raise RuntimeError(f'{case_id} proof does not bind the requested P4 input')
        goal = json.loads((collection / 'case-bundle.json').read_text())['goal']
        if case_id == 'enum_alias' and (goal['initial_fresh'], goal['final_fresh']) != (0, 0):
            raise RuntimeError('enum_alias fresh state differs from 0→0')
        exact = (f"g_p4_rel_Program_x5f_ok_execute case_input "
                 f"{{| next_fresh := {goal['initial_fresh']} |}} "
                 f"(Success case_expected) {{| next_fresh := {goal['final_fresh']} |}}")
        result = json.loads((Path(report['evidence_dir']) / 'result.json').read_text())
        if report['theorem_name'] != f'Replay.ProgramProof.{case_id}_Program_ok' or \
                result['statement'] != exact or not result['assumptions_closed'] or \
                not result['coqchk_passed'] or result['phase'] != 'complete':
            raise RuntimeError(f'{case_id} exact goal or kernel check did not complete')

    # Archived data is a comparison oracle only. Its old translation remains
    # incompatible with load_translation and is never relabelled or proved here.
    legacy = args.legacy_evidence.resolve()
    old = json.loads((legacy / 'result.json').read_text())
    provenance = json.loads((legacy / 'source-provenance.json').read_text())
    for name, digest in provenance['reused_data_sha256'].items():
        evidence._checked(Path(name), digest)
    original = Path(provenance['original_experiment']) / 'coq/CaseData-replay.v'
    if str(original) not in provenance['reused_data_sha256']:
        raise RuntimeError('legacy manifest does not bind CaseData')
    if (old['initial_fresh'], old['final_fresh']) != (0, 46):
        raise RuntimeError('legacy basic_routing fresh state differs from 0→46')
    before, after = case_terms(original.read_text()), case_terms(collected.case_data.read_text())
    comparison = {'status': 'passed' if before == after else 'failed',
                  'method': 'closed constructor terms modulo decimal nat/N literals',
                  'legacy': str(original), 'current': str(collected.case_data),
                  'legacy_sha256': evidence._sha256(original),
                  'current_sha256': evidence._sha256(collected.case_data),
                  'equal_definitions': {name: before[name] == after[name] for name in before},
                  'initial_fresh': 0, 'final_fresh': 46,
                  'proof_claim': False}
    (native_run / 'legacy-comparison.json').write_text(json.dumps(comparison, indent=2) + '\n')
    if before != after:
        raise RuntimeError(f'basic_routing native values differ from legacy: {native_run}')
    summary = {'status': 'proven', 'basic_proof': basic['evidence_dir'],
               'enum_proof': enum['evidence_dir'], 'basic_native_comparison': str(native_run),
               'legacy_evidence_role': 'data comparison only; no old proof reused'}
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == '__main__':
    try:
        sys.exit(main())
    except (RuntimeError, ValueError, OSError, native.IncompleteError) as error:
        print(json.dumps({'status': 'incomplete', 'reason': str(error)}))
        sys.exit(2)
