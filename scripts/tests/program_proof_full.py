"""Run both end-to-end Program_ok proofs and recheck the legacy P4 oracle."""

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
    legacy = _cli(['from-replay', *common, '--legacy-evidence',
                   str(args.legacy_evidence.resolve()), '--case', 'basic_routing'])
    enum = _cli(['from-p4', *common, '--input', str(args.enum_input.resolve()),
                 *[part for path in args.include for part in ('--include', str(path.resolve()))],
                 '--case', 'enum_alias'])
    enum_run = Path(enum['evidence_dir'])
    enum_source = args.enum_input.resolve()
    enum_hash = hashlib.sha256(enum_source.read_bytes()).hexdigest()
    enum_inputs = json.loads((enum_run / 'inputs/provenance.json').read_text())['files']
    if enum['theorem_name'] != 'Replay.ProgramProof.enum_alias_Program_ok' or \
            not any(row['original'] == str(enum_source) and row['sha256'] == enum_hash
                    for row in enum_inputs):
        raise RuntimeError('enum proof does not bind the requested P4 input')
    enum_result = json.loads((enum_run / 'result.json').read_text())
    if 'case_input' not in enum_result['statement'] or \
            'case_expected' not in enum_result['statement']:
        raise RuntimeError('enum proof has the wrong exact goal')
    translation = evidence.load_translation(args.translation)
    old = json.loads((args.legacy_evidence / 'result.json').read_text())
    if (old['initial_fresh'], old['final_fresh']) != (0, 46):
        raise RuntimeError('legacy basic_routing fresh state differs from 0→46')
    native_run = evidence.create_run(evidence.STATE / 'checks', 'basic_native_compare')
    collected = native.collect_case(translation, args.basic_input, tuple(args.include),
                                    'basic_native_compare', native_run, args.timeout)
    original = args.legacy_evidence / 'proof/CaseData.v'
    if (collected.goal.initial_fresh, collected.goal.final_fresh) != (0, 46) or \
            collected.case_data.read_bytes() != original.read_bytes():
        raise RuntimeError(f'basic_routing native result differs from legacy: {native_run}')
    summary = {'status': 'proven', 'basic_proof': legacy['evidence_dir'],
               'enum_proof': enum['evidence_dir'], 'basic_native_comparison': str(native_run)}
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == '__main__':
    try:
        sys.exit(main())
    except (RuntimeError, ValueError, OSError, native.IncompleteError) as error:
        print(json.dumps({'status': 'incomplete', 'reason': str(error)}))
        sys.exit(2)
