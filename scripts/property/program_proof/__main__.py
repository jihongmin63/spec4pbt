"""Prove a concrete Program_ok execution against a fixed P4 translation."""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

from . import evidence, native, reconstruct, verify


def _parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='command', required=True)
    prepare = sub.add_parser('prepare-translation')
    prepare.add_argument('--run-parent', type=Path, default=evidence.STATE / 'checks')
    prepare.add_argument('--timeout', type=int, default=1800)
    prepare.set_defaults(case='translation')
    for name in ('from-replay', 'from-p4'):
        command = sub.add_parser(name)
        command.add_argument('--translation', type=Path, required=True)
        command.add_argument('--case', required=True)
        command.add_argument('--run-parent', type=Path,
                             default=evidence.STATE / 'checks')
        command.add_argument('--timeout', type=int, default=1800)
        if name == 'from-replay':
            replay = command.add_mutually_exclusive_group()
            replay.add_argument('--legacy-evidence', type=Path)
            replay.add_argument('--replay-evidence', type=Path)
        else:
            command.add_argument('--input', type=Path, required=True)
            command.add_argument('--include', type=Path, action='append', default=[])
    return parser


def main(argv: list[str] | None = None) -> int:
    args = _parser().parse_args(argv)
    run: Path | None = None
    try:
        if args.command == 'prepare-translation':
            from .translation import prepare
            run = evidence.create_run(args.run_parent, args.case)
            bundle = prepare(run, args.timeout)
            print(json.dumps({'status': 'prepared', 'translation': str(bundle.root)}))
            return 0
        translation = evidence.load_translation(args.translation)
        run = evidence.create_run(args.run_parent, args.case)
        if args.command == 'from-replay':
            if args.replay_evidence:
                case = evidence.import_case(translation, args.replay_evidence, args.case, run)
            else:
                case = evidence.import_replay(
                    translation, args.legacy_evidence or args.translation, args.case, run)
        else:
            case = native.collect_case(translation, args.input, tuple(args.include),
                                       args.case, run, args.timeout)
        sources = reconstruct.emit_case(case, run)
        report = verify.verify_case(case, sources, run, args.timeout)
        output = {'status': report.status, 'phase': report.phase,
                  'reason': report.reason, 'theorem_name': report.theorem_name,
                  'evidence_dir': str(run)}
        status = report.status
    except (ValueError, OSError, KeyError, TypeError, native.IncompleteError) as error:
        status = ('incomplete' if isinstance(error, (native.IncompleteError,
                                                    reconstruct.IncompleteProofError))
                  else 'rejected')
        output = {'status': status, 'phase': 'collection', 'reason': str(error),
                  'theorem_name': None, 'evidence_dir': str(run) if run else None}
        if run is not None:
            (run / 'result.json').write_text(json.dumps(output, indent=2) + '\n')
    print(json.dumps(output, ensure_ascii=False))
    return {'proven': 0, 'rejected': 1, 'incomplete': 2}[status]


if __name__ == '__main__':
    sys.exit(main())
