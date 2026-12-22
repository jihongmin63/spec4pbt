"""Nonsemantic and unbound failures must never become proof claims."""
import json
import os
from pathlib import Path
import unittest

from scripts.property.program_proof import evidence, native, reconstruct


class OutcomeFailureTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        index = os.environ.get('PROGRAM_PROOF_FIXTURES')
        if index is None:
            from scripts.tests.program_proof_fixtures import prepare
            selected = os.environ.get('PROGRAM_PROOF_TRANSLATION')
            index = prepare(Path(selected) if selected else None)
        cls.bundle = evidence.load_translation(Path(json.loads(Path(index).read_text())['translation']))

    def test_parse_error_stays_incomplete_with_different_snapshot_paths(self):
        run = evidence.create_run(evidence.STATE / 'checks', 'parse_error_outcome')
        source = run / 'bad.p4'
        source.write_text('const !!! syntax error;\n')
        with self.assertRaisesRegex(native.IncompleteError, 'parse-error:'):
            native.collect_case(self.bundle, source, (), 'parse_error_outcome', run, 60)
        reports = [json.loads((run / path).read_text()) for path in (
            'native/original/cached-result.json', 'native/baseline-result/cached-result.json',
            'native/recording-result/replay-result.json')]
        self.assertEqual([r['outcome'] for r in reports], ['ParseError'] * 3)
        self.assertGreater(len({r['parse_error']['location'] for r in reports}), 1)
        self.assertFalse((run / 'case-bundle.json').exists())
        self.assertFalse((run / 'proof').exists())

    def test_static_assert_unbound_external_stays_incomplete(self):
        run = evidence.create_run(evidence.STATE / 'checks', 'unbound_static_assert')
        with self.assertRaises((native.IncompleteError, reconstruct.IncompleteProofError)) as caught:
            case = native.collect_case(self.bundle,
                evidence.ROOT / 'scripts/tests/fixtures/program_proof/static_assert_unbound.p4',
                (), 'unbound_static_assert', run, 60)
            reconstruct.emit_case(case, run)
        self.assertIn('unbound external callable:', str(caught.exception))
        self.assertFalse((run / 'proof/GoalCheck.vo').exists())
