"""Real P4 rejection proofs, replay round trips and exact fresh state checks."""
from dataclasses import replace
import json
import os
from pathlib import Path
import unittest

from scripts.property.program_proof import evidence, native, reconstruct, verify


class P4RejectionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        index = os.environ.get('PROGRAM_PROOF_FIXTURES')
        if index is None:
            from scripts.tests.program_proof_fixtures import prepare
            selected = os.environ.get('PROGRAM_PROOF_TRANSLATION')
            index = prepare(Path(selected) if selected else None)
        cls.translation = evidence.load_translation(Path(json.loads(Path(index).read_text())['translation']))

    def prove_and_replay(self, name, consumes_fresh):
        run = evidence.create_run(evidence.STATE / 'checks', name)
        case = native.collect_case(self.translation,
            evidence.ROOT / 'scripts/tests/fixtures/program_proof' / (name + '.p4'),
            (), name, run, 600)
        self.assertEqual(case.goal.outcome_kind, 'Unmatch')
        self.assertEqual(case.goal.initial_fresh, 0)
        self.assertEqual(case.goal.final_fresh > 0, consumes_fresh)
        self.assertNotIn('case_expected', case.case_data.read_text())
        sources = reconstruct.emit_case(case, run)
        report = verify.verify_case(case, sources, run, 600)
        self.assertEqual(report.status, 'proven', str(run) + ': ' + report.reason)
        self.assertEqual(report.outcome_kind, 'Unmatch')
        self.assertTrue(report.assumptions_closed and report.coqchk_passed)
        replay_run = evidence.create_run(evidence.STATE / 'checks', name + '_replay')
        replay = evidence.import_case(self.translation, run, name + '_replay', replay_run)
        self.assertEqual(replay.goal.outcome_kind, 'Unmatch')
        self.assertEqual(replay.goal.final_fresh, case.goal.final_fresh)
        replay_report = verify.verify_case(replay, reconstruct.emit_case(replay, replay_run), replay_run, 600)
        self.assertEqual(replay_report.status, 'proven', str(replay_run) + ': ' + replay_report.reason)
        self.assertTrue(replay_report.assumptions_closed and replay_report.coqchk_passed)
        print(f'{name}: Unmatch 0→{case.goal.final_fresh}, from-p4 and from-replay proven: {run}', flush=True)
        return case

    def test_type_error_zero_fresh_and_replay(self):
        self.prove_and_replay('type_error', False)

    def test_fresh_consumed_before_unmatch_and_replay(self):
        case = self.prove_and_replay('fresh_then_unmatch', True)
        wrong_run = evidence.create_run(evidence.STATE / 'checks', 'wrong_rejection_fresh')
        wrong = replace(case, goal=replace(case.goal, final_fresh=case.goal.final_fresh + 1), run=wrong_run)
        report = verify.verify_case(wrong, reconstruct.emit_case(wrong, wrong_run), wrong_run, 600)
        self.assertEqual(report.status, 'incomplete', report.reason)
        self.assertFalse(report.coqchk_passed)
