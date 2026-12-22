"""Outcome and trace contracts shared by collection, replay and verification."""
from dataclasses import asdict
import unittest

from scripts.property.program_proof.evidence import Goal, parse_events


class OutcomeEvidenceTests(unittest.TestCase):
    def test_legacy_six_field_goal_keeps_exact_success_statement(self):
        goal = Goal('Program_ok_eval', 'case_input', 'case_expected', 0, 46, 'example_Program_ok')
        self.assertEqual(getattr(goal, 'outcome_kind', None), 'Success')
        self.assertEqual(goal.statement(), 'Program_ok_eval case_input (Program_ok_paths tt) None '
                         '{| next_fresh := 0 |} (Success case_expected) {| next_fresh := 46 |}')

    def test_rejection_and_error_preserve_exact_state_and_outcome(self):
        for kind, term, expected in [('Unmatch', '', 'Unmatch'), ('Error', 'case_error', '(Error case_error)')]:
            with self.subTest(kind=kind):
                goal = Goal('Program_ok_eval', 'case_input', term, 2, 7, 'example_Program_ok', kind)
                self.assertEqual(goal.outcome_term(), expected)
                self.assertIn('next_fresh := 2', goal.statement())
                self.assertIn('next_fresh := 7', goal.statement())
                self.assertEqual(Goal(**asdict(goal)), goal)

    def test_outcome_terms_and_fresh_states_are_validated(self):
        for kind, term, initial, final in [
                ('Unknown', 'x', 0, 0), ('Unmatch', 'case_expected', 0, 0),
                ('Error', '', 0, 0), ('Success', ' ', 0, 0),
                ('Success', 'x', -1, 0), ('Success', 'x', 0, -1),
                ('Success', 'x', True, 0), ('Success', 'x', 0, 1.5)]:
            with self.subTest(kind=kind, term=term, initial=initial, final=final):
                with self.assertRaises(ValueError):
                    Goal('Program_ok_eval', 'case_input', term, initial, final, 'g', kind)

    def test_malformed_event_types_are_rejected_as_value_errors(self):
        row = dict(id=1, parent=0, kind='rel', target='Program_ok', source='Program_ok',
                   location='', args=[], outcome='Unmatch', before=0, after=0, complete=True)
        bad = [None, 4, [], 'event', {**row, 'args': 'x'}, {**row, 'args': [1]},
               {**row, 'kind': 1}, {**row, 'parent': False}, {**row, 'id': True},
               {**row, 'outcome': 'Error'}, {**row, 'cause': []},
               {**row, 'after': -1}, {**row, 'target': None}]
        for invalid in bad:
            with self.subTest(row=invalid):
                with self.assertRaises(ValueError):
                    parse_events([invalid])
        for invalid in (None, {}, 'events'):
            with self.subTest(rows=invalid):
                with self.assertRaises(ValueError):
                    parse_events(invalid)

    def test_resolved_error_keeps_structured_cause(self):
        cause = {'kind': 'InternalFailure', 'origin_id': 1}
        event, = parse_events([dict(id=1, parent=0, kind='rel', target='Program_ok', source='Program_ok',
            location='', args=[], outcome='Error (case_error)', before=0, after=3, complete=True, cause=cause)])
        self.assertEqual(getattr(event, 'cause', None), cause)

class VerificationOutcomeTests(unittest.TestCase):
    def test_validation_report_preserves_rejection_goal_and_kind(self):
        from pathlib import Path
        from types import SimpleNamespace
        import tempfile
        from scripts.property.program_proof import evidence, verify
        for kind, term, outcome in [('Unmatch', '', 'Unmatch'), ('Error', 'case_error', '(Error case_error)')]:
            with self.subTest(kind=kind), tempfile.TemporaryDirectory(dir=evidence.STATE / 'checks') as temp:
                run = Path(temp)
                case = SimpleNamespace(goal=Goal('Program_ok_eval', 'case_input', term, 0, 3, 'g', kind),
                                       run=run / 'different')
                sources = SimpleNamespace(source_sha256={}, theorem_name='Replay.ProgramProof.g')
                report = verify.verify_case(case, sources, run, 60)
                self.assertEqual(report.status, 'rejected')
                self.assertEqual(report.statement, 'Program_ok_eval case_input (Program_ok_paths tt) None '
                                 '{| next_fresh := 0 |} ' + outcome + ' {| next_fresh := 3 |}')
                self.assertEqual(getattr(report, 'outcome_kind', None), kind)

class ReplayCertificateTests(unittest.TestCase):
    def test_sealed_cause_and_concrete_error_definition_are_bound(self):
        from copy import deepcopy
        from pathlib import Path
        import json
        import tempfile
        from scripts.property.program_proof import evidence
        row = dict(id=1, parent=0, kind='rel', source='Program_ok', target='Program_ok',
                   location='', args=['case_input'], outcome='Error (case_error)',
                   before=0, after=0, complete=True, cause=dict(kind='InternalFailure',
                   origin_id=1, origin_source='Program_ok', origin_target='Program_ok',
                   propagated=False, origin_site=dict(kind='ALAbort', location='fixture:4'),
                   leaves=[dict(location='native:4', message='index out of bounds')], decl_location='fixture:0'))
        definition = 'Definition case_error : ExecutionError := InternalErr (InternalFailure "fixture:4" "partial expression failed").\n'
        with tempfile.TemporaryDirectory(dir=evidence.STATE / 'checks') as temp:
            metadata = Path(temp) / 'metadata.json'
            metadata.write_text(json.dumps({'relations': [
                {'name': 'Program_ok_eval', 'constructors': ['| Program_ok_eval_case_0 : True']},
                {'name': 'Program_ok_eval_path', 'constructors': [
                    '| Program_ok_eval_path_case_1 : Error (error_at "fixture:4" (primitive_error ALAbort "partial expression failed"))']}], 'branches': []}))
            checker = getattr(evidence, '_check_error_certificates', None)
            self.assertTrue(callable(checker), 'replay must re-resolve sealed error certificates')
            checker([row], 'From ALCoq Require Import Execution.\n' + definition, metadata)
            for text in (definition.replace('partial expression failed', 'forged'), definition + 'Definition injected := True.\n', definition + definition):
                with self.subTest(text=text), self.assertRaises(ValueError):
                    checker([row], text, metadata)
            tampered = deepcopy(row)
            tampered['cause']['origin_site']['kind'] = 'StructureError'
            with self.assertRaises(ValueError):
                checker([tampered], definition, metadata)
