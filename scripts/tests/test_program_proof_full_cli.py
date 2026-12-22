"""The full verifier accepts an explicit rejection input without changing old flags."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from scripts.property.program_proof import evidence
from scripts.tests import program_proof_full
from types import SimpleNamespace


class FullProofCLITests(unittest.TestCase):
    def table_case(self, rows, branches):
        temp = tempfile.TemporaryDirectory(dir=evidence.STATE / 'checks')
        self.addCleanup(temp.cleanup)
        metadata = Path(temp.name) / 'metadata.json'
        metadata.write_text(json.dumps({'branches': branches}))
        return SimpleNamespace(events=rows, translation=SimpleNamespace(metadata_path=metadata))

    def test_p4_table_gate_rejects_absent_rows(self):
        with self.assertRaisesRegex(RuntimeError, 'table row'):
            program_proof_full._require_p4_table_rows(self.table_case([], []))

    def test_p4_table_gate_rejects_unbound_branch_triples(self):
        row = SimpleNamespace(kind='clause', source='actual_table:row:0', target='actual_table', location='spec:1')
        with self.assertRaisesRegex(RuntimeError, 'metadata'):
            program_proof_full._require_p4_table_rows(self.table_case([row], []))

    def test_p4_table_gate_accepts_exact_metadata_row(self):
        row = SimpleNamespace(kind='clause', source='actual_table:row:0', target='actual_table', location='spec:1')
        self.assertEqual(program_proof_full._require_p4_table_rows(self.table_case([row],
            [{'call': 'actual_table', 'id': 'actual_table:row:0', 'location': 'spec:1'}])), 1)

    def test_explicit_rejection_input_is_parsed_before_translation_validation(self):
        with tempfile.TemporaryDirectory(dir=evidence.STATE / 'checks') as temp:
            missing = Path(temp) / 'missing-translation'
            result = subprocess.run([sys.executable, '-B', 'scripts/tests/program_proof_full.py',
                '--translation', str(missing), '--reject-input',
                str(evidence.ROOT / 'scripts/tests/fixtures/program_proof/type_error.p4')],
                cwd=evidence.ROOT, capture_output=True, text=True)
            self.assertTrue(result.stdout.strip().startswith('{'), result.stderr)
            report = json.loads(result.stdout)
            self.assertEqual(report['status'], 'incomplete')
            self.assertIn(str(missing), report['reason'])
            self.assertEqual(result.returncode, 2)
