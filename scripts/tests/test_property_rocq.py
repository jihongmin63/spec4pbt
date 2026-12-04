"""The demo uses translated relations and closed Coq equivalence proofs."""
from pathlib import Path
import json
import subprocess
import sys
import unittest
from unittest.mock import patch

from scripts.property.rocq import render_original


ROOT = Path(__file__).resolve().parents[2]
DEMO = ROOT / 'properties/property_replay_demo'


class RocqTests(unittest.TestCase):
    def test_fixed_original_is_rendered_from_direct_spec_relations(self):
        generated = render_original(
            ROOT / 'specification/property_replay_demo/source/Property.watsup',
            DEMO / 'Property.toml')
        self.assertIn('External_eval x property_paths_0 None {| next_fresh := 0 |}',
                      generated)
        self.assertIn('B_eval b property_paths_1 None property_state_0 (Success c) property_state_1',
                      generated)
        self.assertNotIn('Goal_eval', generated)

        self.assertIn('(property_paths_0 : list PathId)', generated)
        self.assertIn('External_paths tt = property_paths_0 ->', generated)
        self.assertIn('B_paths tt = property_paths_1 ->', generated)
        record = generated.split('Record Input :=', 1)[1].split('}.', 1)[0]
        self.assertNotIn('property_paths', record)
        self.assertNotIn('property_state', record)

    def test_unsupported_execution_contract_is_rejected(self):
        with patch('scripts.property.rocq.publication_plan',
                   return_value={'execution_api_version': 1}):
            with self.assertRaisesRegex(ValueError, 'execution_api_version.*2'):
                render_original(Path('source'), Path('config'), publication=Path('publication'))

    def test_helper_pass_evidence_and_v002_tactic_derivation(self):
        from scripts.tests.property_v2_fixture import prepare_demo
        prop = prepare_demo()
        for script, arguments in (
            ('check.py', []),
            ('run.py', ['--candidate', 'v002', '--derive-only']),
        ):
            process = subprocess.run(
                [sys.executable, str(ROOT / 'scripts' / script),
                 str(prop), *arguments], cwd=ROOT,
                capture_output=True, text=True, timeout=240)
            self.assertEqual(process.returncode, 0,
                             process.stdout + process.stderr)
            reports = sorted((prop / '.runs').glob(
                ('check-' if script == 'check.py' else 'run-') + '*/result.json'),
                key=lambda path: path.stat().st_mtime_ns)
            report = json.loads(reports[-1].read_text())
            self.assertEqual(report['status'], 'passed')
            self.assertIn('property/candidates/v002/Helper.watsup',
                          report['source_hashes'])
            self.assertIn('candidate_v002/PassEvidence.json',
                          report['source_hashes'])
            self.assertIn('candidate_v002/Generated/InductiveRelations_0000.v',
                          report['source_hashes'])
            if script == 'run.py':
                self.assertEqual(report['generator_factory_assumptions'], [])
                self.assertEqual(report['generator_proof'], 'not_checked')
                derived = (reports[-1].parent / 'sources/Derived.v').read_text()
                self.assertIn('Helper_eval', derived)
                self.assertNotIn('Goal_eval', derived)


if __name__ == '__main__':
    unittest.main()
