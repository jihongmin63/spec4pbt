"""Representation and provenance regressions for the N/Type program pipeline."""
from pathlib import Path
import json
import tempfile
import unittest

from scripts.property.program_proof import evidence

ROOT = evidence.ROOT


class MigrationTests(unittest.TestCase):
    def test_native_emitter_matches_translation_type_conventions(self):
        self.assertEqual((ROOT / 'scripts/property/native/program_proof/emit_data.ml').read_text(),
                         (ROOT / 'translator/src/emit_data.ml').read_text())

    def test_monomorphic_relation_is_checked_against_metadata(self):
        with tempfile.TemporaryDirectory(dir=evidence.STATE / 'checks') as temp:
            root = Path(temp)
            generated = root / 'spec/Generated'
            generated.mkdir(parents=True)
            text = 'Monomorphic Inductive execute : Prop :=\n| done : execute.\n'
            (generated / 'InductiveRelations_0000.v').write_text(text)
            metadata = {'relations': [{'name': 'execute', 'constructors': ['| done : execute']} ]}
            (root / 'spec/replay-metadata.json').write_text(json.dumps(metadata))
            backend = root / 'backend'
            backend.write_text('fixture')
            values = {
                'translation.json': {'profile': 'p4', 'code_generation_complete': True,
                    'output_files': [{'path': 'Generated/InductiveRelations_0000.v',
                                      'sha256': evidence._sha256(generated / 'InductiveRelations_0000.v')}],
                    'inputs': [], 'extern_bindings': {}, 'extern_model_sha256': None},
                'source-provenance.json': {'input_sources': [], 'environment_sha256': {},
                    'translator_sha256': {}, 'backend': {'path': str(backend),
                                                        'sha256': evidence._sha256(backend)}},
                'proof-source-manifest.json': {'source_sha256': {}},
            }
            for name, value in values.items():
                (root / name).write_text(json.dumps(value))
            evidence.load_translation(root)
            metadata['relations'][0]['name'] = 'absent'
            (root / 'spec/replay-metadata.json').write_text(json.dumps(metadata))
            with self.assertRaisesRegex(ValueError, 'metadata relation absent'):
                evidence.load_translation(root)

    def test_cli_exposes_fresh_translation_and_replay(self):
        import subprocess
        prepared = subprocess.run(['python3', '-B', '-m',
            'scripts.property.program_proof', 'prepare-translation', '--help'],
            cwd=ROOT, capture_output=True, text=True)
        self.assertEqual(prepared.returncode, 0, prepared.stderr)
        replay = subprocess.run(['python3', '-B', '-m',
            'scripts.property.program_proof', 'from-replay', '--help'],
            cwd=ROOT, capture_output=True, text=True)
        self.assertIn('--replay-evidence', replay.stdout)

    def test_numeric_replay_comparison_preserves_values_and_strings(self):
        from scripts.property.program_proof.comparison import case_terms
        old = ('Definition case_input : T := (Ctor (8%nat) "1%nat").\n'
               'Definition case_expected : U := (Out (-1%Z)).\n'
               'Definition case_final : State := {| next_fresh := 46 |}.\n')
        new = old.replace('(8%nat)', '(8%N)')
        self.assertEqual(case_terms(old), case_terms(new))
        self.assertNotEqual(case_terms(old), case_terms(new.replace('(8%N)', '(9%N)')))
        self.assertNotEqual(case_terms(old), case_terms(new.replace('"1%nat"', '"1%N"')))
        self.assertNotEqual(case_terms(old), case_terms(new.replace(':= 46', ':= 45')))
        self.assertNotEqual(case_terms(old), case_terms(new.replace('(-1%Z)', '(1%Z)')))
        with self.assertRaises(ValueError):
            case_terms(new.replace('Definition case_expected', 'Definition other'))


if __name__ == '__main__':
    unittest.main()
