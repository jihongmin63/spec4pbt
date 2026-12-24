"""The empty-switch harness must preserve existing directories and exact pins."""
from pathlib import Path
import runpy
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
API = runpy.run_path(str(HERE.parent / 'reproduce.py'))
PARENT = HERE.parents[2] / '_opam-testing-theorems/engine-extension/reproduction-tests'


class ReproductionSafety(unittest.TestCase):
    def root(self):
        PARENT.mkdir(parents=True, exist_ok=True)
        root = Path(tempfile.mkdtemp(dir=PARENT))
        (root / 'environment').mkdir()
        (root / 'environment/env.sh').write_text('# immutable environment snapshot\n')
        return root

    def test_existing_destination_is_preserved(self):
        root = self.root()
        destination = root / '_opam-testing-theorems/engine-extension/bootstrap/existing'
        destination.mkdir(parents=True)
        sentinel = destination / 'installation'
        sentinel.write_text('keep')
        with self.assertRaises(FileExistsError):
            API['prepare_snapshot'](root, destination)
        self.assertEqual(sentinel.read_text(), 'keep')
        self.assertEqual(list(destination.iterdir()), [sentinel])

    def test_destination_outside_ignored_bootstrap_is_rejected(self):
        root = self.root()
        destination = root / 'protected'
        with self.assertRaises(ValueError):
            API['prepare_snapshot'](root, destination)
        self.assertFalse(destination.exists())

    def test_snapshot_starts_without_switches(self):
        root = self.root()
        destination = root / '_opam-testing-theorems/engine-extension/bootstrap/fresh'
        initial = API['prepare_snapshot'](root, destination)
        self.assertTrue(all(initial['installation_absent'].values()))
        self.assertEqual((destination / 'environment/env.sh').read_bytes(),
                         (root / 'environment/env.sh').read_bytes())
        self.assertFalse((destination / '_opam-testing-theorems/opam-root/config').exists())

    def test_export_comparison_rejects_changed_package_version(self):
        self.assertFalse(API['same_packages']('installed: ["coq.9.1.1"]',
                                             'installed: ["coq.9.1.2"]'))
        self.assertTrue(API['same_packages']('installed: ["coq.8.20.0"]',
                                            'installed: ["coq.8.20.0" "coq-quickchick.dev"]',
                                            {'coq-quickchick.dev'}))


if __name__ == '__main__':
    unittest.main()
