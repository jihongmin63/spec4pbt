"""Retain the identity of a mapped build plugin that installation removes."""
import hashlib
from pathlib import Path
import runpy
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
COMMON = runpy.run_path(str(HERE.parent / 'run.py'))
STATE = COMMON['STATE'] / 'engine-extension/invocation-tests'


class InvocationIdentity(unittest.TestCase):
    def test_removed_build_plugin_has_observed_hash(self):
        STATE.mkdir(parents=True, exist_ok=True)
        directory = Path(tempfile.mkdtemp(dir=STATE))
        plugin = directory / 'quickchick_temporary_plugin.cmxs'
        payload = b'build-plugin-identity' * 4096
        plugin.write_bytes(payload)
        child = directory / 'map_and_remove.py'
        child.write_text('import mmap, time\nfrom pathlib import Path\n'
                         f'p = Path({str(plugin)!r})\n'
                         'with p.open("rb") as f, mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ) as mapping:\n'
                         '    time.sleep(0.3)\n    p.unlink()\n    time.sleep(0.1)\n')
        report = directory / 'mapping.resources.json'
        result = COMMON['invoke'](directory, 'mapping', [sys.executable,
            str(HERE.parent / 'resources.py'), '--cpus', '2', '--memory-mib', '128',
            '--virtual-mib', '256', '--timeout', '5', '--report', str(report),
            '--', sys.executable, str(child)], 5)
        self.assertEqual(result['returncode'], 0)
        self.assertTrue(result['identity_complete'])
        self.assertFalse(plugin.exists())
        self.assertEqual(result['mapped_plugins'][str(plugin)], hashlib.sha256(payload).hexdigest())


if __name__ == '__main__':
    unittest.main()
