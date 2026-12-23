#!/usr/bin/env python3
"""Real process tests for limits, cleanup, and unrelated-job isolation."""
import datetime
import json
import os
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[3]
WRAPPER = ROOT / 'environment/quickchick/resources.py'
RUN = ROOT / '_opam-testing-theorems/engine-extension/resource-tests' / datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%dT%H%M%S%fZ')


class Resources(unittest.TestCase):
    def invoke(self, code, memory=128, timeout=5):
        directory = RUN / self._testMethodName
        directory.mkdir(parents=True)
        report = directory / 'resources.json'
        with (directory / 'output.log').open('w') as stream:
            result = subprocess.run([sys.executable, str(WRAPPER), '--cpus', '2',
                                     '--memory-mib', str(memory), '--virtual-mib', '96',
                                     '--timeout', str(timeout), '--report', str(report), '--',
                                     sys.executable, '-c', code], stdout=stream, stderr=subprocess.STDOUT,
                                    timeout=15)
        return result.returncode, json.loads(report.read_text()), (directory / 'output.log').read_text()

    def test_cpu_and_address_space_inherited(self):
        code = '''import os, resource, subprocess, sys
assert len(os.sched_getaffinity(0)) <= 2
assert resource.getrlimit(resource.RLIMIT_AS) == (96*1024*1024,)*2
subprocess.run([sys.executable, '-c', 'import os; assert len(os.sched_getaffinity(0)) <= 2'], check=True)
try:
    bytearray(110*1024*1024)
except MemoryError:
    print('address-space limit enforced')
else:
    raise AssertionError('allocation exceeded hard limit')
'''
        code, report, output = self.invoke(code)
        self.assertEqual(code, 0, output)
        self.assertIsNone(report['termination_reason'])
        self.assertIn('address-space limit enforced', output)

    def test_timeout_kills_owned_group(self):
        code, report, output = self.invoke('import time; time.sleep(10)', timeout=0.2)
        self.assertEqual(code, 124, output)
        self.assertEqual(report['termination_reason'], 'timeout')

    def test_rss_limit_leaves_unrelated_process_alive(self):
        unrelated = subprocess.Popen([sys.executable, '-c', 'import time; time.sleep(15)'], start_new_session=True)
        try:
            code, report, output = self.invoke('''import subprocess, sys, time
subprocess.Popen([sys.executable, '-c', 'import time; x = bytearray(30*1024*1024); time.sleep(10)'])
x = bytearray(30*1024*1024)
time.sleep(10)
''', memory=48)
            self.assertEqual(code, 125, output)
            self.assertEqual(report['termination_reason'], 'rss_limit')
            self.assertGreater(report['peak_rss_bytes'], 48*1024*1024)
            self.assertGreaterEqual(report['peak_tree_processes'], 2)
            self.assertIsNone(unrelated.poll())
        finally:
            unrelated.terminate()
            unrelated.wait()

    def test_compiler_process_groups_still_share_budget(self):
        code, report, output = self.invoke('''import subprocess, sys, time
subprocess.Popen([sys.executable, '-c', 'import time; x = bytearray(30*1024*1024); time.sleep(10)'], process_group=0)
x = bytearray(30*1024*1024)
time.sleep(10)
''', memory=48)
        self.assertEqual(code, 125, output)
        self.assertEqual(report['termination_reason'], 'rss_limit')
        self.assertGreaterEqual(report['peak_tree_processes'], 2)

    def test_descendant_session_still_shares_budget(self):
        code, report, output = self.invoke('''import subprocess, sys, time
subprocess.Popen([sys.executable, '-c', 'import time; x = bytearray(30*1024*1024); time.sleep(10)'], start_new_session=True)
x = bytearray(30*1024*1024)
time.sleep(10)
''', memory=48)
        self.assertEqual(code, 125, output)
        self.assertEqual(report['termination_reason'], 'rss_limit')
        self.assertGreaterEqual(report['peak_tree_processes'], 2)


if __name__ == '__main__':
    unittest.main()
