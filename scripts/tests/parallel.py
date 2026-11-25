"""Run every scripts/tests case in parallel processes.

Discovery matches `python3 -B -m unittest discover -s scripts/tests`. Each unit
runs in its own `python -m unittest` process: a test method by default, a whole
class when it has class fixtures or ordered `test_NN_` steps, a whole module when
it has module fixtures, and the shared-demo group below as one ordered process.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time
import unittest

TESTS = Path(__file__).resolve().parent
ROOT = TESTS.parents[1]
STATE = ROOT / '_opam-testing-theorems'
DURATIONS = STATE / 'checks/scripts-tests-durations.json'

# These read or write the in-place properties/property_replay_demo and its
# ignored publication and .runs state; several select the latest run by mtime.
SHARED_DEMO = (
    'test_property_adapters',
    'test_property_debug',
    'test_property_replay',
    'test_property_rocq',
    'test_property_workflow',
    'test_workflow.WorkflowTests.test_record_input_candidate_derives_from_translated_relations',
)


def flatten(suite):
    for item in suite:
        if isinstance(item, unittest.TestSuite):
            yield from flatten(item)
        else:
            yield item


def has_class_fixture(cls):
    ordered = any(re.match(r'test_\d+_', name) for name in dir(cls))
    return ordered or any(
        getattr(cls, name).__func__ is not getattr(unittest.TestCase, name).__func__
        for name in ('setUpClass', 'tearDownClass'))


def plan(selected):
    loader = unittest.TestLoader()
    # Same import roots as `unittest discover -s scripts/tests` run from ROOT.
    sys.path[:0] = [str(TESTS), str(ROOT)]
    suite = loader.discover(str(TESTS), top_level_dir=str(TESTS))
    if loader.errors:
        raise SystemExit('test discovery failed:\n' + '\n'.join(loader.errors))
    units = {}
    for test in flatten(suite):
        name = test.id()
        if selected and not any(name == s or name.startswith(s + '.') for s in selected):
            continue
        module = sys.modules[type(test).__module__]
        if any(name == s or name.startswith(s + '.') for s in SHARED_DEMO):
            key = 'shared-demo'
        elif hasattr(module, 'setUpModule') or hasattr(module, 'tearDownModule'):
            key = module.__name__
        elif has_class_fixture(type(test)):
            key = name.rsplit('.', 1)[0]
        else:
            key = name
        units.setdefault(key, []).append(name)
    return units


def run_unit(key, names, logs, timeout):
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE='1')
    env['PYTHONPATH'] = os.pathsep.join(filter(None, [str(TESTS), os.environ.get('PYTHONPATH')]))
    log = logs / (re.sub(r'[^A-Za-z0-9_.-]', '_', key) + '.log')
    started = time.monotonic()
    with log.open('w') as stream:
        try:
            result = subprocess.run([sys.executable, '-B', '-m', 'unittest', *names], cwd=ROOT,
                                    env=env, stdout=stream, stderr=subprocess.STDOUT, timeout=timeout)
            returncode = result.returncode
        except subprocess.TimeoutExpired:
            returncode = 'timeout'
    text = log.read_text()
    ran = re.findall(r'^Ran (\d+) tests?', text, re.M)
    return {'unit': key, 'tests': names, 'returncode': returncode, 'log': str(log),
            'ran': int(ran[-1]) if ran else 0, 'seconds': round(time.monotonic() - started, 1)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('tests', nargs='*', help='module, class, or test id prefixes (default: all)')
    parser.add_argument('-j', '--jobs', type=int, default=max(2, min(16, (os.cpu_count() or 4) // 2)))
    parser.add_argument('--timeout', type=int, default=1800, help='seconds per unit')
    parser.add_argument('-v', '--verbose', action='store_true', help='print every finished unit')
    args = parser.parse_args()
    units = plan(args.tests)
    expected = sum(len(names) for names in units.values())
    try:
        previous = json.loads(DURATIONS.read_text())
    except (OSError, ValueError):
        previous = {}
    # Longest known first; unknown units first because they may be long.
    order = sorted(units, key=lambda key: -previous.get(key, float('inf')))
    (STATE / 'checks').mkdir(parents=True, exist_ok=True)
    run = Path(tempfile.mkdtemp(prefix='scripts-tests.', dir=STATE / 'checks'))
    logs = run / 'logs'
    logs.mkdir()
    print(f'{expected} tests in {len(units)} units, {args.jobs} jobs; evidence: {run}', flush=True)
    started = time.monotonic()
    results = []
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        futures = [pool.submit(run_unit, key, units[key], logs, args.timeout) for key in order]
        for future in as_completed(futures):
            result = future.result()
            results.append(result)
            ok = result['returncode'] == 0
            if args.verbose or not ok:
                print(f"[{len(results):3d}/{len(units)}] {'ok  ' if ok else 'FAIL'} "
                      f"{result['seconds']:6.1f}s {result['unit']}", flush=True)
            if not ok:
                print(Path(result['log']).read_text()[-4000:], flush=True)
    wall = round(time.monotonic() - started, 1)
    failed = [r for r in results if r['returncode'] != 0]
    ran = sum(r['ran'] for r in results)
    status = 'passed' if not failed and ran == expected else 'failed'
    report = {'status': status, 'finished': datetime.now(timezone.utc).isoformat(),
              'wall_seconds': wall, 'jobs': args.jobs, 'expected_tests': expected, 'ran_tests': ran,
              'failed_units': [r['unit'] for r in failed],
              'units': sorted(results, key=lambda r: -r['seconds'])}
    (run / 'report.json').write_text(json.dumps(report, indent=2) + '\n')
    if not args.tests:
        DURATIONS.write_text(json.dumps({r['unit']: r['seconds'] for r in results}, indent=2) + '\n')
    for result in report['units'][:5]:
        print(f"slowest {result['seconds']:6.1f}s {result['unit']}")
    print(f"{status}: ran {ran}/{expected} tests, {len(failed)} failed units, {wall}s wall; {run / 'report.json'}")
    return 0 if status == 'passed' else 1


if __name__ == '__main__':
    sys.exit(main())
