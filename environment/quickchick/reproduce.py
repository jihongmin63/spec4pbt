#!/usr/bin/env python3
"""Install both pinned environments into a new ignored root and verify them."""
import argparse
import datetime
import fcntl
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
COMMON = runpy.run_path(str(HERE / 'run.py'))
sha, invoke = COMMON['sha'], COMMON['invoke']


def same_packages(expected, actual, extra=frozenset()):
    def installed(text):
        section = re.search(r'^installed:\s*\[(.*?)\]', text, re.M | re.S)
        if section is None:
            raise ValueError('Export has no installed package set')
        return set(re.findall(r'"([^"]+)"', section.group(1)))
    return installed(actual) == installed(expected) | set(extra)


def prepare_snapshot(root, destination):
    root, destination = root.resolve(), destination.resolve()
    parent = root / '_opam-testing-theorems/engine-extension/bootstrap'
    if not destination.is_relative_to(parent) or destination == parent:
        raise ValueError('Reproduction destination must be a new directory under ' + str(parent))
    destination.mkdir(parents=True, exist_ok=False)
    shutil.copytree(root / 'environment', destination / 'environment',
                    ignore=shutil.ignore_patterns('__pycache__', '*.pyc'))
    initial = {
        'installation_absent': {name: not (destination / '_opam-testing-theorems' / name).exists()
            for name in ['opam-root/config', 'qc3-switch/_opam', 'coq-switch/_opam']},
        'environment_inputs': {str(p.relative_to(destination)): sha(p)
            for p in sorted((destination / 'environment').rglob('*')) if p.is_file()},
        'cached_archives': {},
    }
    # Copy source archives only, never a compiler or installed library. Their
    # names and required hashes remain configured in env.sh; setup verifies
    # the bytes again before extraction. An absent cache is downloaded there.
    environment = (root / 'environment/env.sh').read_text()
    for relative in re.findall(r'^(?:archive|qc3_archive)="\$state/(sources/[^"\n]+\.tar\.gz)"$',
                               environment, re.M):
        source = root / '_opam-testing-theorems' / relative
        if source.is_file():
            target = destination / '_opam-testing-theorems' / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(source, target)
            initial['cached_archives'][relative] = sha(target)
    (destination / 'initial.json').write_text(json.dumps(initial, indent=2) + '\n')
    return initial


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--directory', type=Path, help='New directory under the ignored engine-extension/bootstrap/')
    parser.add_argument('--setup-timeout', type=int, default=7200)
    parser.add_argument('--coq-timeout', type=int, default=120)
    parser.add_argument('--validation-timeout', type=int, default=1800)
    args = parser.parse_args()
    if min(args.setup_timeout, args.coq_timeout, args.validation_timeout) <= 0:
        parser.error('All timeouts must be positive')
    os.sched_setaffinity(0, sorted(os.sched_getaffinity(0))[:int(os.environ.get('QC_CPU_LIMIT', '2'))])
    state = ROOT / '_opam-testing-theorems'
    evidence = state / 'engine-extension'
    evidence.mkdir(parents=True, exist_ok=True)
    stamp = datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%dT%H%M%S%fZ')
    destination = (args.directory or evidence / 'bootstrap' / stamp).resolve()
    # The outer lock also covers the copied checkout, whose entry points have
    # their own lock. No heavy work overlaps another original-worktree run.
    with (evidence / 'coq.lock').open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        initial = prepare_snapshot(ROOT, destination)
        protected = [state / name / '_opam/bin/coqc' for name in ['coq-switch', 'qc3-switch']]
        protected = [p for p in protected if p.is_file()]
        manifest = {'initial': initial, 'records': [], 'expectations_met': False,
                    'harness_sha256': sha(Path(__file__)),
                    'protected_before': {str(p): sha(p) for p in protected}}

        def save():
            (destination / 'reproduction.json').write_text(json.dumps(manifest, indent=2) + '\n')

        def run(label, command, timeout):
            supervised = [sys.executable, str(HERE / 'resources.py'),
                '--cpus', os.environ.get('QC_CPU_LIMIT', '2'),
                '--memory-mib', os.environ.get('QC_MEMORY_MIB', '12288'),
                '--virtual-mib', os.environ.get('QC_VIRTUAL_MIB', '12288'),
                '--timeout', str(timeout), '--report', str(destination / (label + '.resources.json')),
                '--', *command]
            manifest['active_stage'] = label
            save()
            result = invoke(destination, label, supervised, timeout)
            manifest['records'].append(dict(label=label, **result))
            save()
            ok = result['returncode'] == 0 and result['identity_complete'] and result['resources']['termination_reason'] is None
            print(label, 'PASS' if ok else 'FAIL', flush=True)
            if not ok:
                raise RuntimeError('Reproduction stage failed: ' + label)

        save()
        print(destination, flush=True)
        try:
            entry = ['bash', str(destination / 'environment/env.sh')]
            run('setup-qc3', entry + ['setup-qc3'], args.setup_timeout)
            run('qc3-regression', [sys.executable, str(destination / 'environment/quickchick/regress.py'),
                                   '--timeout', str(args.coq_timeout)], args.validation_timeout)
            run('setup-tt', entry + ['setup'], args.setup_timeout)
            run('check-tt', entry + ['check'], args.validation_timeout)
            local = destination / '_opam-testing-theorems'
            comparisons = {}
            for name, switch, expected in [
                    ('qc3', 'qc3-switch', 'environment/quickchick/opam-switch.export'),
                    ('tt', 'coq-switch', 'environment/opam-switch.export')]:
                target = destination / (name + '-installed.export')
                run(name + '-export', ['opam', 'switch', 'export', '--root=' + str(local / 'opam-root'),
                                      '--switch=' + str(local / switch), '--full', str(target)], 60)
                comparisons[name] = {'expected_sha256': sha(destination / expected), 'actual_sha256': sha(target),
                    'matches': same_packages((destination / expected).read_text(), target.read_text(),
                                             {'coq-quickchick.dev'} if name == 'tt' else set())}
            pins = re.findall(r'src:\s*"([^"]*testing-theorems-artifact-context/QuickChick)"',
                              (destination / 'tt-installed.export').read_text())
            expected_pin = (local / 'sources/testing-theorems-artifact-context/QuickChick').as_uri()
            manifest['exports'] = comparisons
            manifest['tt_pin'] = {'actual': pins, 'expected': expected_pin, 'matches': pins == [expected_pin]}
            manifest['protected_after'] = {str(p): sha(p) for p in protected}
            manifest['expectations_met'] = (all(x['matches'] for x in comparisons.values())
                and manifest['tt_pin']['matches'] and manifest['protected_before'] == manifest['protected_after'])
            manifest.pop('active_stage', None)
        except Exception as error:
            # Preserve successful installer resource reports even if metadata
            # collection or a subsequent validation fails.
            manifest['error'] = repr(error)
            raise
        finally:
            save()
        raise SystemExit(0 if manifest['expectations_met'] else 1)


if __name__ == '__main__':
    main()
