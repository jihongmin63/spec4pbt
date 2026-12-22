"""Exercise shared probe publication without invoking a native compiler."""
from __future__ import annotations

from contextlib import ExitStack
import copy
import hashlib
import importlib
import json
import multiprocessing
import os
from pathlib import Path
import shutil
import stat
import tarfile
import tempfile
import unittest
from unittest.mock import patch

from scripts.property.program_proof import evidence, native


HARNESS = ('dune', 'probe.ml', 'replay_data.ml', 'proof_trace.ml', 'recording.patch')
TRANSLATOR = ('coq_ir.ml', 'naming.ml', 'context.ml', 'data.ml', 'emit_data.ml')
FILES = {'baseline/probe.exe', 'recording/probe.exe', 'manifest.json',
         'logs/recording-patch.log', 'logs/baseline-build.log',
         'logs/recording-build.log', 'logs/frontend-version.log'}


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def writable(path: Path) -> None:
    """Only test fixtures are made writable for cleanup or deliberate corruption."""
    if path.is_dir() and not path.is_symlink():
        path.chmod(0o755)
        for child in path.iterdir():
            writable(child)
    elif not path.is_symlink():
        path.chmod(0o644)


def concurrent_ensure(cache: str, queue) -> None:
    from scripts.property.program_proof import shared_probe
    try:
        result = shared_probe.ensure(timeout=10, cache_root=Path(cache))
        queue.put((result.key, result.created, None))
    except Exception as error:
        queue.put((None, None, repr(error)))


class SharedProbeTests(unittest.TestCase):
    def setUp(self):
        try:
            self.cache_module = importlib.import_module(
                'scripts.property.program_proof.shared_probe')
        except ImportError:
            self.fail('shared probe cache has not been implemented')
        checks = evidence.STATE / 'checks'
        checks.mkdir(parents=True, exist_ok=True)
        self.temp = Path(tempfile.mkdtemp(prefix='shared-probe-test.', dir=checks))
        self.addCleanup(self.cleanup)
        self.state = self.temp / 'state'
        self.state.mkdir()
        self.cache = self.state / 'cache'
        self.source = self.temp / 'sources'
        self.harness = self.source / 'harness'
        self.harness.mkdir(parents=True)
        staged = self.source / 'translator/src'
        staged.mkdir(parents=True)
        for name in HARNESS:
            (self.harness / name).write_text(name + '\n')
        (self.harness / 'recording.patch').write_text(
            '--- a/p4spec/lib/interp/interp-al/interp.ml\n'
            '+++ b/p4spec/lib/interp/interp-al/interp.ml\n'
            '@@ -1 +1 @@\n-let x = 0\n+let x = 1\n')
        for name in TRANSLATOR:
            (staged / name).write_text(name + '\n')
        original = self.temp / 'upstream/p4spec/lib/interp/interp-al'
        original.mkdir(parents=True)
        (original / 'interp.ml').write_text('let x = 0\n')
        (original / 'ctx.ml').write_text('let context = ()\n')
        self.archive = self.temp / 'frontend.tar'
        with tarfile.open(self.archive, 'w') as bundle:
            bundle.add(self.temp / 'upstream/p4spec', arcname='p4spec')
        self.frontend = {'archive_sha256': digest(self.archive)}
        self.counter = self.temp / 'builds'
        self.wrapper = self.temp / 'frontend-env.sh'
        builder = self.temp / 'frontend.py'
        builder.write_text('''import os, pathlib, sys, time
args = sys.argv[1:]
assert all(os.environ.get(k) == '1' for k in ('JOBS', 'OPAMJOBS', 'PYTHONDONTWRITEBYTECODE'))
base = pathlib.Path(__file__).parent
if args == ['frontend', 'ocamlopt', '-version']:
    print('5.1.1')
elif args == ['frontend', 'dune', '--version']:
    print('3.16.0')
else:
    assert args[:4] == ['frontend', 'dune', 'build', '--root'], args
    assert args[5:] == ['-j', '1', 'p4spec/plan_proof/probe.exe'], args
    root = pathlib.Path(args[4])
    for name in ('probe.ml', 'replay_data.ml', 'dune', 'coq_ir.ml', 'naming.ml', 'context.ml', 'data.ml', 'emit_data.ml'):
        assert (root / 'p4spec/plan_proof' / name).is_file(), name
    assert (root / 'p4spec/lib/interp/interp-al/proof_trace.ml').is_file()
    expected = 'let x = 1\\n' if root.name == 'recording' else 'let x = 0\\n'
    assert (root / 'p4spec/lib/interp/interp-al/interp.ml').read_text() == expected
    with (base / 'builds').open('a') as output:
        output.write(root.name + '\\n')
    time.sleep(0.05)
    if (base / 'fail').exists():
        print('controlled build failure')
        sys.exit(3)
    target = root / '_build/default/p4spec/plan_proof/probe.exe'
    target.parent.mkdir(parents=True)
    target.write_text('#!/bin/sh\\nprintf "' + root.name + '\\\\n"\\n')
    target.chmod(0o755)
    print('controlled build succeeded')
''')
        self.wrapper.write_text('exec python3 -B "' + str(builder) + '" "$@"\n')
        self.stack = ExitStack()
        self.addCleanup(self.stack.close)
        self.stack.enter_context(patch.object(evidence, 'STATE', self.state))
        self.stack.enter_context(patch.object(native, 'ROOT', self.source))
        self.stack.enter_context(patch.object(native, 'HARNESS', self.harness))
        self.stack.enter_context(patch.object(native, 'ORIGINAL_INTERP_SHA256',
                                              digest(original / 'interp.ml')))
        self.stack.enter_context(patch.object(native, 'ORIGINAL_CTX_SHA256',
                                              digest(original / 'ctx.ml')))
        self.stack.enter_context(patch.object(native, '_frontend_source',
                                              return_value=(self.archive, self.frontend)))
        self.stack.enter_context(patch.dict(os.environ, {
            'PROGRAM_PROOF_FRONTEND_ENV': str(self.wrapper),
            'JOBS': '8', 'OPAMJOBS': '8', 'PYTHONDONTWRITEBYTECODE': '1'}))

    def cleanup(self):
        writable(self.temp)
        shutil.rmtree(self.temp)

    def ensure(self):
        return self.cache_module.ensure(timeout=10, cache_root=self.cache)

    def test_build_publishes_only_executables_logs_and_manifest_and_reuses(self):
        first = self.ensure()
        self.assertTrue(first.created)
        self.assertEqual(first.path, self.cache / first.key)
        self.assertEqual({str(p.relative_to(first.path)) for p in first.path.rglob('*')
                          if p.is_file()}, FILES)
        self.assertEqual(self.counter.read_text(), 'baseline\nrecording\n')
        self.assertIn('patching file p4spec/lib/interp/interp-al/interp.ml',
                      (first.path / 'logs/recording-patch.log').read_text())
        self.assertEqual(first.manifest_sha256, digest(first.path / 'manifest.json'))
        self.assertGreater(first.seconds, 0)
        second = self.ensure()
        self.assertFalse(second.created)
        self.assertEqual(second.path, first.path)
        self.assertEqual(second.manifest_sha256, first.manifest_sha256)
        self.assertEqual(self.counter.read_text(), 'baseline\nrecording\n')
        self.assertEqual(self.cache_module.validate(first.path, timeout=10), first.manifest_sha256)

    def test_publication_keeps_execute_bits_and_is_read_only(self):
        result = self.ensure()
        for path in [result.path, *result.path.rglob('*')]:
            expected = 0o555 if path.is_dir() or path.name == 'probe.exe' else 0o444
            self.assertEqual(stat.S_IMODE(path.stat().st_mode), expected, str(path))

    def test_success_removes_only_its_own_private_build_tree(self):
        previous = self.state / 'checks/shared-probe.previous'
        previous.mkdir(parents=True)
        (previous / 'evidence').write_text('preserve previous evidence')
        first = self.ensure()
        self.assertEqual(set((self.state / 'checks').glob('shared-probe.*')), {previous})
        self.assertEqual((previous / 'evidence').read_text(), 'preserve previous evidence')
        self.assertTrue(first.path.is_dir())
        self.assertEqual(self.cache_module.validate(first.path, timeout=10), first.manifest_sha256)

    def test_concurrent_ensure_builds_one_pair(self):
        context = multiprocessing.get_context('fork')
        queue = context.Queue()
        processes = [context.Process(target=concurrent_ensure, args=(str(self.cache), queue))
                     for _ in range(3)]
        for process in processes:
            process.start()
        for process in processes:
            process.join(20)
            if process.is_alive():
                process.kill()
                process.join()
                self.fail('shared probe ensure did not finish')
            self.assertEqual(process.exitcode, 0)
        results = [queue.get(timeout=2) for _ in processes]
        self.assertEqual([error for _, _, error in results], [None, None, None])
        self.assertEqual(len({key for key, _, _ in results}), 1)
        self.assertEqual(sum(created for _, created, _ in results), 1)
        self.assertEqual(self.counter.read_text(), 'baseline\nrecording\n')

    def test_tampered_executables_logs_or_manifest_are_rejected_without_rebuild(self):
        result = self.ensure()
        for name in ('baseline/probe.exe', 'recording/probe.exe',
                     'logs/recording-patch.log', 'logs/frontend-version.log', 'manifest.json'):
            with self.subTest(name=name):
                path = result.path / name
                data = path.read_bytes()
                mode = stat.S_IMODE(path.stat().st_mode)
                path.chmod(0o644)
                path.write_bytes(data + b'corrupted\n')
                path.chmod(mode)
                with self.assertRaises(ValueError):
                    self.ensure()
                path.chmod(0o644)
                path.write_bytes(data)
                path.chmod(mode)
        self.assertEqual(self.counter.read_text(), 'baseline\nrecording\n')

    def test_extra_missing_or_symlink_entries_are_rejected(self):
        result = self.ensure()
        result.path.chmod(0o755)
        for extra in ('unexpected', '_build'):
            with self.subTest(extra=extra):
                path = result.path / extra
                path.mkdir()
                path.chmod(0o555)
                result.path.chmod(0o555)
                with self.assertRaises(ValueError):
                    self.cache_module.validate(result.path, timeout=10)
                result.path.chmod(0o755)
                path.rmdir()
        original = result.path / 'logs/baseline-build.log'
        original.parent.chmod(0o755)
        data = original.read_bytes()
        original.unlink()
        with self.assertRaises(ValueError):
            self.cache_module.validate(result.path, timeout=10)
        original.symlink_to(self.wrapper)
        with self.assertRaises(ValueError):
            self.cache_module.validate(result.path, timeout=10)
        original.unlink()
        original.write_bytes(data)
        original.chmod(0o444)

    def test_manifest_identity_inventory_and_hash_changes_are_rejected(self):
        result = self.ensure()
        path = result.path / 'manifest.json'
        original = json.loads(path.read_text())
        changes = [dict(original, key='0' * 64), dict(original, identity={}),
                   dict(original, binary_sha256={}), dict(original, log_sha256={})]
        boolean_jobs = copy.deepcopy(original)
        boolean_jobs['identity']['build_jobs'] = True
        changes += [boolean_jobs, dict(original, schema_version=True)]
        for index, changed in enumerate(changes):
            with self.subTest(change=index):
                path.chmod(0o644)
                path.write_text(json.dumps(changed, indent=2) + '\n')
                path.chmod(0o444)
                with self.assertRaises(ValueError):
                    self.cache_module.validate(result.path, timeout=10)
        self.assertEqual(self.counter.read_text(), 'baseline\nrecording\n')

    def test_input_identity_covers_each_harness_and_staged_translator_file(self):
        identity = self.cache_module._identity(10)
        key = self.cache_module._key(identity)
        paths = [*(self.harness / name for name in HARNESS),
                 *(self.source / 'translator/src' / name for name in TRANSLATOR),
                 self.wrapper]
        for path in paths:
            with self.subTest(path=path):
                content = path.read_bytes()
                path.write_bytes(content + b'\n')
                self.assertNotEqual(self.cache_module._key(self.cache_module._identity(10)), key)
                path.write_bytes(content)
        for attribute in ('ORIGINAL_INTERP_SHA256', 'ORIGINAL_CTX_SHA256'):
            with self.subTest(attribute=attribute), patch.object(native, attribute, 'f' * 64):
                self.assertNotEqual(self.cache_module._key(self.cache_module._identity(10)), key)
        with patch.dict(self.frontend, archive_sha256='f' * 64):
            with self.assertRaises(ValueError):
                self.cache_module._identity(10)

    def test_version_changes_invalidate_the_identity(self):
        first = self.cache_module._key(self.cache_module._identity(10))
        builder = self.temp / 'frontend.py'
        original = builder.read_text()
        for old, new in [('5.1.1', '5.1.2'), ('3.16.0', '3.17.0')]:
            with self.subTest(version=old):
                builder.write_text(original.replace(old, new))
                self.assertNotEqual(self.cache_module._key(self.cache_module._identity(10)), first)
        builder.write_text(original)

    def test_failed_build_is_preserved_and_not_published(self):
        (self.temp / 'fail').touch()
        with self.assertRaises(self.cache_module.CompilationError):
            self.ensure()
        self.assertFalse(any(p.is_dir() for p in self.cache.iterdir()))
        logs = list((self.state / 'checks').rglob('baseline-build.log'))
        self.assertEqual(len(logs), 1)
        self.assertIn('controlled build failure', logs[0].read_text())
        self.assertTrue(list((self.state / 'checks').rglob('interp.ml')))

    def test_sources_changed_during_build_are_not_published(self):
        original_build = self.cache_module._build

        def changed(*args):
            result = original_build(*args)
            with (self.source / 'translator/src/data.ml').open('a') as stream:
                stream.write('changed\n')
            return result

        with patch.object(self.cache_module, '_build', changed):
            with self.assertRaises(ValueError):
                self.ensure()
        self.assertFalse(any(p.is_dir() for p in self.cache.iterdir()))

    def test_inputs_changed_after_identity_are_rejected_on_reuse(self):
        self.ensure()
        original_identity = self.cache_module._identity
        changed = False

        def changed_after_read(timeout):
            nonlocal changed
            identity = original_identity(timeout)
            if not changed:
                with (self.source / 'translator/src/data.ml').open('a') as stream:
                    stream.write('changed while waiting for the lock\n')
                changed = True
            return identity

        with patch.object(self.cache_module, '_identity', changed_after_read):
            with self.assertRaises(ValueError):
                self.ensure()
        self.assertEqual(self.counter.read_text(), 'baseline\nrecording\n')

    def test_invalid_timeout_or_cache_outside_target_state_is_rejected(self):
        with self.assertRaises(ValueError):
            self.cache_module.ensure(timeout=0, cache_root=self.cache)
        with self.assertRaises(ValueError):
            self.cache_module.ensure(timeout=10, cache_root=self.temp / 'outside')


if __name__ == '__main__':
    unittest.main()
