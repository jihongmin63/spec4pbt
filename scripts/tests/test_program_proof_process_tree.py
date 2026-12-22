"""Exercise cleanup using only subprocesses created by these tests."""
from dataclasses import replace
import json
import os
from pathlib import Path
import selectors
import signal
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from scripts.property.program_proof import process_tree


STATE = Path(__file__).resolve().parents[2] / '_opam-testing-theorems/checks'


class ProcessTreeTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(prefix='process-tree.', dir=STATE)
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)

    def script(self, name, code):
        target = self.root / (name + '.py')
        target.write_text(code)
        return target

    def ready(self, process):
        with selectors.DefaultSelector() as selector:
            selector.register(process.stdout, selectors.EVENT_READ)
            if not selector.select(10):
                self.fail('test-owned subprocess did not publish readiness')
        line = process.stdout.readline()
        self.assertTrue(line, 'test-owned subprocess exited before readiness')
        result = json.loads(line)
        if isinstance(result, list):
            descriptors = []
            for pid in result:
                try:
                    descriptors.append((pid, os.pidfd_open(pid)))
                except ProcessLookupError:
                    continue
            # Independent test cleanup keeps a regression from leaking test
            # children, even if the production traversal fails mid-operation.
            def cleanup():
                for pid, descriptor in descriptors:
                    try:
                        signal.pidfd_send_signal(descriptor, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                for pid, descriptor in descriptors:
                    try:
                        os.waitid(os.P_PIDFD, descriptor, os.WEXITED)
                    except ChildProcessError:
                        pass
                    finally:
                        os.close(descriptor)
            self.addCleanup(cleanup)
        return result

    def spawn(self, script, **kwargs):
        tree = process_tree.ProcessTree.spawn([sys.executable, str(script)],
            cwd=self.root, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, **kwargs)
        self.addCleanup(tree.process.stdout.close)
        self.addCleanup(tree.process.stderr.close)
        self.addCleanup(tree.close)
        self.addCleanup(lambda: tree.terminate(timeout=5))
        return tree

    def sentinel(self):
        script = self.script('sentinel', 'import json,os,signal\nprint(json.dumps(os.getpid()),flush=True)\nsignal.pause()\n')
        process = subprocess.Popen([sys.executable, str(script)], cwd=self.root,
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        def cleanup():
            if process.poll() is None:
                process.kill()
            process.wait(timeout=5)
            process.stdout.close()
            process.stderr.close()
        self.addCleanup(cleanup)
        self.ready(process)
        return process

    def tree_scripts(self, *, intermediate_exit=False, root_exit=False):
        grandchild = self.script('grandchild',
            'import json,os,signal\nprint(json.dumps(os.getpid()),flush=True)\nsignal.pause()\n')
        child = self.script('child',
            'import json,os,signal,subprocess,sys\n'
            f'p=subprocess.Popen([sys.executable,{str(grandchild)!r}],stdout=subprocess.PIPE,text=True,start_new_session=True)\n'
            'pid=json.loads(p.stdout.readline())\n'
            'print(json.dumps([os.getpid(),pid]),flush=True)\n' +
            ('os._exit(0)\n' if intermediate_exit else 'signal.pause()\n'))
        return self.script('worker',
            'import json,os,signal,subprocess,sys\n'
            f'p=subprocess.Popen([sys.executable,{str(child)!r}],stdout=subprocess.PIPE,text=True,start_new_session=True)\n'
            'pids=json.loads(p.stdout.readline())\n' +
            ('p.wait()\n' if intermediate_exit else '') +
            'print(json.dumps([os.getpid()]+pids),flush=True)\n' +
            ('sys.exit(0)\n' if root_exit else 'signal.pause()\n'))

    def assert_gone(self, pids):
        for pid in pids:
            self.assertFalse(Path('/proc', str(pid)).exists(), f'owned PID {pid} remains, including as a zombie')

    def test_new_session_child_and_grandchild_are_killed_and_reaped(self):
        sentinel = self.sentinel()
        tree = self.spawn(self.tree_scripts())
        pids = self.ready(tree.process)
        self.assertNotEqual(os.getpgid(pids[0]), os.getpgid(pids[1]))
        self.assertNotEqual(os.getpgid(pids[1]), os.getpgid(pids[2]))
        tree.terminate(timeout=5)
        self.assert_gone(pids)
        self.assertIsNone(sentinel.poll())
        tree.terminate(timeout=5)

    def test_exited_intermediate_does_not_orphan_its_new_session_child(self):
        tree = self.spawn(self.tree_scripts(intermediate_exit=True))
        pids = self.ready(tree.process)
        # This child did not exist in the manager's spawn-time baseline.
        sentinel = self.sentinel()
        tree.terminate(timeout=5)
        self.assert_gone(pids)
        self.assertIsNone(sentinel.poll())

    def test_exited_root_still_collects_marked_adopted_descendants(self):
        tree = self.spawn(self.tree_scripts(intermediate_exit=True, root_exit=True))
        pids = self.ready(tree.process)
        tree.process.wait(timeout=5)
        tree.terminate(timeout=5)
        self.assert_gone(pids)

    def external_cwd_worker(self, *, root_exit=False):
        child = self.script('external_cwd_child',
            'import json,os,signal\nprint(json.dumps(os.getpid()),flush=True)\nsignal.pause()\n')
        return self.script('external_cwd_worker',
            'import json,os,signal,subprocess,sys\n'
            f'p=subprocess.Popen([sys.executable,{str(child)!r}],cwd="/tmp",stdout=subprocess.PIPE,text=True,start_new_session=True)\n'
            'pid=json.loads(p.stdout.readline())\n'
            'print(json.dumps([os.getpid(),pid]),flush=True)\n' +
            ('sys.exit(0)\n' if root_exit else 'signal.pause()\n'))

    def test_owned_external_corpus_cwd_child_is_reaped_without_touching_sentinel(self):
        sentinel = self.sentinel()
        tree = self.spawn(self.external_cwd_worker())
        pids = self.ready(tree.process)
        self.assertEqual(os.readlink(f'/proc/{pids[1]}/cwd'), '/tmp')
        tree.terminate(timeout=5)
        self.assert_gone(pids)
        self.assertIsNone(sentinel.poll())

    def test_adopted_external_corpus_cwd_child_is_reaped(self):
        tree = self.spawn(self.external_cwd_worker(root_exit=True))
        pids = self.ready(tree.process)
        tree.process.wait(timeout=5)
        tree.terminate(timeout=5)
        self.assert_gone(pids)

    def test_children_spawned_by_nonleader_threads_are_discovered(self):
        child = self.script('thread_child', 'import signal\nsignal.pause()\n')
        worker = self.script('thread_worker',
            'import json,os,queue,signal,subprocess,sys,threading\n'
            'q=queue.Queue()\n'
            'def launch():\n'
            f' p=subprocess.Popen([sys.executable,{str(child)!r}],start_new_session=True)\n'
            ' q.put(p.pid)\n'
            ' threading.Event().wait()\n'
            'threading.Thread(target=launch).start()\n'
            'print(json.dumps([os.getpid(),q.get()]),flush=True)\n'
            'signal.pause()\n')
        tree = self.spawn(worker)
        pids = self.ready(tree.process)
        tree.terminate(timeout=5)
        self.assert_gone(pids)

    def test_shared_process_group_never_signals_unrelated_sentinel(self):
        sentinel = self.sentinel()
        worker = self.script('shared_group',
            'import json,os,signal\nprint(json.dumps([os.getpid()]),flush=True)\nsignal.pause()\n')
        tree = self.spawn(worker, start_new_session=False)
        pids = self.ready(tree.process)
        self.assertEqual(os.getpgid(tree.pid), os.getpgid(sentinel.pid))
        tree.terminate(timeout=5)
        self.assert_gone(pids)
        self.assertIsNone(sentinel.poll())

    def test_existing_direct_child_cannot_be_claimed_as_an_owned_tree(self):
        sentinel = self.sentinel()
        with self.assertRaises(process_tree.OwnershipError):
            process_tree.ProcessTree(sentinel, owner='invented', baseline=set())
        self.assertIsNone(sentinel.poll())

    def test_reused_pid_token_is_rejected_without_signaling_worker(self):
        worker = self.script('token_worker',
            'import json,os,signal\nprint(json.dumps([os.getpid()]),flush=True)\nsignal.pause()\n')
        tree = self.spawn(worker)
        self.ready(tree.process)
        original = process_tree._read_process
        def reused(pid):
            info = original(pid)
            return replace(info, identity=replace(info.identity, starttime=info.identity.starttime + 1)) \
                if info is not None and pid == tree.pid else info
        with patch.object(process_tree, '_read_process', side_effect=reused):
            with self.assertRaises(process_tree.OwnershipError):
                tree.terminate(timeout=1)
        self.assertIsNone(tree.process.poll())

    def test_supplied_env_preserves_resource_flags_and_ownership_is_not_global(self):
        worker = self.script('env_worker',
            'import json,os,signal\n'
            'print(json.dumps({k:os.environ.get(k) for k in ["CUSTOM","JOBS","OPAMJOBS","PYTHONDONTWRITEBYTECODE"]}),flush=True)\n'
            'signal.pause()\n')
        tree = self.spawn(worker, env={'CUSTOM':'kept'})
        self.assertEqual(self.ready(tree.process),
            {'CUSTOM':'kept','JOBS':'1','OPAMJOBS':'1','PYTHONDONTWRITEBYTECODE':'1'})
        self.assertNotIn(process_tree.OWNER_ENV, os.environ)

    def test_nonfinite_timeouts_are_rejected_without_stopping_worker(self):
        worker = self.script('timeout_worker',
            'import json,os,signal\nprint(json.dumps([os.getpid()]),flush=True)\nsignal.pause()\n')
        tree = self.spawn(worker)
        self.ready(tree.process)
        for timeout in [float('nan'), float('inf'), True, 0]:
            with self.subTest(timeout=timeout), self.assertRaises(ValueError):
                tree.terminate(timeout=timeout)
        self.assertIsNone(tree.process.poll())

    def test_protected_command_identity_is_refused_before_any_signal(self):
        worker = self.script('protected_worker',
            'import json,os,signal\nprint(json.dumps([os.getpid()]),flush=True)\nsignal.pause()\n')
        tree = self.spawn(worker)
        self.ready(tree.process)
        original = process_tree._read_process
        for command in ('rocqworker', 'qc3'):
            def protected(pid):
                info = original(pid)
                return replace(info, command=command) if info is not None and pid == tree.pid else info
            with self.subTest(command=command), patch.object(process_tree, '_read_process', side_effect=protected):
                with self.assertRaises(process_tree.OwnershipError):
                    tree.terminate(timeout=1)
        self.assertIsNone(tree.process.poll())


if __name__ == '__main__':
    unittest.main()
