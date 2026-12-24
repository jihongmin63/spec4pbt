"""Bootstrap must neither borrow nor overwrite another switch's compiler state."""
import json
import fcntl
import time
import os
from contextlib import nullcontext
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[3]


class BootstrapEnvironment(unittest.TestCase):
    def bootstrap_environment(self, installed):
        parent = ROOT / "_opam-testing-theorems/engine-extension/environment-tests"
        parent.mkdir(parents=True, exist_ok=True)
        with nullcontext(tempfile.mkdtemp(dir=parent)) as temporary:
            root = Path(temporary)
            (root / "environment").mkdir()
            shutil.copy2(ROOT / "environment/env.sh", root / "environment/env.sh")
            prefix = root / "_opam-testing-theorems/qc3-switch/_opam"
            if installed:
                (prefix / "lib/ocaml").mkdir(parents=True)
                (prefix / "lib/findlib.conf").touch()
            commands = root / "commands"
            commands.mkdir()
            intercepted = root / "intercepted.json"
            opam = commands / "opam"
            opam.write_text(
                f"#!{sys.executable}\n"
                "import json, os, pathlib, sys\n"
                "pathlib.Path(os.environ['QC_TEST_INTERCEPT']).write_text(json.dumps(\n"
                "    {k: os.environ.get(k) for k in ['OCAMLLIB', 'OCAMLFIND_CONF', 'OPAMROOT']}))\n"
                "sys.exit(97)\n"
            )
            opam.chmod(0o755)
            environment = dict(os.environ, QC_RESOURCE_ACTIVE="1",
                QC_TEST_INTERCEPT=str(intercepted),
                OCAMLLIB="/another/switch/lib/ocaml",
                OCAMLFIND_CONF="/another/switch/lib/findlib.conf",
                PATH=str(commands) + os.pathsep + os.environ["PATH"])
            run = subprocess.run(["bash", str(root / "environment/env.sh"), "setup-qc3"],
                env=environment, text=True, stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT, timeout=10)
            (root / "invocation.log").write_text(run.stdout)
            self.assertEqual(run.returncode, 97, run.stdout)
            observed = json.loads(intercepted.read_text())
            self.assertEqual(observed["OPAMROOT"], str(root / "_opam-testing-theorems/opam-root"))
            self.assertEqual(observed["OCAMLLIB"], str(prefix / "lib/ocaml") if installed else None)
            self.assertEqual(observed["OCAMLFIND_CONF"], str(prefix / "lib/findlib.conf") if installed else None)

    def test_empty_switch_discards_inherited_compiler_paths(self):
        self.bootstrap_environment(False)

    def test_local_switch_overrides_inherited_compiler_paths(self):
        self.bootstrap_environment(True)

    def direct_environment(self):
        parent = ROOT / "_opam-testing-theorems/engine-extension/environment-tests"
        parent.mkdir(parents=True, exist_ok=True)
        root = Path(tempfile.mkdtemp(dir=parent))
        (root / 'environment/quickchick').mkdir(parents=True)
        for source in ['env.sh', 'quickchick/resources.py']:
            shutil.copy2(ROOT / 'environment' / source, root / 'environment' / source)
        compiler = root / '_opam-testing-theorems/coq-switch/_opam/bin/coqc'
        compiler.parent.mkdir(parents=True)
        compiler.write_text('#!/bin/sh\nexit 0\n')
        compiler.chmod(0o755)
        commands = root / 'commands'; commands.mkdir()
        intercepted = root / 'intercepted.json'
        opam = commands / 'opam'
        opam.write_text(f'#!{sys.executable}\n'
            'import json, os, pathlib, resource, sys\n'
            "pathlib.Path(os.environ['QC_TEST_INTERCEPT']).write_text(json.dumps({"
            "'address_space': resource.getrlimit(resource.RLIMIT_AS),"
            "'cpus': sorted(os.sched_getaffinity(0))}))\n"
            'sys.exit(97)\n')
        opam.chmod(0o755)
        environment = dict(os.environ, QC_TEST_INTERCEPT=str(intercepted),
            QC_CPU_LIMIT='2', QC_MEMORY_MIB='128', QC_VIRTUAL_MIB='256', QC_RESOURCE_TIMEOUT='5',
            QC_RESOURCE_REPORT=str(root / 'resources.json'),
            PATH=str(commands) + os.pathsep + os.environ['PATH'])
        environment.pop('QC_RESOURCE_ACTIVE', None)
        return root, intercepted, environment

    def test_default_coqc_inherits_address_space_limit(self):
        root, intercepted, environment = self.direct_environment()
        run = subprocess.run(['bash', str(root / 'environment/env.sh'), 'coqc', '--version'],
            env=environment, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=10)
        (root / 'invocation.log').write_text(run.stdout)
        self.assertEqual(run.returncode, 97, run.stdout)
        observed = json.loads(intercepted.read_text())
        self.assertEqual(observed['address_space'], [256 * 1024 * 1024] * 2)
        self.assertLessEqual(len(observed['cpus']), 2)
        self.assertTrue((root / 'resources.json').exists())

    def test_default_setup_waits_for_shared_lock(self):
        root, intercepted, environment = self.direct_environment()
        lock_path = root / '_opam-testing-theorems/engine-extension/coq.lock'
        lock_path.parent.mkdir(parents=True)
        with lock_path.open('a') as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            process = subprocess.Popen(['bash', str(root / 'environment/env.sh'), 'setup'],
                env=environment, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            try:
                time.sleep(0.3)
                waiting = process.poll() is None and not intercepted.exists()
            finally:
                fcntl.flock(lock, fcntl.LOCK_UN)
                output, _ = process.communicate(timeout=10)
                (root / 'invocation.log').write_text(output)
            self.assertTrue(waiting, output)
            self.assertEqual(process.returncode, 97, output)



if __name__ == "__main__":
    unittest.main()
