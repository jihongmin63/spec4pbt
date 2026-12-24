"""Preparation must preserve evidence and reject unverified source archives."""
import hashlib
import io
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile
import unittest


class Preparation(unittest.TestCase):
    def setUp(self):
        state = Path(__file__).resolve().parents[3] / "_opam-testing-theorems/engine-extension"
        state.mkdir(parents=True, exist_ok=True)
        self.work = Path(tempfile.mkdtemp(prefix="prepare-test-", dir=state))
        self.script = self.work / "prepare.py"
        shutil.copy2(Path(__file__).resolve().parents[1] / "prepare.py", self.script)
        (self.work / "patches").mkdir()
        (self.work / "theories").mkdir()
        (self.work / "patches/001.patch").write_text(
            "--- a/source.txt\n+++ b/source.txt\n@@ -1 +1 @@\n-original\n+patched\n")
        self.archive = self.work / "source.tar.gz"
        with tarfile.open(self.archive, "w:gz") as tar:
            data = b"original\n"
            item = tarfile.TarInfo("upstream/source.txt")
            item.size = len(data)
            tar.addfile(item, io.BytesIO(data))
        self.digest = hashlib.sha256(self.archive.read_bytes()).hexdigest()
        self.destination = self.work / "engine"

    def invoke(self, digest=None, *options):
        result = subprocess.run(
            [sys.executable, str(self.script), str(self.archive), digest or self.digest,
             str(self.destination), *options], capture_output=True, text=True, timeout=10)
        with (self.work / "invocations.log").open("a") as log:
            log.write(json.dumps({"returncode": result.returncode,
                                  "stdout": result.stdout, "stderr": result.stderr}) + "\n")
        return result

    def test_preserve_and_reconstruct_drift(self):
        self.assertEqual(self.invoke().returncode, 0)
        self.assertEqual((self.destination / "source.txt").read_text(), "patched\n")
        stamp = (self.destination / ".engine-source.json").stat().st_mtime_ns
        self.assertEqual(self.invoke().returncode, 0)
        self.assertEqual((self.destination / ".engine-source.json").stat().st_mtime_ns, stamp)
        (self.destination / "_build").mkdir()
        (self.destination / "_build/evidence.bin").write_bytes(b"old build")
        (self.destination / "source.txt").write_text("local diagnostic evidence\n")
        self.assertEqual(self.invoke().returncode, 0)
        preserved = list(self.work.glob("engine.preserved-*"))
        self.assertEqual(len(preserved), 1)
        self.assertEqual((preserved[0] / "source.txt").read_text(), "local diagnostic evidence\n")
        self.assertEqual((self.destination / "source.txt").read_text(), "patched\n")
        current = self.destination / "_build/evidence.bin"
        saved = preserved[0] / "_build/evidence.bin"
        self.assertNotEqual(current.stat().st_ino, saved.stat().st_ino)
        current.write_bytes(b"rebuilt")
        self.assertEqual(saved.read_bytes(), b"old build")

    def test_wrong_digest_never_mutates_destination(self):
        self.assertEqual(self.invoke().returncode, 0)
        (self.destination / "evidence.log").write_text("preserve me\n")
        result = self.invoke("0" * 64)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("archive digest mismatch", result.stderr)
        self.assertEqual((self.destination / "evidence.log").read_text(), "preserve me\n")
        self.assertEqual(list(self.work.glob("engine.preserved-*")), [])

    def test_plain_plugin_overlay_and_baseline(self):
        (self.work / "plugin").mkdir()
        for name in ("derivedSoundness.ml", "derivedSoundness.mli"):
            (self.work / "plugin" / name).write_text("(* plain overlay *)\n")
        with tarfile.open(self.archive, "r:gz") as tar:
            members = [(m, tar.extractfile(m).read()) for m in tar if m.isfile()]
        with tarfile.open(self.archive, "w:gz") as tar:
            for m, data in members:
                tar.addfile(m, io.BytesIO(data))
            m = tarfile.TarInfo("upstream/plugin")
            m.type = tarfile.DIRTYPE
            tar.addfile(m)
        self.digest = hashlib.sha256(self.archive.read_bytes()).hexdigest()
        self.assertEqual(self.invoke().returncode, 0)
        for name in ("derivedSoundness.ml", "derivedSoundness.mli"):
            self.assertEqual((self.destination / "plugin" / name).read_text(), "(* plain overlay *)\n")
        manifest = json.loads((self.destination / ".engine-patches.json").read_text())
        self.assertEqual(set(manifest["overlays"]), {"plugin/derivedSoundness.ml", "plugin/derivedSoundness.mli"})

    def test_baseline_skips_existing_plugin_overlays(self):
        (self.work / "plugin").mkdir()
        (self.work / "plugin/example.ml").write_text("(* must not reach baseline *)")
        result = self.invoke(None, "--baseline")
        self.assertEqual(result.returncode, 0, result.stderr)
        manifest = json.loads((self.destination / ".engine-patches.json").read_text())
        self.assertEqual(manifest["overlays"], {})

    def test_baseline_is_unpatched(self):
        result = subprocess.run(
            [sys.executable, str(self.script), str(self.archive), self.digest,
             str(self.destination), "--baseline"], capture_output=True, text=True, timeout=10)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual((self.destination / "source.txt").read_text(), "original\n")
        manifest = json.loads((self.destination / ".engine-patches.json").read_text())
        self.assertEqual(manifest["patches"], {})
        self.assertEqual(manifest["overlays"], {})


if __name__ == "__main__":
    unittest.main()
