"""Regression tests for replay evidence and the program proof workflow."""

from pathlib import Path
import json
import shutil
import tempfile
import unittest

from scripts.property.program_proof import evidence


ROOT = Path(__file__).resolve().parents[2]
STATE = ROOT / "_opam-testing-theorems"
EXISTING = STATE / "checks/program-replay-final.2spi39mx"


class EvidenceTests(unittest.TestCase):
    def test_legacy_root_is_program_ok_0_to_46(self):
        translation = evidence.load_translation(EXISTING)
        run = evidence.create_run(STATE / "checks", "basic_routing")
        case = evidence.import_replay(translation, EXISTING, "basic_routing", run)
        self.assertEqual(case.goal.entry_relation, "g_p4_rel_Program_x5f_ok_execute")
        self.assertEqual((case.goal.initial_fresh, case.goal.final_fresh), (0, 46))
        self.assertEqual(case.goal.input_term, "case_input")
        self.assertEqual(case.goal.expected_term, "case_expected")
        self.assertEqual(case.events[0].parent, 0)
        self.assertEqual(case.events[0].target, "g_p4_rel_Program_x5f_ok")
        self.assertEqual(case.events[0].outcome, "Success (tv_2258)")
        self.assertEqual(case.events[0].after, 46)
        self.assertEqual(case.completeness, "legacy-completeness-unrecorded")
        self.assertEqual((run / "data/CaseData.v").read_bytes(),
                         (EXISTING / "proof/CaseData.v").read_bytes())
        self.assertFalse(any((run / "proof").glob("Proofs_*.v")))

    def test_changed_translation_rejected(self):
        with tempfile.TemporaryDirectory(dir=STATE / "checks") as tmp:
            root = Path(tmp)
            shutil.copy2(EXISTING / "translation.json", root / "translation.json")
            shutil.copy2(EXISTING / "source-provenance.json", root / "source-provenance.json")
            shutil.copy2(EXISTING / "proof-source-manifest.json",
                         root / "proof-source-manifest.json")
            (root / "spec").symlink_to(EXISTING / "spec", target_is_directory=True)
            (root / "support").symlink_to(EXISTING / "support", target_is_directory=True)
            data = json.loads((root / "translation.json").read_text())
            data["output_files"][0]["sha256"] = "0" * 64
            (root / "translation.json").write_text(json.dumps(data))
            with self.assertRaisesRegex(ValueError, "hash"):
                evidence.load_translation(root)

    def test_broken_event_parent_rejected(self):
        rows = [
            {"id": 1, "parent": 0, "kind": "rel", "source": "Program_ok",
             "target": "g_p4_rel_Program_x5f_ok", "location": "", "args": ["tv_1"],
             "outcome": "Success (tv_2)", "before": 0, "after": 0},
            {"id": 2, "parent": 99, "kind": "rule", "source": "Program_ok//",
             "target": "g_p4_rel_Program_x5f_ok", "location": "spec:1", "args": ["tv_1"],
             "outcome": "Success (tv_2)", "before": 0, "after": 0},
        ]
        with self.assertRaisesRegex(ValueError, "parent"):
            evidence.parse_events(rows)

    def test_existing_evidence_never_overwritten(self):
        sentinel = EXISTING / "result.json"
        before = sentinel.read_bytes()
        with self.assertRaises(ValueError):
            evidence.create_run(EXISTING, "basic_routing")
        self.assertEqual(sentinel.read_bytes(), before)


if __name__ == "__main__":
    unittest.main()
