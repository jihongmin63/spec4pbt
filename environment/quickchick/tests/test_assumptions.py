"""Generated certificates cannot inherit the legacy fixture's admissions."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
STATE = HERE.parents[2] / "_opam-testing-theorems/engine-extension/assumption-tests"


class AssumptionAudit(unittest.TestCase):
    def run_audit(self, logs, *arguments):
        STATE.mkdir(parents=True, exist_ok=True)
        directory = Path(tempfile.mkdtemp(dir=STATE))
        for name, contents in logs.items():
            (directory / (name + ".log")).write_text(contents)
        result = subprocess.run([sys.executable, str(HERE / "check_assumptions.py"),
                                 str(directory), *arguments], capture_output=True,
                                text=True, timeout=10)
        (directory / "invocation.txt").write_text(result.stdout + result.stderr)
        report = directory / "assumptions.json"
        return result.returncode, json.loads(report.read_text()) if report.exists() else None

    def test_primitive_rng_is_explicit_and_module_local(self):
        logs = {"Proof": "Axioms:\nRandomQC.randomRN : Type\nrandomRIntCorrect : True\n"}
        self.assertNotEqual(self.run_audit(logs)[0], 0)
        self.assertEqual(self.run_audit(logs, "--allow-primitive-rng", "Proof:N,Z")[0], 0)
        self.assertNotEqual(self.run_audit(logs, "--allow-primitive-rng", "Other:N,Z")[0], 0)
        logs["Other"] = logs["Proof"]
        self.assertNotEqual(self.run_audit(logs, "--allow-primitive-rng", "Proof:N,Z")[0], 0)

    def test_bool_rng_and_non_smoke_baselines_are_rejected(self):
        for name in ("randomRBool", "RandomQC.randomRBoolCorrect"):
            self.assertNotEqual(self.run_audit({"Proof": "Axioms:\n" + name + " : True\n"},
                "--allow-primitive-rng", "Proof:N,Z")[0], 0)
        self.assertNotEqual(self.run_audit({"Proof": "Closed under the global context\n"},
            "--baseline-module", "Proof")[0], 0)
        self.assertNotEqual(self.run_audit({}, "--allow-primitive-rng", "Proof:bool")[0], 0)

    def test_closed_certificate_is_recorded(self):
        code, report = self.run_audit({"Proof": "Closed under the global context\n"},
                                     "--require-module", "Proof")
        self.assertEqual(code, 0)
        self.assertEqual(report["records"][0]["assumptions"], [])

    def test_rng_name_in_another_module_is_not_allowed(self):
        code, _ = self.run_audit({"Proof": "Axioms:\nForeign.randomSplit : False\n"})
        self.assertNotEqual(code, 0)

    def test_baseline_does_not_exempt_generated_certificate(self):
        axiom = "Axioms:\nbacktrack_correct_size_opt : True\n"
        code, _ = self.run_audit({"Smoke": axiom, "Proof": axiom},
                                "--baseline-module", "Smoke")
        self.assertNotEqual(code, 0)

    def test_required_module_must_print_its_assumptions(self):
        code, _ = self.run_audit({"Other": "Axioms:\nRandomSeed : Set\n",
                                 "Proof": "TypedFamily : Prop\n"},
                                "--require-module", "Proof")
        self.assertNotEqual(code, 0)

    def test_unknown_unicode_and_primed_names_are_rejected(self):
        for name in ("숨은가정", "Foreign.claim'", "αξίωμα"):
            with self.subTest(name=name):
                code, report = self.run_audit({"Proof": f"Axioms:\n{name} : False\n"})
                self.assertNotEqual(code, 0)
                self.assertIn(name, report["records"][0]["unexpected"])

    def test_definition_print_after_axioms_is_not_an_axiom(self):
        code, report = self.run_audit({"Proof": "Axioms:\nRandomSeed : Type\n"
            "Alias@{} =\nGenerated.actual\n     : Type\n"})
        self.assertEqual(code, 0)
        self.assertEqual(report["records"][0]["assumptions"], ["RandomSeed"])

    def test_unsafe_kernel_features_are_rejected(self):
        for feature in ("is assumed to be guarded.", "is assumed to be positive.",
                        "relies on an unsafe hierarchy.", "relies on definitional UIP."):
            with self.subTest(feature=feature):
                code, _ = self.run_audit({"Proof": f"Axioms:\nUnsafe.claim {feature}\n"})
                self.assertNotEqual(code, 0)
        code, _ = self.run_audit({"Proof": "Axioms:\nRandomSeed : Set\nUnsafe.claim\n"
                                "  relies on an unsafe hierarchy.\n"})
        self.assertNotEqual(code, 0)
        code, _ = self.run_audit({"Proof": "Axioms:\nRandomSeed : Set\nTheory:\n"
                                "Type hierarchy is collapsed (logic is inconsistent)\n"})
        self.assertNotEqual(code, 0)

    def test_explicit_rng_contract(self):
        code, _ = self.run_audit({"Proof": "Axioms:\nRandomQC.RandomSeed : Set\n"
                                              "randomRNatCorrect : True\n"})
        self.assertEqual(code, 0)


if __name__ == "__main__":
    unittest.main()
