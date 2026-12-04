"""End-to-end checks for direct relation emission from a real AL fixture."""
from pathlib import Path
import json
import os
import importlib.util
import re
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[3]
SOURCE = ROOT / "translator/tests/inductive/simple.watsup"


def direct_source(source):
    return "".join(path.read_text() for path in sorted(
        (source / "Generated").glob("InductiveRelations_*.v")))


def compile_generated(driver, source, profile, run, report):
    """Compile generated code and fixture-local proof automation in ignored state.

    Only constructor names and relation heads are discovered here. Expected
    semantics remain in the hand-written, universally quantified Coq theorems.
    """
    driver.compile_generated(source, profile, run, report)
    namespace = "P4Spec" if profile == "p4" else "FixtureSpec"
    generated = direct_source(source)
    relations = re.findall(r"^(?:(?:Monomorphic )?Inductive|with) (\w+) :", generated, re.M)
    constructors = re.findall(r"^\| ([A-Za-z_][A-Za-z0-9_']*_case_\d+) :", generated, re.M)
    automation = [
        "From Coq Require Import String.",
        "From ALCoq Require Import Execution.",
        f"From {namespace}.Generated Require Export InductiveRelations.",
        "Create HintDb direct.",
        "#[export] Hint Extern 0 (_ = _) => reflexivity : direct.",
        "#[export] Hint Resolve " + " ".join(constructors) + " : direct.",
        "Ltac relation_head T := lazymatch T with | ?F ?X => relation_head F | _ => T end.",
        "Ltac invert_relation R := match goal with H : ?T |- _ => "
        "let head := relation_head T in constr_eq head R; inversion H; clear H; subst end.",
        "Ltac invert_generated := first [" + " | ".join(
            "invert_relation " + name for name in relations) + "].",
        "Ltac direct_construct := solve [eauto 24 with direct nocore].",
    ]
    helper = source / "DirectAutomation.v"
    helper.write_text("\n".join(automation) + "\n")
    command = ["bash", str(ROOT / "environment/env.sh"), "coqc", "-q",
               "-Q", str(run / "support"), "ALCoq", "-Q", str(source), namespace,
               str(helper)]
    result = subprocess.run(command, cwd=run, text=True, capture_output=True)
    (run / "DirectAutomation.log").write_text(result.stdout + result.stderr)
    if result.returncode:
        raise AssertionError(result.stdout + result.stderr)


def copy_proof(original, destination):
    # Fixture paths are absolute in generated source locations. Substitute only
    # the workspace prefix in ignored proof copies, preserving the checked spans.
    destination.write_text(original.read_text().replace("@WORKSPACE@", str(ROOT)))


class DirectRelationTests(unittest.TestCase):
    def test_eval_contains_selection_without_separate_scan(self):
        state = ROOT / "_opam-testing-theorems/checks"
        run = Path(tempfile.mkdtemp(prefix="unified-eval.", dir=state))
        result = subprocess.run(["bash", str(ROOT / "environment/env.sh"), "frontend",
            os.environ["INDUCTIVE_BACKEND"], "--profile", "fixture", "--input", str(SOURCE),
            "--output", str(run / "spec"), "--manifest", str(run / "manifest.json")],
            text=True, capture_output=True)
        (run / "translation.log").write_text(result.stdout + result.stderr)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        generated = direct_source(run / "spec")
        self.assertNotRegex(generated, r"\b\w+_(?:execute|scan|traverse)\b")
        self.assertIn("Identity_eval : N -> list PathId -> option (PathId * (N)) -> FreshState", generated)
        self.assertEqual(len(re.findall(r"Inductive Identity_eval :", generated)), 1)
        self.assertIn("Definition Identity_paths (_ : unit) : list PathId", generated)
        self.assertIn("Definition arbitrary_paths (_ : unit) : list PathId := []", generated)
        self.assertLess(generated.index("Definition arbitrary_paths"), generated.index("Monomorphic Inductive"))
        # Selection cases belong directly to eval, including the saved success base.
        self.assertRegex(generated, r"Identity_eval_case_\d+ :.*Identity_eval .*\(\[\]\) \(Some")
        public = (run / "spec/Generated/Relations_0000.v").read_text()
        self.assertIn("Identity_eval", public)
        self.assertIn("(Identity_paths tt) (None)", public)

    def test_case_names_identify_the_owning_relation(self):
        state = ROOT / "_opam-testing-theorems/checks"
        state.mkdir(parents=True, exist_ok=True)
        run = Path(tempfile.mkdtemp(prefix="inductive-naming.", dir=state))
        command = ["bash", str(ROOT / "environment/env.sh"), "frontend",
                   os.environ["INDUCTIVE_BACKEND"], "--profile", "fixture",
                   "--input", str(SOURCE), "--output", str(run / "spec"),
                   "--manifest", str(run / "manifest.json")]
        result = subprocess.run(command, text=True, capture_output=True)
        (run / "translation.log").write_text(result.stdout + result.stderr)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        generated = direct_source(run / "spec")
        self.assertIn("Identity_eval :", generated)
        owner = None
        count = 0
        for line in generated.splitlines():
            head = re.match(r"^(?:(?:Monomorphic )?Inductive|with) (\w+) :", line)
            if head:
                owner = head[1]
            case = re.match(r"^\| (\w+) :", line)
            if case:
                self.assertRegex(case[1], "^" + re.escape(owner) + r"_case_\d+$")
                count += 1
        self.assertGreater(count, 0)

    def test_local_variables_are_readable(self):
        state = ROOT / "_opam-testing-theorems/checks"
        state.mkdir(parents=True, exist_ok=True)
        run = Path(tempfile.mkdtemp(prefix="local-names.", dir=state))
        result = subprocess.run(["bash", str(ROOT / "environment/env.sh"), "frontend",
            os.environ["INDUCTIVE_BACKEND"], "--profile", "fixture", "--input", str(SOURCE),
            "--output", str(run / "spec"), "--manifest", str(run / "manifest.json")],
            text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        generated = direct_source(run / "spec")
        self.assertNotRegex(generated, r"\bv_[0-9a-f]+\b")
        self.assertIn("input_0", generated)

    def test_traverse_emits_recursive_relation(self):
        state = ROOT / "_opam-testing-theorems/checks"
        state.mkdir(parents=True, exist_ok=True)
        run = Path(tempfile.mkdtemp(prefix="inductive-traverse.", dir=state))
        backend = Path(os.environ["INDUCTIVE_BACKEND"])
        command = ["bash", str(ROOT / "environment/env.sh"), "frontend", str(backend),
                   "--profile", "fixture", "--input", str(SOURCE.parent / "traverse.watsup"),
                   "--output", str(run / "spec"), "--manifest", str(run / "manifest.json")]
        result = subprocess.run(command, cwd=run, text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        generated = direct_source(run / "spec")
        self.assertIn("each_path_1_iteration_1", generated)
        self.assertNotIn("Eval ", generated)
        spec = importlib.util.spec_from_file_location("translate_driver_traverse", ROOT / "scripts/translate.py")
        driver = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(driver)
        compiled = {"commands": []}
        compile_generated(driver, run / "spec", "fixture", run, compiled)
        (run / "compile-report.json").write_text(json.dumps(compiled, indent=2) + "\n")
        for name in ["TraverseChecks"]:
            destination = run / "spec" / f"{name}.v"
            copy_proof(SOURCE.parent / f"{name}.v", destination)
            proof = ["bash", str(ROOT / "environment/env.sh"), "coqc", "-q",
                     "-Q", str(run / "support"), "ALCoq",
                     "-Q", str(run / "spec"), "FixtureSpec", str(destination)]
            checked = subprocess.run(proof, cwd=run, text=True, capture_output=True)
            (run / f"{name}.log").write_text(checked.stdout + checked.stderr)
            self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
        self.assertIn("Closed under the global context", (run / "TraverseChecks.log").read_text())

    def test_emits_distinct_relation_and_call_continuation(self):
        state = ROOT / "_opam-testing-theorems/checks"
        state.mkdir(parents=True, exist_ok=True)
        run = Path(tempfile.mkdtemp(prefix="inductive.", dir=state))
        backend = Path(os.environ["INDUCTIVE_BACKEND"])
        self.assertTrue(backend.is_relative_to(ROOT / "_opam-testing-theorems"))
        source = run / "spec"
        command = ["bash", str(ROOT / "environment/env.sh"), "frontend", str(backend),
                   "--profile", "fixture", "--input", str(SOURCE),
                   "--output", str(source), "--manifest", str(run / "manifest.json")]
        result = subprocess.run(command, cwd=run, text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        generated = direct_source(source)
        self.assertIn("Identity_eval :", generated)
        self.assertIn("Called_eval", generated)
        self.assertIn("Called_path_1_after_call_1", generated)
        self.assertIn("Called_path_1_after_call_1 : N -> EvalResult (N)", generated)
        self.assertNotIn("Called_scan", generated)
        self.assertIn("error_eval", generated)
        self.assertIn("sink_eval", generated)
        self.assertIn("fallback_path_1_after_call_1", generated)
        self.assertIn("wraperror_path_1_after_call_1", generated)
        self.assertIn("Negated_path_1_after_call_1", generated)
        self.assertIn("arbitrary_eval", generated)
        self.assertNotIn("Eval ", generated)
        self.assertIn("InductiveRelations", (source / "Spec.v").read_text())
        self.assertNotIn("Eval ", (source / "Generated/Relations_0000.v").read_text())
        call_rule = next(line for line in generated.splitlines()
                         if "Called_eval_path" in line
                         and "Identity_eval" in line)
        self.assertEqual(call_rule.count("Identity_eval"), 1)
        self.assertEqual(call_rule.count("Called_path_1_after_call_1"), 1)
        manifest = json.loads((run / "manifest.json").read_text())
        self.assertEqual(manifest["status"], "coq-generated")
        spec = importlib.util.spec_from_file_location("translate_driver", ROOT / "scripts/translate.py")
        driver = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(driver)
        compiled = {"commands": []}
        compile_generated(driver, source, "fixture", run, compiled)
        (run / "compile-report.json").write_text(json.dumps(compiled, indent=2) + "\n")
        for name in ["InductiveChecks"]:
            destination = source / f"{name}.v"
            copy_proof(SOURCE.parent / f"{name}.v", destination)
            command = ["bash", str(ROOT / "environment/env.sh"), "coqc", "-q",
                       "-Q", str(run / "support"), "ALCoq",
                       "-Q", str(source), "FixtureSpec", str(destination)]
            result = subprocess.run(command, cwd=run, text=True, capture_output=True)
            (run / f"{name}.log").write_text(result.stdout + result.stderr)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        proof_log = (run / "InductiveChecks.log").read_text()
        self.assertEqual(proof_log.count("Closed under the global context"), 11)
        self.assertNotIn("Axioms:", proof_log)

    def test_negation_and_mutual_calls_propagate_outcomes(self):
        state = ROOT / "_opam-testing-theorems/checks"
        state.mkdir(parents=True, exist_ok=True)
        run = Path(tempfile.mkdtemp(prefix="inductive-control.", dir=state))
        backend = Path(os.environ["INDUCTIVE_BACKEND"])
        source = run / "spec"
        command = ["bash", str(ROOT / "environment/env.sh"), "frontend", str(backend),
                   "--profile", "fixture", "--input", str(SOURCE.parent / "control.watsup"),
                   "--output", str(source), "--manifest", str(run / "manifest.json")]
        result = subprocess.run(command, cwd=run, text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        generated = direct_source(source)
        self.assertIn("with right_eval", generated)
        self.assertIn("Refuted_path_1_after_call_1", generated)
        self.assertIn("Shielded_eval", generated)
        self.assertNotIn("Eval ", generated)
        spec = importlib.util.spec_from_file_location("translate_driver_control", ROOT / "scripts/translate.py")
        driver = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(driver)
        compile_generated(driver, source, "fixture", run, {"commands": []})
        destination = source / "ControlChecks.v"
        copy_proof(SOURCE.parent / destination.name, destination)
        proof = ["bash", str(ROOT / "environment/env.sh"), "coqc", "-q",
                 "-Q", str(run / "support"), "ALCoq",
                 "-Q", str(source), "FixtureSpec", str(destination)]
        checked = subprocess.run(proof, cwd=run, text=True, capture_output=True)
        (run / "ControlChecks.log").write_text(checked.stdout + checked.stderr)
        self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
        self.assertEqual(checked.stdout.count("Closed under the global context"), 6)
        self.assertNotIn("Axioms:", checked.stdout)

    def test_unified_eval_recursive_generation(self):
        run = Path(tempfile.mkdtemp(prefix="recursive-eval-generation.",
                                   dir=ROOT / "_opam-testing-theorems/checks"))
        source = run / "spec"
        result = subprocess.run(["bash", str(ROOT / "environment/env.sh"), "frontend",
            os.environ["INDUCTIVE_BACKEND"], "--profile", "fixture", "--input",
            str(SOURCE.parent / "control.watsup"), "--output", str(source),
            "--manifest", str(run / "manifest.json")], capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        spec = importlib.util.spec_from_file_location("recursive_eval_driver", ROOT / "scripts/translate.py")
        driver = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(driver)
        compile_generated(driver, source, "fixture", run, {"commands": []})
        destination = source / "ControlGeneration.v"
        copy_proof(SOURCE.parent / destination.name, destination)
        result = subprocess.run(["bash", str(ROOT / "environment/env.sh"), "coqc", "-q",
            "-Q", str(run / "support"), "ALCoq", "-Q", str(source), "FixtureSpec",
            str(destination)], capture_output=True, text=True, timeout=120)
        (run / "ControlGeneration.log").write_text(result.stdout + result.stderr)
        self.assertEqual(result.returncode, 0, str(run) + "\n" + result.stdout + result.stderr)
        self.assertIn("Closed under the global context", result.stdout)

    def test_fresh_state_is_carried_into_next_clause(self):
        state = ROOT / "_opam-testing-theorems/checks"
        state.mkdir(parents=True, exist_ok=True)
        run = Path(tempfile.mkdtemp(prefix="inductive-fresh.", dir=state))
        backend = Path(os.environ["INDUCTIVE_BACKEND"])
        source = run / "spec"
        command = ["bash", str(ROOT / "environment/env.sh"), "frontend", str(backend),
                   "--profile", "p4", "--input", str(SOURCE.parent / "fresh.watsup"),
                   "--output", str(source), "--manifest", str(run / "manifest.json")]
        result = subprocess.run(command, cwd=run, text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        generated = direct_source(source)
        self.assertIn("Paths_eval", generated)
        spec = importlib.util.spec_from_file_location("translate_driver_fresh", ROOT / "scripts/translate.py")
        driver = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(driver)
        compiled = {"commands": []}
        compile_generated(driver, source, "p4", run, compiled)
        (run / "compile-report.json").write_text(json.dumps(compiled, indent=2) + "\n")
        destination = source / "FreshChecks.v"
        copy_proof(SOURCE.parent / "FreshChecks.v", destination)
        command = ["bash", str(ROOT / "environment/env.sh"), "coqc", "-q",
                   "-Q", str(run / "support"), "ALCoq",
                   "-Q", str(source), "P4Spec", str(destination)]
        result = subprocess.run(command, cwd=run, text=True, capture_output=True)
        (run / "FreshChecks.log").write_text(result.stdout + result.stderr)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual((run / "FreshChecks.log").read_text().count(
            "Closed under the global context"), 3)
        generation = source / "FreshGeneration.v"
        copy_proof(SOURCE.parent / generation.name, generation)
        proof = command[:-1] + [str(generation)]
        derived = subprocess.run(proof, cwd=run, text=True, capture_output=True, timeout=120)
        (run / "FreshGeneration.log").write_text(derived.stdout + derived.stderr)
        self.assertEqual(derived.returncode, 0, derived.stdout + derived.stderr)
        self.assertIn("Closed under the global context", derived.stdout)
        self.assertNotIn("Axioms:", derived.stdout)
        self.assertTrue((run / "fresh_generator.ml").is_file())

    def test_builtin_unmatch_and_error_are_direct(self):
        state = ROOT / "_opam-testing-theorems/checks"
        state.mkdir(parents=True, exist_ok=True)
        run = Path(tempfile.mkdtemp(prefix="inductive-builtin.", dir=state))
        backend = Path(os.environ["INDUCTIVE_BACKEND"])
        source = run / "spec"
        command = ["bash", str(ROOT / "environment/env.sh"), "frontend", str(backend),
                   "--profile", "p4", "--input", str(SOURCE.parent / "builtin.watsup"),
                   "--output", str(source), "--manifest", str(run / "manifest.json")]
        result = subprocess.run(command, cwd=run, text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        generated = direct_source(source)
        self.assertIn("max_nat_eval", generated)
        self.assertIn("text_to_int_eval", generated)
        self.assertNotIn("Eval ", generated)
        spec = importlib.util.spec_from_file_location("translate_driver_builtin", ROOT / "scripts/translate.py")
        driver = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(driver)
        compile_generated(driver, source, "p4", run, {"commands": []})
        destination = source / "BuiltinChecks.v"
        copy_proof(SOURCE.parent / "BuiltinChecks.v", destination)
        proof = ["bash", str(ROOT / "environment/env.sh"), "coqc", "-q",
                 "-Q", str(run / "support"), "ALCoq",
                 "-Q", str(source), "P4Spec", str(destination)]
        checked = subprocess.run(proof, cwd=run, text=True, capture_output=True)
        (run / "BuiltinChecks.log").write_text(checked.stdout + checked.stderr)
        self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
        self.assertEqual((run / "BuiltinChecks.log").read_text().count(
            "Closed under the global context"), 4)

    def test_polymorphic_and_higher_order_calls_are_direct(self):
        state = ROOT / "_opam-testing-theorems/checks"
        state.mkdir(parents=True, exist_ok=True)
        run = Path(tempfile.mkdtemp(prefix="inductive-higher.", dir=state))
        backend = Path(os.environ["INDUCTIVE_BACKEND"])
        source = run / "spec"
        command = ["bash", str(ROOT / "environment/env.sh"), "frontend", str(backend),
                   "--profile", "fixture", "--input", str(SOURCE.parent / "higher_order.watsup"),
                   "--output", str(source), "--manifest", str(run / "manifest.json")]
        result = subprocess.run(command, cwd=run, text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        generated = direct_source(source)
        self.assertIn("Inductive Apply", generated)
        self.assertIn("poly_identity_eval", generated)
        self.assertNotIn("Eval ", generated)
        spec = importlib.util.spec_from_file_location("translate_driver_higher", ROOT / "scripts/translate.py")
        driver = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(driver)
        compile_generated(driver, source, "fixture", run, {"commands": []})
        for name in ["HigherOrderChecks"]:
            destination = source / f"{name}.v"
            copy_proof(SOURCE.parent / f"{name}.v", destination)
            proof = ["bash", str(ROOT / "environment/env.sh"), "coqc", "-q",
                     "-Q", str(run / "support"), "ALCoq",
                     "-Q", str(source), "FixtureSpec", str(destination)]
            checked = subprocess.run(proof, cwd=run, text=True, capture_output=True)
            (run / f"{name}.log").write_text(checked.stdout + checked.stderr)
            self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
        self.assertEqual((run / "HigherOrderChecks.log").read_text().count(
            "Closed under the global context"), 8)

    def test_computation_closures_preserve_the_direct_relation(self):
        state = ROOT / "_opam-testing-theorems/checks"
        state.mkdir(parents=True, exist_ok=True)
        run = Path(tempfile.mkdtemp(prefix="inductive-computed.", dir=state))
        backend = Path(os.environ["INDUCTIVE_BACKEND"])
        source = run / "spec"
        command = ["bash", str(ROOT / "environment/env.sh"), "frontend", str(backend),
                   "--profile", "fixture", "--property-pre", "Pre", "--input",
                   str(ROOT / "scripts/tests/fixtures/property/rocq/computed.watsup"),
                   "--output", str(source), "--manifest", str(run / "manifest.json")]
        result = subprocess.run(command, cwd=run, text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        spec = importlib.util.spec_from_file_location("translate_driver_computed", ROOT / "scripts/translate.py")
        driver = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(driver)
        compile_generated(driver, source, "fixture", run, {"commands": []})
        destination = source / "ComputedChecks.v"
        copy_proof(SOURCE.parent / destination.name, destination)
        proof = ["bash", str(ROOT / "environment/env.sh"), "coqc", "-q",
                 "-Q", str(run / "support"), "ALCoq",
                 "-Q", str(source), "FixtureSpec", str(destination)]
        checked = subprocess.run(proof, cwd=run, text=True, capture_output=True)
        (run / "ComputedChecks.log").write_text(checked.stdout + checked.stderr)
        self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
        self.assertIn("Closed under the global context", checked.stdout)
        self.assertNotIn("Axioms:", checked.stdout)

    def test_traverse_first_failure_preserves_fresh_state(self):
        state = ROOT / "_opam-testing-theorems/checks"
        state.mkdir(parents=True, exist_ok=True)
        run = Path(tempfile.mkdtemp(prefix="inductive-traverse-failure.", dir=state))
        backend = Path(os.environ["INDUCTIVE_BACKEND"])
        source = run / "spec"
        command = ["bash", str(ROOT / "environment/env.sh"), "frontend", str(backend),
                   "--profile", "p4", "--input", str(SOURCE.parent / "traverse_failure.watsup"),
                   "--output", str(source), "--manifest", str(run / "manifest.json")]
        result = subprocess.run(command, cwd=run, text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        spec = importlib.util.spec_from_file_location("translate_driver_failure", ROOT / "scripts/translate.py")
        driver = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(driver)
        compile_generated(driver, source, "p4", run, {"commands": []})
        destination = source / "TraverseFailureChecks.v"
        copy_proof(SOURCE.parent / "TraverseFailureChecks.v", destination)
        proof = ["bash", str(ROOT / "environment/env.sh"), "coqc", "-q",
                 "-Q", str(run / "support"), "ALCoq",
                 "-Q", str(source), "P4Spec", str(destination)]
        checked = subprocess.run(proof, cwd=run, text=True, capture_output=True)
        (run / "TraverseFailureChecks.log").write_text(checked.stdout + checked.stderr)
        self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
        self.assertEqual((run / "TraverseFailureChecks.log").read_text().count(
            "Closed under the global context"), 6)


if __name__ == "__main__":
    unittest.main()
