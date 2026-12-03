"""Regression tests for replay evidence and the program proof workflow."""

from pathlib import Path
from dataclasses import replace
import json
import os
import shutil
import subprocess
import tempfile
import unittest

from scripts.property.program_proof import evidence


ROOT = Path(__file__).resolve().parents[2]
STATE = ROOT / "_opam-testing-theorems"
LEGACY = STATE / "checks/program-replay-final.2spi39mx"
EXISTING = CONSTANT = DETERMINISM = None


def setUpModule():
    global EXISTING, CONSTANT, DETERMINISM
    from scripts.tests.program_proof_fixtures import prepare
    index_path = os.environ.get('PROGRAM_PROOF_FIXTURES')
    if index_path is None:
        selected = os.environ.get('PROGRAM_PROOF_TRANSLATION')
        index_path = prepare(Path(selected) if selected else None)
    index = json.loads(Path(index_path).read_text())
    EXISTING, CONSTANT, DETERMINISM = (Path(index[key]) for key in
                                     ('translation', 'constant', 'determinism'))
    evidence.load_translation(EXISTING)

COQ_ENV = Path(os.environ.get("PROGRAM_PROOF_COQ_ENV", ROOT / "environment/env.sh"))


def coq_command(action, source, proof=None):
    flags = ["-Q", str(EXISTING / "support"), "ALCoq",
             "-Q", str(EXISTING / "spec"), "P4Spec"]
    if proof is not None:
        flags += ["-Q", str(proof), "Replay"]
    return ["bash", str(COQ_ENV), action, "-q", *flags, str(source)]


class EvidenceTests(unittest.TestCase):
    def test_separate_matching_current_bundle_is_imported(self):
        translation = evidence.load_translation(EXISTING)
        run = evidence.create_run(STATE / 'checks', 'separate_replay')
        case = evidence.import_case(translation, CONSTANT, 'separate_replay', run)
        self.assertEqual(case.translation.root, EXISTING)
        self.assertEqual((case.goal.initial_fresh, case.goal.final_fresh), (0, 0))
        self.assertEqual(case.goal.entry_relation, 'g_p4_rel_Program_x5f_ok_execute')
        self.assertEqual(case.goal.input_term, 'case_input')
        self.assertEqual(case.goal.expected_term, 'case_expected')
        self.assertTrue(all(event.complete for event in case.events))
        self.assertEqual(case.case_data.read_bytes(), (CONSTANT / 'data/CaseData.v').read_bytes())
        self.assertFalse((run / 'proof').exists())

    def test_old_translation_cannot_be_relabelled_current(self):
        # The archived bundle remains intact and incompatible with this translator.
        with self.assertRaisesRegex(ValueError, 'source hash mismatch'):
            evidence.load_translation(LEGACY)
        translation = evidence.load_translation(EXISTING)
        run = evidence.create_run(STATE / 'checks', 'reject_legacy')
        with self.assertRaisesRegex(ValueError, 'source hash mismatch'):
            evidence.import_replay(translation, LEGACY, 'reject_legacy', run)

    def test_changed_replay_data_is_rejected(self):
        with tempfile.TemporaryDirectory(dir=STATE / 'checks') as tmp:
            previous = Path(tmp) / 'previous'
            previous.mkdir()
            for name in ('case-bundle.json', 'provenance.json'):
                shutil.copy2(CONSTANT / name, previous / name)
            for name in ('data', 'inputs'):
                shutil.copytree(CONSTANT / name, previous / name)
            with (previous / 'data/CaseData.v').open('a') as stream:
                stream.write('\n')
            run = evidence.create_run(STATE / 'checks', 'reject_changed_replay')
            with self.assertRaisesRegex(ValueError, 'source hash mismatch'):
                evidence.import_case(evidence.load_translation(EXISTING), previous,
                                     'reject_changed_replay', run)

    def test_current_replay_rejects_invalid_case_id_before_copying(self):
        run = evidence.create_run(STATE / 'checks', 'reject_case_id')
        with self.assertRaisesRegex(ValueError, 'invalid case id'):
            evidence.import_case(evidence.load_translation(EXISTING), CONSTANT,
                                 'invalid/name', run)
        self.assertFalse((run / 'data').exists())

    def test_current_replay_manifest_cannot_omit_or_relabel_evidence(self):
        translation = evidence.load_translation(EXISTING)
        with tempfile.TemporaryDirectory(dir=STATE / 'checks') as tmp:
            previous = Path(tmp) / 'previous'
            previous.mkdir()
            for name in ('provenance.json',):
                shutil.copy2(CONSTANT / name, previous / name)
            for name in ('data', 'inputs'):
                shutil.copytree(CONSTANT / name, previous / name)
            original = json.loads((CONSTANT / 'case-bundle.json').read_text())
            for mutation in ('translation', 'missing-data', 'incomplete'):
                with self.subTest(mutation=mutation):
                    manifest = json.loads(json.dumps(original))
                    if mutation == 'translation':
                        manifest['translation_sha256'] = '0' * 64
                    elif mutation == 'missing-data':
                        del manifest['files']['data/CaseData.v']
                    else:
                        manifest['completeness'] = 'incomplete'
                    (previous / 'case-bundle.json').write_text(json.dumps(manifest))
                    run = evidence.create_run(STATE / 'checks', 'reject_manifest')
                    with self.assertRaises(ValueError):
                        evidence.import_case(translation, previous, 'reject_manifest', run)
                    self.assertFalse((run / 'proof').exists())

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

    def test_changed_translator_or_backend_provenance_rejected(self):
        with tempfile.TemporaryDirectory(dir=STATE / "checks") as tmp:
            root = Path(tmp)
            for name in ("translation.json", "source-provenance.json",
                         "proof-source-manifest.json"):
                shutil.copy2(EXISTING / name, root / name)
            for name in ("spec", "support"):
                (root / name).symlink_to(EXISTING / name, target_is_directory=True)
            provenance = root / "source-provenance.json"
            original = json.loads(provenance.read_text())
            changed = json.loads(provenance.read_text())
            first = next(iter(changed["translator_sha256"]))
            changed["translator_sha256"][first] = "0" * 64
            provenance.write_text(json.dumps(changed))
            with self.assertRaisesRegex(ValueError, "source hash mismatch"):
                evidence.load_translation(root)
            changed = json.loads(json.dumps(original))
            changed["backend"]["sha256"] = "0" * 64
            provenance.write_text(json.dumps(changed))
            with self.assertRaisesRegex(ValueError, "source hash mismatch"):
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

    def test_non_boolean_completeness_is_rejected(self):
        rows = [{"id": 1, "parent": 0, "kind": "rel", "source": "Program_ok",
                 "target": "g_p4_rel_Program_x5f_ok", "location": "", "args": ["tv_1"],
                 "outcome": "Success (tv_2)", "before": 0, "after": 0,
                 "complete": "false"}]
        with self.assertRaisesRegex(ValueError, "incomplete replay event"):
            evidence.parse_events(rows)

    def test_existing_evidence_never_overwritten(self):
        sentinel = LEGACY / "result.json"
        before = sentinel.read_bytes()
        with self.assertRaises(ValueError):
            evidence.create_run(LEGACY, "basic_routing")
        self.assertEqual(sentinel.read_bytes(), before)


class ReconstructionTests(unittest.TestCase):
    def test_fixture_execute_goal_reconstructs_from_subtrace(self):
        from scripts.property.program_proof import reconstruct
        fixture = CONSTANT / "data"
        rows = json.loads((fixture / "events.json").read_text())
        root_event = next(row for row in rows if row['target'] ==
                          'g_p4_dec_empty_x5f_typingContext' and row['kind'] == 'func')
        selected = {root_event['id']}
        for row in rows:
            if row["parent"] in selected:
                selected.add(row["id"])
        subtree = [{**row, "parent": 0 if row["id"] == root_event["id"] else row["parent"]}
                   for row in rows if row["id"] in selected]
        run = evidence.create_run(STATE / "checks", "fixture_execute")
        data = run / "data"
        data.mkdir()
        for name in ("TraceData.v", "CaseData.v"):
            shutil.copy2(fixture / name, data / name)
        case = evidence.CaseBundle(
            "fixture_execute", evidence.Goal("g_p4_dec_empty_x5f_typingContext_execute",
                "", root_event["outcome"].removeprefix("Success "), 0, 0, "empty_context_execute"),
            evidence.load_translation(EXISTING), evidence.parse_events(subtree),
            data / "TraceData.v", data / "CaseData.v", run, "complete",
            run / "provenance.json")
        with self.assertRaisesRegex(ValueError, "public proof goal"):
            reconstruct.emit_case(case, run)
        sources = reconstruct.emit_case(case, run, fixture_goal=True)
        flags = ["-Q", str(EXISTING / "support"), "ALCoq",
                 "-Q", str(EXISTING / "spec"), "P4Spec",
                 "-Q", str(run / "proof"), "Replay"]
        for path in sources.sources:
            result = subprocess.run(["bash", str(COQ_ENV), "coqc", "-q", *flags,
                                     str(path)], capture_output=True, text=True)
            self.assertEqual(result.returncode, 0, f"{path}: {result.stderr}")
        self.assertIn("Closed under the global context", result.stdout)

    def test_collected_data_change_is_rejected_before_proof(self):
        from scripts.property.program_proof import reconstruct
        translation = evidence.load_translation(EXISTING)
        fixture = CONSTANT / "data"
        run = evidence.create_run(STATE / "checks", "mutated_data")
        data = run / "data"
        data.mkdir()
        for name in ("TraceData.v", "CaseData.v"):
            shutil.copy2(fixture / name, data / name)
        case = evidence.CaseBundle(
            "mutated_data", evidence.Goal("g_p4_rel_Program_x5f_ok_execute",
                "case_input", "case_expected", 0, 0, "mutated_data_Program_ok"),
            translation, evidence.parse_events(json.loads((fixture / "events.json").read_text())),
            data / "TraceData.v", data / "CaseData.v", run, "complete",
            run / "provenance.json")
        (data / "CaseData.v").write_text((data / "CaseData.v").read_text() + "\n")
        with self.assertRaisesRegex(ValueError, "collected data hash changed"):
            reconstruct.emit_case(case, run)

    def _compile_existing_fixture(self, fixture_name, proof_name):
        fixture = DETERMINISM / fixture_name
        source = fixture / "spec" / (proof_name + ".v")
        command = ["bash", str(COQ_ENV), "coqc", "-q",
                   "-Q", str(fixture / "support"), "ALCoq",
                   "-Q", str(fixture / "spec"), "P4Spec", str(source)]
        result = subprocess.run(command, capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        count = source.read_text().count("Print Assumptions ")
        self.assertEqual(result.stdout.count("Closed under the global context"), count)
        return fixture, command

    def test_later_unmatch_preserves_fresh(self):
        fixture, command = self._compile_existing_fixture("fresh_det", "FreshDet")
        wrong = (fixture / "spec/FreshDet.v").read_text().replace(
            "next_fresh := 2", "next_fresh := 1")
        with tempfile.TemporaryDirectory(dir=STATE / "checks") as tmp:
            path = Path(tmp) / "WrongFresh.v"
            path.write_text(wrong)
            command[-1] = str(path)
            result = subprocess.run(command, capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("Error:", result.stderr)

    def test_same_value_second_success_is_error(self):
        self._compile_existing_fixture("policies", "Policies")

    def test_table_stops_at_first_success(self):
        self._compile_existing_fixture("table", "Policies")

    def test_program_ok_compose_closes_with_kernel(self):
        source = ROOT / "translator/proofs/p4/ProgramComposition.v"
        with tempfile.TemporaryDirectory(dir=STATE / "checks") as tmp:
            path = Path(tmp) / "ProgramComposition.v"
            shutil.copy2(source, path)
            command = coq_command("coqc", path)
            command[command.index("P4Spec") + 1:command.index(str(path))] = [
                "-Q", str(path.parent), "ProgramProofSupport"]
            compiled = subprocess.run(command, capture_output=True, text=True)
            self.assertEqual(compiled.returncode, 0, compiled.stderr)
            self.assertIn("Closed under the global context", compiled.stdout)
            kernel = subprocess.run([
                "bash", str(COQ_ENV), "coqchk",
                "-Q", str(EXISTING / "support"), "ALCoq",
                "-Q", str(EXISTING / "spec"), "P4Spec",
                "-Q", str(path.parent), "ProgramProofSupport",
                "ProgramProofSupport.ProgramComposition"], capture_output=True, text=True)
            self.assertEqual(kernel.returncode, 0, kernel.stderr)
            self.assertIn("Modules were successfully checked", kernel.stdout + kernel.stderr)

    def test_constant_case_reconstructs_from_events(self):
        from scripts.property.program_proof import reconstruct
        translation = evidence.load_translation(EXISTING)
        fixture = CONSTANT / "data"
        run = evidence.create_run(STATE / "checks", "constant")
        data = run / "data"
        data.mkdir()
        for name in ["TraceData.v", "CaseData.v", "events.json"]:
            shutil.copy2(fixture / name, data / name)
        goal = evidence.Goal("g_p4_rel_Program_x5f_ok_execute", "case_input",
                             "case_expected", 0, 0, "constant_Program_ok")
        case = evidence.CaseBundle("constant", goal, translation,
                                   evidence.parse_events(json.loads((data / "events.json").read_text())),
                                   data / "TraceData.v", data / "CaseData.v", run,
                                   "complete", run / "provenance.json")
        sources = reconstruct.emit_case(case, run)
        self.assertEqual(sources.theorem_name, "Replay.ProgramProof.constant_Program_ok")
        self.assertGreater(len(sources.proof_modules), 0)
        proof = run / "proof"
        support = run / "proof-support"
        support.mkdir()
        shutil.copy2(ROOT / "translator/proofs/p4/ProgramComposition.v",
                     support / "ProgramComposition.v")
        flags = ["-Q", str(EXISTING / "support"), "ALCoq",
                 "-Q", str(EXISTING / "spec"), "P4Spec",
                 "-Q", str(support), "ProgramProofSupport",
                 "-Q", str(proof), "Replay"]
        for path in [support / "ProgramComposition.v", *sources.sources]:
            result = subprocess.run(["bash", str(COQ_ENV), "coqc", "-q", *flags, str(path)],
                                    capture_output=True, text=True)
            self.assertEqual(result.returncode, 0, f"{path}: {result.stderr}")
        self.assertIn("Closed under the global context", result.stdout)

    def test_concrete_retry_sources_compile(self):
        from scripts.property.program_proof import reconstruct
        translation = evidence.load_translation(EXISTING)
        fixture = CONSTANT / "data"
        run = evidence.create_run(STATE / "checks", "concrete_retry")
        data = run / "data"
        data.mkdir()
        for name in ("TraceData.v", "CaseData.v"):
            shutil.copy2(fixture / name, data / name)
        case = evidence.CaseBundle(
            "concrete_retry", evidence.Goal("g_p4_rel_Program_x5f_ok_execute",
                "case_input", "case_expected", 0, 0, "concrete_retry_Program_ok"),
            translation, evidence.parse_events(json.loads((fixture / "events.json").read_text())),
            data / "TraceData.v", data / "CaseData.v", run, "complete",
            run / "provenance.json")
        initial = reconstruct.emit_case(case, run)
        self.assertIn("forall st", initial.proof_modules[0].read_text())
        sources = reconstruct.emit_case(case, run, concrete_stable=True,
                                        replace_existing=True)
        self.assertNotIn("forall st", sources.proof_modules[0].read_text())
        flags = ["-Q", str(EXISTING / "support"), "ALCoq",
                 "-Q", str(EXISTING / "spec"), "P4Spec",
                 "-Q", str(run / "proof"), "Replay"]
        for path in sources.sources[:-1]:
            result = subprocess.run(["bash", str(COQ_ENV), "coqc", "-q", *flags,
                                     str(path)], capture_output=True, text=True)
            self.assertEqual(result.returncode, 0, f"{path}: {result.stderr}")

    def test_missing_later_branch_does_not_prove(self):
        from scripts.property.program_proof import reconstruct
        translation = evidence.load_translation(EXISTING)
        fixture = CONSTANT / "data"
        rows = json.loads((fixture / "events.json").read_text())
        removed = {32}
        for row in rows:
            if row["parent"] in removed:
                removed.add(row["id"])
        rows = [row for row in rows if row["id"] not in removed]
        run = evidence.create_run(STATE / "checks", "missing_later_branch")
        data = run / "data"
        data.mkdir()
        for name in ("TraceData.v", "CaseData.v"):
            shutil.copy2(fixture / name, data / name)
        goal = evidence.Goal("g_p4_rel_Program_x5f_ok_execute", "case_input",
                             "case_expected", 0, 0, "missing_later_branch_Program_ok")
        case = evidence.CaseBundle("missing_later_branch", goal, translation,
                                   evidence.parse_events(rows), data / "TraceData.v",
                                   data / "CaseData.v", run, "complete",
                                   run / "provenance.json")
        sources = reconstruct.emit_case(case, run)
        flags = ["-Q", str(EXISTING / "support"), "ALCoq",
                 "-Q", str(EXISTING / "spec"), "P4Spec",
                 "-Q", str(run / "proof"), "Replay"]
        for path in sources.sources[:4]:
            result = subprocess.run(["bash", str(COQ_ENV), "coqc", "-q", *flags,
                                     str(path)], capture_output=True, text=True)
            if path == sources.proof_modules[0]:
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("Error:", result.stderr)
            else:
                self.assertEqual(result.returncode, 0, result.stderr)


class VerificationTests(unittest.TestCase):
    def test_unbound_external_not_proven(self):
        fixture = DETERMINISM / "boundaries"
        with tempfile.TemporaryDirectory(dir=STATE / "checks") as tmp:
            source = Path(tmp) / "UnboundExternal.v"
            source.write_text(
                "From Coq Require Import NArith.\n"
                "From ALCoq Require Import Execution Values.\n"
                "From P4Spec.Generated Require Import References InductiveRelations_0000.\n"
                "Lemma unbound_external_cannot_succeed "
                "(r : FunctionRef N N) (s t : State) : "
                "~ R_apply N N r 0%N s (Success 7%N) t.\n"
                "Proof. intro H; inversion H. Qed.\n"
                "Print Assumptions unbound_external_cannot_succeed.\n")
            command = ["bash", str(COQ_ENV), "coqc", "-q",
                       "-Q", str(fixture / "support"), "ALCoq",
                       "-Q", str(fixture / "spec"), "P4Spec", str(source)]
            result = subprocess.run(command, capture_output=True, text=True)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("Closed under the global context", result.stdout)

    def test_changed_generated_source_identity_rejected(self):
        from scripts.property.program_proof import verify
        case, sources = self._case(0)
        altered = replace(case.translation,
                          output_sha256={**case.translation.output_sha256,
                                         "Generated/Types_0000.v": "0" * 64})
        case = replace(case, translation=altered)
        result = verify.verify_case(case, sources, case.run, timeout=600)
        self.assertEqual(result.status, "rejected")
        self.assertIn("fixed translation changed", result.reason)

    def _case(self, final_fresh):
        from scripts.property.program_proof import reconstruct
        translation = evidence.load_translation(EXISTING)
        fixture = CONSTANT / "data"
        run = evidence.create_run(STATE / "checks", "constant_verify")
        data = run / "data"
        data.mkdir()
        for name in ["TraceData.v", "CaseData.v", "events.json"]:
            shutil.copy2(fixture / name, data / name)
        goal = evidence.Goal("g_p4_rel_Program_x5f_ok_execute", "case_input",
                             "case_expected", 0, final_fresh, "constant_Program_ok")
        case = evidence.CaseBundle("constant_verify", goal, translation,
                evidence.parse_events(json.loads((data / "events.json").read_text())),
                data / "TraceData.v", data / "CaseData.v", run, "complete",
                run / "provenance.json")
        return case, reconstruct.emit_case(case, run)

    def test_constant_full_verification(self):
        from scripts.property.program_proof import verify
        case, sources = self._case(0)
        result = verify.verify_case(case, sources, case.run, timeout=600)
        self.assertEqual(result.status, "proven", result.reason)
        self.assertTrue(result.assumptions_closed)
        self.assertTrue(result.coqchk_passed)
        self.assertIn("Modules were successfully checked",
                      (case.run / "logs/coqchk.log").read_text())

    def test_wrong_expected_state_not_proven(self):
        from scripts.property.program_proof import verify
        case, sources = self._case(1)
        result = verify.verify_case(case, sources, case.run, timeout=600)
        self.assertEqual(result.status, "incomplete")
        self.assertFalse(result.coqchk_passed)
        self.assertNotEqual(result.phase, "complete")

    def test_timeout_stays_incomplete(self):
        from scripts.property.program_proof import verify
        with tempfile.TemporaryDirectory(dir=STATE / "checks") as tmp:
            directory = Path(tmp)
            pid_file = directory / "child.pid"
            code = ("import subprocess,pathlib; "
                    "p=subprocess.Popen(['sleep','60']); "
                    f"pathlib.Path({str(pid_file)!r}).write_text(str(p.pid)); p.wait()")
            result = verify.run_command(["python3", "-c", code], directory,
                                        directory / "timeout.log", timeout=1)
            self.assertTrue(result.timed_out)
            if pid_file.exists():
                child = Path("/proc") / pid_file.read_text() / "stat"
                if child.exists():
                    self.assertEqual(child.read_text().split()[2], "Z")


class SharedSpecificationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        from scripts.property.program_proof import shared_spec
        cls.parent = evidence.create_run(STATE / 'checks', 'shared_regressions')
        cls.cache = cls.parent / 'cache'
        cls.bundle = evidence.load_translation(EXISTING)
        # Independent interpreters compete for the first publication. Both use real Coq.
        code = ("import json,sys; from pathlib import Path; from dataclasses import asdict; "
                "from scripts.property.program_proof import evidence,shared_spec; "
                "r=shared_spec.ensure(evidence.load_translation(Path(sys.argv[1])),600,"
                "cache_root=Path(sys.argv[2])); "
                "print(json.dumps(asdict(r),default=str))")
        children = [subprocess.Popen(['python3', '-B', '-c', code, str(EXISTING),
                    str(cls.cache)], cwd=ROOT, stdout=subprocess.PIPE,
                    stderr=subprocess.PIPE, text=True) for _ in range(2)]
        cls.first_results = []
        for child in children:
            stdout, stderr = child.communicate(timeout=1800)
            if child.returncode:
                raise AssertionError(stderr)
            cls.first_results.append(json.loads(stdout))
        cls.shared = Path(cls.first_results[0]['path'])

    def test_concurrent_first_use_compiles_once(self):
        self.assertEqual(sum(r['created'] for r in self.first_results), 1)
        self.assertEqual(len({r['path'] for r in self.first_results}), 1)
        self.assertEqual(len({r['manifest_sha256'] for r in self.first_results}), 1)
        manifest = json.loads((self.shared / 'manifest.json').read_text())
        self.assertTrue(manifest['composition_assumptions_closed'])
        self.assertIn('Closed under the global context',
                      (self.shared / 'logs/composition.log').read_text())
        # Each source is compiled exactly once; no second published build exists.
        compiled = [c['argv'][-1] for c in manifest['commands']]
        self.assertEqual(len(compiled), len(set(compiled)))
        self.assertEqual(len(compiled), len(manifest['vo_sha256']))
        self.assertEqual([p for p in self.cache.iterdir() if p.is_dir()], [self.shared])

    def test_reuse_preserves_objects_and_readonly_manifest(self):
        from scripts.property.program_proof import shared_spec
        paths = [self.shared / 'manifest.json', *self.shared.rglob('*.vo')]
        before = {str(p): (p.stat().st_ino, p.stat().st_mtime_ns) for p in paths}
        result = shared_spec.ensure(self.bundle, 600, cache_root=self.cache)
        self.assertFalse(result.created)
        self.assertEqual(before, {str(p): (p.stat().st_ino, p.stat().st_mtime_ns)
                                  for p in paths})
        self.assertTrue(all(p.stat().st_mode & 0o222 == 0 for p in paths))
        self.assertTrue(all(p.stat().st_mode & 0o222 == 0
                            for p in [self.shared, *self.shared.rglob('*')]))

    def _copy_cache(self, name):
        cache = self.parent / name
        copied = cache / self.shared.name
        shutil.copytree(self.shared, copied)
        return cache, copied

    def test_modified_shared_object_rejected_before_proof(self):
        from unittest.mock import patch
        from scripts.property.program_proof import verify, shared_spec
        cache, copied = self._copy_cache('tampered')
        path = copied / 'support/Execution.vo'
        path.chmod(0o644)
        with path.open('ab') as stream:
            stream.write(b'corruption')
        case, sources = VerificationTests()._case(0)
        with patch.object(shared_spec, 'CACHE_ROOT', cache):
            result = verify.verify_case(case, sources, case.run, timeout=600)
        self.assertEqual(result.status, 'rejected', result.reason)
        self.assertIn('shared object hash mismatch', result.reason)
        self.assertFalse(result.coqchk_passed)
        self.assertFalse((case.run / 'logs/proof-final.log').exists())

    def test_other_translation_cannot_use_published_objects(self):
        from scripts.property.program_proof import shared_spec
        other = self.parent / 'other-translation'
        other.mkdir()
        for name in ('translation.json', 'source-provenance.json', 'proof-source-manifest.json'):
            shutil.copy2(EXISTING / name, other / name)
        for name in ('spec', 'support'):
            (other / name).symlink_to(EXISTING / name, target_is_directory=True)
        # A valid distinct provenance identifier, with the same generated source bytes.
        with (other / 'translation.json').open('a') as stream:
            stream.write('\n')
        changed = evidence.load_translation(other)
        with self.assertRaisesRegex(ValueError, 'shared specification identity mismatch'):
            shared_spec.validate(self.shared, changed, timeout=600)

    def test_shared_types_match_fresh_case_compilation(self):
        from scripts.property.program_proof.coq import _copy_sources, flags, run_command
        case, _ = VerificationTests()._case(0)
        _copy_sources(self.bundle.spec_dir, case.run / 'spec')
        shutil.copytree(self.shared / 'support', case.run / 'support')
        shutil.copytree(self.shared / 'proof-support', case.run / 'proof-support')
        source = case.run / 'spec/Generated/Types_0000.v'
        result = run_command(['bash', str(COQ_ENV), 'coqc', '-q', '-noglob',
                              *flags(case.run), str(source)], case.run,
                             case.run / 'logs/fresh-types.log', 600)
        self.assertEqual(result.returncode, 0)
        self.assertEqual(evidence._sha256(source.with_suffix('.vo')),
                         evidence._sha256(self.shared / 'spec/Generated/Types_0000.vo'))

    def test_malformed_manifest_is_rejected(self):
        from scripts.property.program_proof import shared_spec
        _, copied = self._copy_cache('malformed')
        path = copied / 'manifest.json'
        path.chmod(0o644)
        for invalid in ([], {'identity': {}}, {'commands': []}):
            path.write_text(json.dumps(invalid))
            with self.subTest(manifest=invalid), self.assertRaises(ValueError):
                shared_spec.validate(copied, self.bundle, timeout=600)

    def test_missing_object_or_composition_closure_is_rejected(self):
        from scripts.property.program_proof import shared_spec
        _, copied = self._copy_cache('missing')
        (copied / 'support').chmod(0o755)
        (copied / 'support/Execution.vo').unlink()
        with self.assertRaisesRegex(ValueError, 'shared object'):
            shared_spec.validate(copied, self.bundle, timeout=600)
        _, copied = self._copy_cache('closure')
        log = copied / 'logs/composition.log'
        log.chmod(0o644)
        log.write_text('Axioms: invalid\n')
        with self.assertRaisesRegex(ValueError, 'shared log hash mismatch'):
            shared_spec.validate(copied, self.bundle, timeout=600)

    def test_constant_shared_verification_checks_full_kernel_dag(self):
        from unittest.mock import patch
        from scripts.property.program_proof import verify, shared_spec
        case, sources = VerificationTests()._case(0)
        with patch.object(shared_spec, 'CACHE_ROOT', self.cache):
            result = verify.verify_case(case, sources, case.run, timeout=600)
        self.assertEqual(result.status, 'proven', result.reason)
        self.assertTrue(result.assumptions_closed)
        self.assertTrue(result.coqchk_passed)
        self.assertEqual(result.specification_method, 'shared')
        self.assertEqual(result.shared_spec['path'], str(self.shared))
        self.assertEqual(result.shared_spec['manifest_sha256'],
                         evidence._sha256(self.shared / 'manifest.json'))
        self.assertFalse(result.shared_spec['created'])
        self.assertIn('Replay.GoalCheck', result.commands[-1].argv)
        self.assertNotIn('-norec', result.commands[-1].argv)
        self.assertFalse((case.run / 'spec').exists())
        saved = json.loads((case.run / 'result.json').read_text())
        self.assertEqual(saved['shared_spec'], result.shared_spec)


class NativeTests(unittest.TestCase):
    def test_baseline_recording_agree(self):
        from scripts.property.program_proof import native
        translation = evidence.load_translation(EXISTING)
        input_file = ROOT / "scripts/tests/fixtures/program_proof/constant.p4"
        run = evidence.create_run(STATE / "checks", "constant_native")
        case = native.collect_case(translation, input_file, (), "constant_native", run, 600)
        self.assertEqual((case.goal.initial_fresh, case.goal.final_fresh), (0, 0))
        self.assertTrue(all(event.complete for event in case.events))
        comparison = json.loads((run / "native/comparison.json").read_text())
        self.assertTrue(comparison["same_input_ast"])
        self.assertTrue(comparison["same_output_ir"])
        self.assertTrue(comparison["same_fresh"])
        metadata = json.loads(translation.metadata_path.read_text())
        keys = {(row["call"], row["id"], row["location"])
                for row in metadata["branches"]}
        self.assertTrue(all((event.target, event.source, event.location) in keys
                            for event in case.events if event.kind in ("rule", "clause")))
        self.assertTrue((run / "native/recording/logs/recording-patch.log").is_file())

    def test_two_paths_do_not_reuse_basic_routing_input(self):
        from scripts.property.program_proof import native
        translation = evidence.load_translation(EXISTING)
        fixture = ROOT / "scripts/tests/fixtures/program_proof"
        constant_run = evidence.create_run(STATE / "checks", "constant_paths")
        enum_run = evidence.create_run(STATE / "checks", "enum_paths")
        constant = native.collect_case(translation, fixture / "constant.p4", (),
                                       "constant_paths", constant_run, 600)
        enum = native.collect_case(translation, fixture / "enum_alias.p4",
                                   (Path("/workspace/spec4pbt/_opam-testing-theorems/"
                                         "p4-trace-spike-20261125T064255Z/cases/p4include"),),
                                   "enum_paths", enum_run, 600)
        self.assertNotEqual(constant.case_data.read_bytes(), enum.case_data.read_bytes())
        self.assertNotEqual(constant.events[0].args, enum.events[0].args)
        self.assertNotEqual(constant.goal.theorem_name, enum.goal.theorem_name)

    def test_quoted_sibling_include_snapshot(self):
        from scripts.property.program_proof import native
        fixture = ROOT / "scripts/tests/fixtures/program_proof/local_include"
        run = evidence.create_run(STATE / "checks", "sibling")
        staged = native.snapshot_input(fixture / "main.p4", (), run)
        self.assertEqual((staged.input_path.parent / "defs.p4").read_bytes(),
                         (fixture / "defs.p4").read_bytes())
        self.assertIn("typedef bit<8> Byte;", (staged.input_path.parent / "defs.p4").read_text())
        provenance = json.loads(staged.provenance.read_text())
        self.assertEqual(len(provenance["files"]), 2)
        translation = evidence.load_translation(EXISTING)
        collected = native.collect_case(translation, fixture / "main.p4", (),
                                        "sibling", evidence.create_run(STATE / "checks", "sibling_native"),
                                        600)
        comparison = json.loads((collected.run / "native/comparison.json").read_text())
        self.assertTrue(comparison["same_input_ast"])
        self.assertTrue(comparison["same_output_ir"])

    def test_unsupported_preprocessor_path_is_incomplete(self):
        from scripts.property.program_proof import native
        translation = evidence.load_translation(EXISTING)
        with tempfile.TemporaryDirectory(prefix="path with space ", dir=STATE / "checks") as tmp:
            input_file = Path(tmp) / "constant.p4"
            input_file.write_text("const bit<8> x = 8w1;\n")
            run = evidence.create_run(STATE / "checks", "path_space")
            with self.assertRaisesRegex(native.IncompleteError, "unsupported-preprocessor-path"):
                native.collect_case(translation, input_file, (), "path_space", run, 600)

    def test_parent_relative_include_keeps_layout(self):
        from scripts.property.program_proof import native
        with tempfile.TemporaryDirectory(prefix="parent_include_", dir=STATE / "checks") as tmp:
            root = Path(tmp)
            (root / "sub").mkdir()
            (root / "defs.p4").write_text("typedef bit<8> Byte;\n")
            (root / "sub/main.p4").write_text(
                '#include "../defs.p4"\nconst Byte x = 8w1;\n')
            run = evidence.create_run(STATE / "checks", "parent_include")
            staged = native.snapshot_input(root / "sub/main.p4", (), run)
            self.assertEqual(staged.input_path.read_bytes(),
                             (root / "sub/main.p4").read_bytes())
            self.assertEqual((staged.input_path.parent.parent / "defs.p4").read_bytes(),
                             (root / "defs.p4").read_bytes())

    def test_include_order_selects_one_same_named_dependency(self):
        from scripts.property.program_proof import native
        with tempfile.TemporaryDirectory(prefix="include_order_", dir=STATE / "checks") as tmp:
            root = Path(tmp)
            for name, content in (("first", "typedef bit<8> Byte;\n"),
                                  ("second", "typedef bit<16> Byte;\n")):
                (root / name).mkdir()
                (root / name / "defs.p4").write_text(content)
            (root / "main.p4").write_text(
                '#include <defs.p4>\nconst Byte x = 8w1;\n')
            run = evidence.create_run(STATE / "checks", "include_order")
            staged = native.snapshot_input(root / "main.p4",
                                           (root / "second", root / "first"), run)
            self.assertEqual((staged.include_dirs[0] / "defs.p4").read_text(),
                             "typedef bit<16> Byte;\n")
            self.assertFalse((staged.include_dirs[1] / "defs.p4").exists())
            provenance = json.loads(staged.provenance.read_text())
            self.assertEqual(provenance["include_order"],
                             [str(root / "second"), str(root / "first")])

    def test_missing_include_is_rejected(self):
        from scripts.property.program_proof import native
        with tempfile.TemporaryDirectory(prefix="missing_include_", dir=STATE / "checks") as tmp:
            input_file = Path(tmp) / "main.p4"
            input_file.write_text('#include "absent.p4"\n')
            run = evidence.create_run(STATE / "checks", "missing_include")
            with self.assertRaisesRegex(ValueError, "missing include dependency"):
                native.snapshot_input(input_file, (), run)

    def test_dependency_scan_timeout_is_incomplete(self):
        from unittest.mock import patch
        from scripts.property.program_proof import native
        run = evidence.create_run(STATE / "checks", "slow_preprocessor")
        input_file = ROOT / "scripts/tests/fixtures/program_proof/constant.p4"
        with patch("scripts.property.program_proof.native.subprocess.run",
                   side_effect=subprocess.TimeoutExpired(["cc", "-M"], 1)):
            with self.assertRaisesRegex(native.IncompleteError,
                                        "timeout: include dependency scan"):
                native.snapshot_input(input_file, (), run, timeout=1)


class CLITests(unittest.TestCase):
    def test_help_exposes_two_explicit_paths(self):
        result = subprocess.run(["python3", "-B", "-m", "scripts.property.program_proof",
                                 "--help"], cwd=ROOT, capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("from-replay", result.stdout)
        self.assertIn("from-p4", result.stdout)

    def test_unsupported_path_reports_incomplete(self):
        with tempfile.TemporaryDirectory(prefix="path with space ", dir=STATE / "checks") as tmp:
            input_file = Path(tmp) / "constant.p4"
            input_file.write_text("const bit<8> x = 8w1;\n")
            result = subprocess.run([
                "python3", "-B", "-m", "scripts.property.program_proof", "from-p4",
                "--translation", str(EXISTING), "--input", str(input_file),
                "--case", "unsupported_path", "--timeout", "600"],
                cwd=ROOT, capture_output=True, text=True)
            self.assertEqual(result.returncode, 2, result.stderr)
            report = json.loads(result.stdout)
            self.assertEqual(report["status"], "incomplete")
            self.assertIn("unsupported-preprocessor-path", report["reason"])
            self.assertTrue(Path(report["evidence_dir"], "result.json").is_file())


if __name__ == "__main__":
    unittest.main()
