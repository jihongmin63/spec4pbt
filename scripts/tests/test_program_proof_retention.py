"""Metadata-free retention checks; real Coq cases require an explicit build slot."""
from __future__ import annotations

from contextlib import ExitStack
from dataclasses import asdict
import importlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time
import unittest
from unittest.mock import patch

from scripts.property.program_proof import evidence, shared_spec
from scripts.property.program_proof.coq import flags


LEGACY = ('3d20bdf0d049', '4f260b9c8c06', '850e2a91612e', 'd5d94af1ff33')
MODULES = ('TraceData', 'CaseData', 'ReplayTactics', 'Proofs_0000', 'ProgramProof', 'GoalCheck')


def goalcheck(case_id, outcome='Success', initial=0, final=1, scope=True):
    result = {'Success': '(Success case_expected)', 'Unmatch': 'Unmatch',
              'Error': '(Error case_error)'}[outcome]
    return ('From Coq Require Import String List ZArith NArith.\n'
            'From ALCoq Require Import Execution.\n'
            'From P4Spec.Generated Require Import InductiveRelations_0000 InductiveRelations_0001.\n'
            'From Replay Require Import TraceData CaseData ProgramProof.\n'
            + ('Open Scope string_scope.\n' if scope else '') +
            f'Definition checked_goal : Program_ok_eval case_input (Program_ok_paths tt) None '
            f'{{| next_fresh := {initial} |}} {result} {{| next_fresh := {final} |}} := '
            f'Replay.ProgramProof.{case_id}_Program_ok.\nPrint Assumptions checked_goal.\n')


def snapshot(path):
    return {str(p.relative_to(path)): evidence._sha256(p)
            for p in path.rglob('*') if p.is_file() and not p.is_symlink()}


class RetentionTests(unittest.TestCase):
    def setUp(self):
        try:
            self.r = importlib.import_module('scripts.property.program_proof.retention')
        except ImportError:
            self.fail('retention core has not been implemented')
        checks = evidence.STATE / 'checks'
        checks.mkdir(parents=True, exist_ok=True)
        self.temp = Path(tempfile.mkdtemp(prefix='retention-test.', dir=checks))
        self.addCleanup(shutil.rmtree, self.temp)
        self.state = self.temp / 'state'
        self.proofs = self.state / 'experiments/test/proofs'
        self.stage = self.state / 'checks/workers'
        self.cache = self.state / 'spec/cache-key'
        for path in (self.proofs, self.stage, self.cache / 'spec/Generated',
                     self.cache / 'proof-support', self.cache / 'support'):
            path.mkdir(parents=True)
        (self.cache / 'manifest.json').write_text('{}\n')
        (self.cache / 'proof-support/ProgramComposition.v').write_text('composition\n')
        generated = self.cache / 'spec/Generated'
        (generated / 'Types_0000.v').write_text('Definition type_p4programIR := nat.\n')
        (generated / 'InductiveRelations_0000.v').write_text(
            'Definition Program_ok_paths (_ : unit) := nil.\n')
        (generated / 'InductiveRelations_0001.v').write_text(
            'Monomorphic Inductive Program_ok_eval : Prop := .\n')
        self.bundle = evidence.TranslationBundle(
            self.cache, self.cache / 'spec', self.cache / 'metadata.json', 'm', (),
            {}, {}, {}, {}, {}, 'translation', 'source', 'proof', None)
        self.cases = []
        for index in range(1, 7):
            source = self.temp / f'input{index}.p4'
            source.write_text(f'input {index}\n')
            self.cases.append({'id': f'p4bench_{index:012x}', 'path': str(source),
                               'sha256': evidence._sha256(source), 'category': 'samples'})
        for legacy in LEGACY:
            path = self.proofs / ('program-proof.p4c_' + legacy + '.preserved')
            (path / 'proof').mkdir(parents=True)
            (path / 'proof/legacy.v').write_text(legacy)
            (path / 'proof/legacy.vo').write_text(legacy)
        self.legacy_before = {p.name: snapshot(p) for p in self.proofs.iterdir()}
        self.stack = ExitStack()
        self.addCleanup(self.stack.close)
        self.stack.enter_context(patch.object(evidence, 'STATE', self.state))
        self.validator = self.stack.enter_context(patch.object(
            shared_spec, 'validate', return_value=evidence._sha256(self.cache / 'manifest.json')))
        self.commands = []
        self.real_run_coq = self.r._run_coq
        self.stack.enter_context(patch.object(self.r, '_run_coq', self.fake_coq))
        self.ctx = self.context()

    def context(self, **kwargs):
        return self.r.initialize_context(self.bundle, self.cache, self.proofs,
                                         self.stage, self.cases, timeout=10, **kwargs)

    def fake_coq(self, ctx, argv, text=None):
        self.commands.append((argv, text))
        if 'coqchk' in argv:
            return 'Modules were successfully checked\n'
        return ('eq_refl : GoalCheck.checked_goal = ProgramProof.case_Program_ok\n'
                'TraceData.case_error : Execution.ExecutionError\n'
                'Closed under the global context\n')

    def package(self, index=0, outcome='Success', parent=None, scope=True):
        case = self.cases[index]
        run = (parent or self.stage) / ('program-proof.' + case['id'] + '.fixture')
        proof = run / 'proof'
        proof.mkdir(parents=True)
        for name in MODULES:
            (proof / (name + '.v')).write_text(name + '\n')
            (proof / (name + '.vo')).write_bytes((name + ' object\n').encode())
        (proof / 'GoalCheck.v').write_text(goalcheck(case['id'], outcome, scope=scope))
        return run

    def worker(self, index=0, outcome='Success', parent=None, *, existing=None):
        run = existing if existing is not None else self.package(index, outcome, parent)
        case = self.cases[index]
        for name in ('data', 'inputs', 'logs'):
            (run / name).mkdir()
        shutil.copy2(run / 'proof/CaseData.v', run / 'data/CaseData.v')
        shutil.copy2(run / 'proof/TraceData.v', run / 'data/TraceData.v')
        (run / 'data/events.json').write_text('[]\n')
        copy = run / 'inputs/input.p4'
        shutil.copy2(case['path'], copy)
        input_snapshot = {'input': case['path'], 'snapshot_input': str(copy),
                          'include_order': [], 'snapshot_include_order': [],
                          'files': [{'original': case['path'], 'snapshot': str(copy),
                                     'alternate_snapshots': [], 'sha256': case['sha256']}]}
        (run / 'inputs/provenance.json').write_text(json.dumps(input_snapshot))
        (run / 'provenance.json').write_text(json.dumps({
            'input_snapshot': str(run / 'inputs/provenance.json')}))
        goal = evidence.Goal('Program_ok_eval', 'case_input',
                             {'Success': 'case_expected', 'Unmatch': '', 'Error': 'case_error'}[outcome],
                             0, 1, case['id'] + '_Program_ok', outcome)
        sealed = {name: evidence._sha256(run / name) for name in
                  ('data/CaseData.v', 'data/TraceData.v', 'data/events.json',
                   'provenance.json', 'inputs/input.p4', 'inputs/provenance.json')}
        manifest = {'schema_version': 1, 'translation': str(self.bundle.root),
                    'translation_sha256': 'translation', 'source_provenance_sha256': 'source',
                    'goal': asdict(goal), 'completeness': 'complete', 'files': sealed}
        (run / 'case-bundle.json').write_text(json.dumps(manifest))
        hashes = {name + '.v': evidence._sha256(run / 'proof' / (name + '.v')) for name in MODULES}
        (run / 'proof-manifest.json').write_text(json.dumps({
            'dependency_unit': 'InductiveRelations_0001', 'paths_unit': 'InductiveRelations_0000',
            'theorem': 'Replay.ProgramProof.' + goal.theorem_name,
            'source_sha256': {k: v for k, v in hashes.items() if k != 'GoalCheck.v'}}))
        hashes['ProgramComposition.v'] = evidence._sha256(self.cache / 'proof-support/ProgramComposition.v')
        commands = []
        for module in MODULES:
            log = run / 'logs' / (module + '.log')
            log.write_text('Closed under the global context\n')
            commands.append({'argv': ['bash', str(self.ctx.coq_env), 'coqc', '-q', '-noglob',
                                      *flags(self.cache, run / 'proof'), str(run / 'proof' / (module + '.v'))],
                             'returncode': 0, 'timed_out': False, 'seconds': 0.01, 'log': str(log)})
        kernel = run / 'logs/coqchk.log'
        kernel.write_text('Modules were successfully checked\n')
        commands.append({'argv': ['bash', str(self.ctx.coq_env), 'coqchk',
                                  *flags(self.cache, run / 'proof'), 'Replay.GoalCheck'],
                         'returncode': 0, 'timed_out': False, 'seconds': 0.01, 'log': str(kernel)})
        report = {'status': 'proven', 'phase': 'complete', 'reason': 'complete',
                  'commands': commands, 'assumptions_closed': True, 'coqchk_passed': True,
                  'theorem_name': 'Replay.ProgramProof.' + goal.theorem_name,
                  'statement': goal.statement(), 'source_sha256': hashes,
                  'specification_method': 'shared',
                  'shared_spec': {'path': str(self.cache), 'key': self.cache.name,
                                  'manifest_sha256': self.ctx.manifest_sha256},
                  'outcome_kind': outcome}
        (run / 'result.json').write_text(json.dumps(report))
        return run

    def test_context_validates_cache_once_and_rechecks_three_outcomes(self):
        for index, outcome in enumerate(('Success', 'Unmatch', 'Error')):
            run = self.package(index, outcome, scope=index != 0)
            result = self.r.recheck_retained(self.ctx, run)
            self.assertEqual(result.goal.outcome_kind, outcome)
            self.assertTrue(result.kernel_checked)
            self.assertTrue(result.qualified_checked)
        self.validator.assert_called_once()
        self.assertEqual(len(self.commands), 6)

    def test_modes_run_only_the_promised_checks(self):
        run = self.package()
        fast = self.r.recheck_retained(self.ctx, run, 'fast')
        self.assertFalse(fast.kernel_checked or fast.qualified_checked)
        self.assertEqual(self.commands, [])
        checked = self.r.recheck_retained(self.ctx, run, 'coqtop')
        self.assertFalse(checked.kernel_checked)
        self.assertTrue(checked.qualified_checked)
        with self.assertRaises(ValueError):
            self.r.recheck_retained(self.ctx, run, 'invalid')

    def test_fast_structure_check_does_not_read_every_object_for_unused_hashes(self):
        run = self.package()
        with patch.object(self.r, '_sha256', side_effect=AssertionError('unexpected artifact hashing')):
            result = self.r.recheck_retained(self.ctx, run, 'fast')
        self.assertFalse(result.kernel_checked)

    def test_qualified_script_and_recursive_flags_bind_real_goal_and_theorem(self):
        run = self.package(outcome='Error')
        self.r.recheck_retained(self.ctx, run)
        kernel, check = self.commands
        self.assertEqual(kernel[0][-1], 'Replay.GoalCheck')
        self.assertNotIn('-norec', kernel[0])
        self.assertIn('-q', check[0])
        self.assertIn('-quiet', check[0])
        self.assertNotIn('Import', check[1])
        for name in ('P4Spec.Generated.InductiveRelations_0001.Program_ok_eval',
                     'P4Spec.Generated.InductiveRelations_0000.Program_ok_paths',
                     'ALCoq.Execution.Build_FreshState',
                     '@ALCoq.Execution.Error P4Spec.Generated.Types_0000.type_p4programIR',
                     'Replay.TraceData.case_error', 'Replay.CaseData.case_input',
                     'Check (eq_refl : Replay.GoalCheck.checked_goal = Replay.ProgramProof.' + self.cases[0]['id']):
            self.assertIn(name, check[1])

    def test_incomplete_or_error_output_never_passes_even_with_zero_returncode(self):
        run = self.package()
        for output in ('', 'Closed under the global context\n',
                       'eq_refl : x = x\nError: spoof\nClosed under the global context'):
            with self.subTest(output=output), patch.object(self.r, '_run_coq', return_value=output):
                with self.assertRaises(ValueError):
                    self.r.recheck_retained(self.ctx, run, 'coqtop')

    def test_full_template_rejects_injection_wrong_binding_and_arbitrary_error_term(self):
        run = self.package()
        path = run / 'proof/GoalCheck.v'
        good = path.read_text()
        for bad in (good + 'Definition injected := True.\n',
                    good.replace('Program_ok_eval case_input', '(fun _ => True) case_input'),
                    good.replace(self.cases[0]['id'], self.cases[1]['id']),
                    good.replace('(Success case_expected)', '(Error (InternalErr arbitrary))'),
                    good.replace('next_fresh := 0', 'next_fresh := 00')):
            with self.subTest(bad=bad):
                path.write_text(bad)
                with self.assertRaises(ValueError):
                    self.r.recheck_retained(self.ctx, run, 'fast')

    def test_missing_extra_reverse_object_or_symlink_is_rejected(self):
        run = self.package()
        path = run / 'proof/CaseData.vo'
        data = path.read_bytes()
        path.unlink()
        with self.assertRaises(ValueError):
            self.r.recheck_retained(self.ctx, run, 'fast')
        path.symlink_to(self.cache / 'manifest.json')
        with self.assertRaises(ValueError):
            self.r.recheck_retained(self.ctx, run, 'fast')
        path.unlink()
        path.write_bytes(data)
        extra = run / 'proof/Unknown.vo'
        extra.write_bytes(b'object')
        with self.assertRaises(ValueError):
            self.r.recheck_retained(self.ctx, run, 'fast')

    def test_certify_prune_and_atomic_publish_leave_no_runtime_under_experiment(self):
        for index, outcome in enumerate(('Success', 'Unmatch', 'Error')):
            run = self.worker(index, outcome)
            (run / 'proof/CaseData.glob').write_text('discard')
            retained = self.r.certify_and_prune(self.ctx, self.cases[index], run)
            self.assertEqual({p.name for p in run.iterdir()}, {'proof'})
            self.assertTrue(all(p.suffix in ('.v', '.vo') for p in (run / 'proof').iterdir()))
            self.assertEqual([p for p in self.proofs.rglob('*.json')], [])
            published = self.r.publish_retained(self.ctx, retained)
            self.assertFalse(run.exists())
            self.assertEqual(published.parent, self.proofs)
            with self.assertRaises(ValueError):
                self.r.remove_owned(self.ctx, published, recovery=True)
        self.assertEqual([p for p in self.proofs.parent.rglob('*') if p.suffix in ('.json', '.log')], [])

    def test_source_only_case_error_or_shadowing_tamper_is_rejected_before_prune(self):
        for module in ('CaseData', 'TraceData', 'ProgramProof'):
            with self.subTest(module=module):
                run = self.worker(('CaseData', 'TraceData', 'ProgramProof').index(module))
                with (run / 'proof' / (module + '.v')).open('a') as stream:
                    stream.write('Definition Program_ok_eval := True.\n')
                with self.assertRaises(ValueError):
                    self.r.certify_and_prune(self.ctx, self.cases[('CaseData', 'TraceData', 'ProgramProof').index(module)], run)
                self.assertTrue((run / 'result.json').exists())

    def test_forged_metadata_snapshot_logs_or_final_command_order_is_rejected(self):
        mutations = (
            lambda report: report.update(outcome_kind='Error'),
            lambda report: report['commands'][-1]['argv'].insert(-1, '-norec'),
            lambda report: report['commands'].__setitem__(-2, report['commands'][-3]),
            lambda report: report['shared_spec'].update(manifest_sha256='forged'),
            lambda report: report['source_sha256'].pop('CaseData.v'),
        )
        for index, mutate in enumerate(mutations):
            with self.subTest(index=index):
                run = self.worker(index)
                path = run / 'result.json'
                report = json.loads(path.read_text())
                mutate(report)
                path.write_text(json.dumps(report))
                with self.assertRaises(ValueError):
                    self.r.certify_and_prune(self.ctx, self.cases[index], run)
                self.assertTrue(path.exists())
        run = self.worker(5)
        (run / 'inputs/input.p4').write_text('changed')
        with self.assertRaises(ValueError):
            self.r.certify_and_prune(self.ctx, self.cases[5], run)

    def test_final_log_paths_cannot_use_traversal(self):
        run = self.worker()
        path = run / 'result.json'
        report = json.loads(path.read_text())
        report['commands'][-1]['log'] = str(run / 'logs/../logs/coqchk.log')
        path.write_text(json.dumps(report))
        with self.assertRaises(ValueError):
            self.r.certify_and_prune(self.ctx, self.cases[0], run)
        self.assertTrue(path.exists())

    def test_result_is_deleted_first_and_half_prune_recovers_without_certifying(self):
        run = self.worker(parent=self.proofs)
        original = self.r._delete_entry

        def crash(path):
            self.assertFalse((run / 'result.json').exists())
            raise OSError('controlled prune interruption')

        with patch.object(self.r, '_delete_entry', crash):
            with self.assertRaises(OSError):
                self.r.certify_and_prune(self.ctx, self.cases[0], run, recovery=True)
        self.assertFalse((run / 'result.json').exists())
        result = self.r.resume_scan(self.ctx, 'fast', recheck_sample=0)
        self.assertIn(self.cases[0]['id'], result.requeue)
        self.assertFalse(run.exists())

    def test_corrupt_unpruned_result_is_removed_and_requeued(self):
        run = self.worker(parent=self.proofs)
        (run / 'result.json').write_text('{broken json')
        result = self.r.resume_scan(self.ctx, 'fast', recheck_sample=0)
        self.assertEqual(result.retained, {})
        self.assertIn(self.cases[0]['id'], result.requeue)
        self.assertFalse(run.exists())
        self.assertEqual({p.name: snapshot(p) for p in self.proofs.iterdir()}, self.legacy_before)

    def test_result_deleted_top_only_proof_with_aux_is_recovered_after_restart(self):
        run = self.worker(parent=self.proofs)
        (run / 'proof/CaseData.glob').write_text('interrupted prune artifact')
        for path in list(run.iterdir()):
            if path.name != 'proof':
                if path.is_dir():
                    shutil.rmtree(path)
                else:
                    path.unlink()
        restarted = self.context()
        result = self.r.resume_scan(restarted, 'fast', recheck_sample=0)
        self.assertIn(self.cases[0]['id'], result.requeue)
        self.assertFalse(run.exists())

    def test_duplicate_or_unknown_names_halt_before_recovery_deletion(self):
        for unknown in ('unexpected', 'program-proof.p4bench_ffffffffffff.unknown',
                        'program-proof.' + self.cases[0]['id'] + '.duplicate'):
            with self.subTest(unknown=unknown):
                run = self.worker(parent=self.proofs)
                (run / 'result.json').write_text('{broken')
                extra = self.proofs / unknown
                extra.mkdir()
                with self.assertRaises(ValueError):
                    self.r.resume_scan(self.ctx, 'fast', recheck_sample=0)
                self.assertTrue(run.exists())
                shutil.rmtree(extra)
                shutil.rmtree(run)

    def test_legacy_and_initial_completed_packages_are_never_mutation_owned(self):
        initial = self.package(parent=self.proofs)
        baseline = {p.name: snapshot(p) for p in self.proofs.iterdir()}
        ctx = self.context(baseline=baseline)
        for run in self.proofs.iterdir():
            for function in (self.r.owned, self.r.remove_owned, self.r.prune):
                with self.subTest(run=run.name, function=function.__name__):
                    with self.assertRaises(ValueError):
                        function(ctx, run, recovery=True)
        scan = self.r.resume_scan(ctx, 'fast', recheck_sample=0)
        self.assertEqual(set(scan.retained), {self.cases[0]['id']})
        self.assertEqual({p.name: snapshot(p) for p in self.proofs.iterdir()}, baseline)
        self.r.assert_legacy_unchanged(ctx)
        (initial / 'proof/CaseData.v').write_text('tampered source')
        with self.assertRaises(ValueError):
            self.r.resume_scan(ctx, 'fast', recheck_sample=0)

    def test_full_sample_runs_without_revalidating_cache_per_package(self):
        for index in range(3):
            self.package(index, parent=self.proofs)
        scan = self.r.resume_scan(self.ctx, 'fast', recheck_sample=1)
        self.assertEqual(len(scan.retained), 3)
        self.assertEqual(sum(p.kernel_checked for p in scan.retained.values()), 1)
        self.validator.assert_called_once()

    def test_cleanup_failures_preserve_recovery_run(self):
        from scripts.property.program_proof.process_tree import OwnershipError
        for index, error in enumerate((OwnershipError('uncertain ownership'), TimeoutError('cleanup timeout'))):
            with self.subTest(error=type(error).__name__):
                run = self.worker(index, parent=self.proofs)
                with patch.object(self.r, '_run_coq', side_effect=error):
                    with self.assertRaises(type(error)):
                        self.r.resume_scan(self.ctx, 'fast', recheck_sample=0)
                self.assertTrue(run.exists())
                shutil.rmtree(run)

    def test_owned_command_deadline_and_cancellation_kill_descendants_preserve_sentinel(self):
        sentinel = subprocess.Popen([sys.executable, '-B', '-c', 'import time; time.sleep(60)'],
                                    cwd=evidence.ROOT)
        try:
            for kind in ('deadline', 'cancel'):
                with self.subTest(kind=kind):
                    marker = self.temp / ('child-' + kind)
                    code = ('import pathlib,subprocess,sys,time; '
                            'p=subprocess.Popen([sys.executable,"-B","-c","import time; time.sleep(60)"],start_new_session=True); '
                            'pathlib.Path(sys.argv[1]).write_text(str(p.pid)); time.sleep(60)')
                    self.ctx.deadline = time.monotonic() + 0.3 if kind == 'deadline' else None
                    self.ctx.cancel_requested = (lambda: marker.exists()) if kind == 'cancel' else None
                    with self.assertRaises(self.r.CheckInterrupted):
                        self.real_run_coq(self.ctx, [sys.executable, '-B', '-c', code, str(marker)])
                    self.assertTrue(marker.exists())
                    self.assertFalse(Path('/proc', marker.read_text()).exists())
                    self.assertIsNone(sentinel.poll())
        finally:
            sentinel.terminate()
            sentinel.wait()


@unittest.skipUnless(os.environ.get('PROGRAM_PROOF_RETENTION_COQ') == '1',
                     'real Coq retention fixtures require the allocated compiler slot')
class RetentionCoqSecurityTests(unittest.TestCase):
    """The toy specification uses N aliases and three closed constructor proofs."""

    context = RetentionTests.context
    fake_coq = RetentionTests.fake_coq
    package = RetentionTests.package
    worker = RetentionTests.worker

    def setUp(self):
        RetentionTests.setUp(self)
        # Retention unit tests inherit no real compiler work. This separate class
        # replaces only the external execution boundary when explicitly enabled.
        self.stack.close()
        self.stack = ExitStack()
        self.addCleanup(self.stack.close)
        self.stack.enter_context(patch.object(evidence, 'STATE', self.state))
        self.stack.enter_context(patch.object(shared_spec, 'validate', return_value='tiny-cache'))
        self.ctx = self.context()
        self.ctx.timeout = 120
        self.write_spec()

    def compile(self, run, path):
        self.r._run_coq(self.ctx, ['bash', str(self.ctx.coq_env), 'coqc', '-q', '-noglob',
                                  *flags(self.cache, run / 'proof'), str(path)])

    def write_spec(self):
        (self.cache / 'support/Execution.v').write_text('''From Coq Require Import NArith.
Inductive ExecutionError := InternalErr : N -> ExecutionError.
Record FreshState := { next_fresh : nat }.
Inductive EvalResult (A : Type) := Success : A -> EvalResult A | Unmatch : EvalResult A | Error : ExecutionError -> EvalResult A.
Arguments Success {A} _.
Arguments Unmatch {A}.
Arguments Error {A} _.
''')
        generated = self.cache / 'spec/Generated'
        (generated / 'Types_0000.v').write_text('From Coq Require Import NArith.\nDefinition type_p4program := N.\nDefinition type_p4programIR := N.\n')
        (generated / 'InductiveRelations_0000.v').write_text('From Coq Require Import List.\nDefinition Program_ok_paths (_ : unit) : list nat := nil.\n')
        (generated / 'InductiveRelations_0001.v').write_text('''From Coq Require Import List NArith.
From ALCoq Require Import Execution.
From P4Spec.Generated Require Import Types_0000 InductiveRelations_0000.
Inductive Program_ok_eval : type_p4program -> list nat -> option (nat * type_p4programIR) -> FreshState -> EvalResult type_p4programIR -> FreshState -> Prop :=
| accept : forall x, Program_ok_eval x (Program_ok_paths tt) None (Build_FreshState 0) (Success x) (Build_FreshState 1)
| reject : forall x, Program_ok_eval x (Program_ok_paths tt) None (Build_FreshState 0) Unmatch (Build_FreshState 1)
| error : forall x, Program_ok_eval x (Program_ok_paths tt) None (Build_FreshState 0) (Error (InternalErr 7%N)) (Build_FreshState 1).
''')

    def real_package(self, index, outcome):
        run = self.package(index, outcome)
        proof = run / 'proof'
        header = 'From Coq Require Import String List ZArith NArith.\nFrom ALCoq Require Import Execution.\nFrom P4Spec.Generated Require Import Types_0000 InductiveRelations_0000 InductiveRelations_0001.\n'
        (proof / 'TraceData.v').write_text(header + 'Definition case_error : ExecutionError := InternalErr 7%N.\n')
        (proof / 'CaseData.v').write_text(header + 'Definition case_input : type_p4program := 1%N.\nDefinition case_expected : type_p4programIR := 1%N.\n')
        for module in ('ReplayTactics', 'Proofs_0000'):
            (proof / (module + '.v')).write_text('Definition fixture_marker := 0.\n')
        body = goalcheck(self.cases[index]['id'], outcome).split('Definition checked_goal : ', 1)[1].split(' := Replay.ProgramProof.', 1)[0]
        (proof / 'ProgramProof.v').write_text(header + 'From Replay Require Import TraceData CaseData.\n' +
            'Theorem ' + self.cases[index]['id'] + '_Program_ok : ' + body + '.\nProof. constructor. Qed.\n')
        spec_sources = [self.cache / 'support/Execution.v', self.cache / 'spec/Generated/Types_0000.v',
                       self.cache / 'spec/Generated/InductiveRelations_0000.v', self.cache / 'spec/Generated/InductiveRelations_0001.v',
                       ]
        for source in [*(p for p in spec_sources if not p.with_suffix('.vo').exists()),
                       *(proof / (name + '.v') for name in MODULES)]:
            self.compile(run, source)
        for artifact in proof.iterdir():
            if artifact.suffix not in ('.v', '.vo'):
                artifact.unlink()
        return run

    def test_three_closed_outcomes_and_compiled_shadow_error_binding_attacks(self):
        runs = [self.real_package(index, outcome) for index, outcome in enumerate(('Success', 'Unmatch', 'Error'))]
        for run in runs:
            self.assertTrue(self.r.recheck_retained(self.ctx, run, 'full').kernel_checked)
        # A canonical source can conceal a different compiled theorem binding;
        # the explicit eq_refl check must reject that compiled object.
        run = runs[0]
        program = run / 'proof/ProgramProof.v'
        original = program.read_text()
        program.write_text(original + 'Theorem ' + original.split('Theorem ', 1)[1].replace(
            self.cases[0]['id'] + '_Program_ok', 'other_Program_ok', 1))
        self.compile(run, program)
        exact = run / 'proof/GoalCheck.v'
        canonical = exact.read_text()
        exact.write_text(canonical.replace(self.cases[0]['id'] + '_Program_ok', 'other_Program_ok'))
        self.compile(run, exact)
        exact.write_text(canonical)
        for artifact in (run / 'proof').iterdir():
            if artifact.suffix not in ('.v', '.vo'):
                artifact.unlink()
        with self.assertRaises(ValueError):
            self.r.recheck_retained(self.ctx, run, 'full')
        # Compiled TraceData modification invalidates the dependent object DAG.
        trace = runs[2] / 'proof/TraceData.v'
        trace.write_text(trace.read_text().replace('InternalErr 7%N', 'InternalErr 8%N'))
        self.compile(runs[2], trace)
        for artifact in (runs[2] / 'proof').iterdir():
            if artifact.suffix not in ('.v', '.vo'):
                artifact.unlink()
        with self.assertRaises(ValueError):
            self.r.recheck_retained(self.ctx, runs[2], 'full')

    def test_compiled_namespace_shadow_is_rejected_by_qualified_goal(self):
        run = self.real_package(3, 'Success')
        case = run / 'proof/CaseData.v'
        case.write_text(case.read_text() + '''Definition Program_ok_eval
  (_ : type_p4program) (_ : list nat) (_ : option (nat * type_p4programIR))
  (_ : FreshState) (_ : EvalResult type_p4programIR) (_ : FreshState) : Prop := True.
''')
        program = run / 'proof/ProgramProof.v'
        program.write_text(program.read_text().replace('Proof. constructor.', 'Proof. exact I.'))
        for source in (case, program, run / 'proof/GoalCheck.v'):
            self.compile(run, source)
        for artifact in (run / 'proof').iterdir():
            if artifact.suffix not in ('.v', '.vo'):
                artifact.unlink()
        with self.assertRaises(ValueError):
            self.r.recheck_retained(self.ctx, run, 'full')

    def test_real_objects_survive_certify_prune_and_relocate(self):
        run = self.real_package(4, 'Unmatch')
        self.worker(4, 'Unmatch', existing=run)
        retained = self.r.certify_and_prune(self.ctx, self.cases[4], run)
        target = self.r.publish_retained(self.ctx, retained)
        self.assertTrue(self.r.recheck_retained(self.ctx, target, 'full').kernel_checked)
