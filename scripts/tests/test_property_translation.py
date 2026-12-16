"""Property predicates retain typed AL premise evaluation and fresh state."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from scripts import check
from scripts.property import rocq
from scripts.property.prepare import initial_candidate
from scripts.property.compiler import compile_spec, compile_debug
from scripts.property.debug import debug
from scripts.property.generation import load_samples
from translator.tests.determinism.run import automation

ROOT = Path(__file__).resolve().parents[2]
FIXTURES = ROOT / 'scripts/tests/fixtures/property/rocq'
sys.path.insert(0, str(ROOT / 'scripts'))
import run as runner


class PropertyTranslationTests(unittest.TestCase):
    def fresh_candidate(self, prop, publication):
        # These two fixtures accept every nat input. Direct v001 derivation
        # guesses Unicode text before inverse Fresh checks, which cannot
        # produce FRESH__n at size 4. Check an equivalent input-only candidate
        # instead; keep the translated relations and v001 unchanged.
        candidate = prop / 'candidates/v002'
        candidate.mkdir()
        (candidate / 'Candidate.v').write_text('''Require Import Property.Original.
From Coq Require Import NArith.
Inductive predicate : Original.Input -> Prop :=
| accepts : forall n : N, predicate (Original.mkInput n).
''')
        (candidate / 'Equivalence.v').write_text(automation(publication) + '''
Require Import Property.Original.
Require Property.candidates.v001.Candidate Property.candidates.v002.Candidate.
Theorem equivalent : forall x : Original.Input,
  Property.candidates.v001.Candidate.predicate x <->
  Property.candidates.v002.Candidate.predicate x.
Proof.
  intros [x]; split; intro H.
  - constructor.
  - econstructor; replay.
Qed.
''')
        return 'v002'

    def derive(self, directory, source, config, publication, *, size=4, count=6,
               reformulate_fresh=False):
        prop = directory / 'property'
        prop.mkdir(parents=True)
        original = rocq.render_original(source, config, publication=publication)
        (prop / 'Original.v').write_text(original)
        initial_candidate(prop, original, rocq.publication_plan(publication)['namespace'])
        candidate = self.fresh_candidate(prop, publication) if reformulate_fresh else 'v001'
        session = check.Session(prop, selected=candidate, fixture_root=publication, timeout=120)
        try:
            runner.execute(session, candidate, count, size, 0)
        except Exception as error:
            session.finish(error)
            raise
        session.finish()
        self.assertEqual(session.report['assumptions'], [])
        if reformulate_fresh:
            self.assertEqual(session.sequence, ['v001', 'v002'])
        self.assertEqual(session.report['schedule_variables'], ['x'])
        self.assertEqual(session.report['generator_factory_assumptions'], [])
        self.assertEqual(session.report['generator_proof'], 'not_checked')
        model = compile_spec(source, config)
        samples = load_samples(json.loads((session.directory / 'samples.json').read_text()),
                               model.inputs, model.type_schema)
        self.assertTrue(any(sample is not None for sample in samples))
        return model, samples

    def unified_fixture(self):
        directory = Path(tempfile.mkdtemp(prefix='property-unified-eval-',
                                         dir=ROOT / '_opam-testing-theorems/checks'))
        source = FIXTURES / 'unified_eval.watsup'
        config = directory / 'Property.toml'
        config.write_text('precondition = "Pre"\ngoal = "Goal"\n')
        publication = rocq.translate_property(source, config, directory / 'spec', profile='p4')
        plan = rocq.publication_plan(publication)
        self.assertEqual(plan['execution_api_version'], 2)
        self.assertEqual([c['relation'] for c in plan['calls']], ['Fresh_eval', 'Fresh_eval', 'Walk_eval'])
        self.assertEqual([c['initial_paths'] for c in plan['calls']],
                         ['Fresh_paths tt', 'Fresh_paths tt', 'Walk_paths tt'])
        return directory, source, config, publication

    def test_unified_eval_derives_with_fixed_initial_paths(self):
        directory, source, config, publication = self.unified_fixture()
        model, samples = self.derive(directory, source, config, publication)
        for sample in samples:
            if sample is not None:
                result = debug(compile_debug(model), sample)
                self.assertEqual(result.status, 'passed')
                self.assertEqual(result.trace['fresh_id'], 2)

    def test_unified_predicate_is_equivalent_to_source_eval(self):
        directory, source, config, publication = self.unified_fixture()
        (directory / 'Original.v').write_text(rocq.render_original(source, config, publication=publication))
        manifest = json.loads((publication / 'PassEvidence.json').read_text())
        compiled = json.loads((publication / manifest['evidence_dir'] / 'Compilation.json').read_text())
        generated = ''.join(p.read_text() for p in sorted(
            (Path(compiled['spec']) / 'Generated').glob('InductiveRelations_*.v')))
        import re
        constructors = re.findall(r"^\| ([A-Za-z_][A-Za-z0-9_']*_case_\d+) :", generated, re.M)
        proof = '''From Coq Require Import NArith String List.
From ALCoq Require Import Execution.
From P4Spec.Generated Require Import InductiveRelations.
Require Import Original.
Create HintDb source_eval.
#[local] Hint Extern 0 (_ = _) => reflexivity : source_eval.
#[local] Hint Resolve CONSTRUCTORS Original.precondition : source_eval.
#[local] Hint Extern 1 => progress (unfold Pre_paths in *) : source_eval.
Ltac head T := lazymatch T with | ?F ?X => head F | _ => T end.
Ltac invert R := match goal with H : ?T |- _ =>
 let h := head T in constr_eq h R; inversion H; clear H; subst end.
Theorem source_equivalent x :
 Original.predicate (Original.mkInput x) <->
 exists first second n final,
 Pre_eval x (Pre_paths tt) None {| next_fresh := 0 |}
  (Success (first, second, n)) final.
Proof.
 split.
 - intro H. inversion H; subst. do 4 eexists. eauto 30 with source_eval nocore.
 - intros (first & second & n & final & H).
   repeat first [invert Pre_eval | invert Pre_eval_path |
     invert Pre_path_1_after_call_1 | invert Pre_path_1_after_call_2 |
     invert Pre_path_1_after_call_3].
   all: eauto 30 with source_eval nocore.
Qed.
Print Assumptions source_equivalent.
'''.replace('CONSTRUCTORS', ' '.join(constructors))
        (directory / 'Equivalence.v').write_text(proof)
        for file in ['Original.v', 'Equivalence.v']:
            result = subprocess.run(['bash', str(ROOT / 'environment/env.sh'), 'coqc', '-q',
                '-Q', compiled['support'], 'ALCoq', '-Q', compiled['spec'], 'P4Spec', file],
                cwd=directory, capture_output=True, text=True, timeout=120)
            (directory / (file + '.log')).write_text(result.stdout + result.stderr)
            self.assertEqual(result.returncode, 0, str(directory) + '\n' + result.stdout + result.stderr)
        self.assertIn('Closed under the global context', result.stdout)
        self.assertNotIn('Axioms:', result.stdout)

    def test_multi_field_adt_input_is_derived_extracted_and_executed(self):
        directory = Path(tempfile.mkdtemp(dir=ROOT / '_opam-testing-theorems/checks',
                                         prefix='property-typed-generation-'))
        source = ROOT / 'scripts/tests/fixtures/property/bridge/typed_input.watsup'
        config = directory / 'Property.toml'
        config.write_text('precondition = "Pre"\ngoal = "Goal"\n')
        publication = rocq.translate_property(source, config, directory / 'spec')
        model, samples = self.derive(directory, source, config, publication)
        for sample in samples:
            if sample is not None:
                self.assertEqual(set(sample), {'t', 'n', 'i', 's', 'b'})
                self.assertEqual(debug(compile_debug(model), sample).status, 'passed')

    def test_condition_and_computed_return_use_temporary_relations(self):
        directory = Path(tempfile.mkdtemp(dir=ROOT / '_opam-testing-theorems/checks',
                                         prefix='property-computed-'))
        source = FIXTURES / 'computed.watsup'
        config = directory / 'Property.toml'
        config.write_text('precondition = "Pre"\ngoal = "Goal"\n')
        publication = rocq.translate_property(source, config, directory / 'spec')
        plan = rocq.publication_plan(publication)
        self.assertEqual(len(plan['calls']), 2)
        self.assertTrue(all(call['temporary'] for call in plan['calls']))
        # x = 7 is a narrow rejection condition. Keep the size and seed fixed,
        # but exercise enough attempts to observe accepted inputs reliably.
        model, samples = self.derive(directory, source, config, publication, size=16, count=256)
        for sample in samples:
            if sample is not None:
                self.assertEqual(sample['x']['value'], '7')
                self.assertEqual(debug(compile_debug(model), sample).status, 'failed')

    def test_negative_condition_derives_samples_with_closed_equivalence(self):
        directory = Path(tempfile.mkdtemp(dir=ROOT / '_opam-testing-theorems/checks',
                                         prefix='property-negative-generation-'))
        source = directory / 'Negative.watsup'
        source.write_text((ROOT / 'scripts/tests/fixtures/property/bridge/negation.watsup').read_text() + '''
relation Pre: |- nat hint(input %0)
rule Pre/main: |- x
  -- Zero:/ |- x
relation Goal: |- nat hint(input %0)
rule Goal/main: |- x
  -- Zero:/ |- x
''')
        config = directory / 'Property.toml'
        config.write_text('precondition = "Pre"\ngoal = "Goal"\n')
        publication = rocq.translate_property(source, config, directory / 'spec')
        plan = rocq.publication_plan(publication)
        self.assertEqual(len(plan['calls']), 1)
        self.assertTrue(plan['calls'][0]['temporary'])
        # Inverse scans also constrain generated state witnesses; retain the
        # fixed seed and size while allowing the same rejection budget.
        model, samples = self.derive(directory, source, config, publication, size=16, count=256)
        for sample in samples:
            if sample is not None:
                self.assertNotEqual(sample['x']['value'], '0')
                self.assertEqual(debug(compile_debug(model), sample).status, 'passed')

    def test_effectful_computed_return_keeps_fresh_state_with_equivalent_candidate(self):
        directory = Path(tempfile.mkdtemp(dir=ROOT / '_opam-testing-theorems/checks',
                                         prefix='property-return-fresh-'))
        source = directory / 'ComputedFresh.watsup'
        source.write_text((FIXTURES / 'temporary.watsup').read_text().replace(
            'rule Pre/main: x z a b', 'rule Pre/main: x z a $fresh_typeId()').replace(
            '  -- if b = $fresh_typeId()\n', ''))
        config = directory / 'Property.toml'
        config.write_text('precondition = "Pre"\ngoal = "Goal"\n')
        publication = rocq.translate_property(source, config, directory / 'spec', profile='p4')
        model, samples = self.derive(directory, source, config, publication, reformulate_fresh=True)
        for sample in samples:
            if sample is not None:
                result = debug(compile_debug(model), sample)
                self.assertEqual(result.status, 'failed')
                self.assertEqual([v['value'] for v in result.trace['pre_outputs'][1:]],
                                 ['FRESH__0', 'FRESH__1'])
                self.assertEqual(result.trace['fresh_id'], 2)

    def test_temporary_premises_are_translated_and_thread_fresh_with_equivalent_candidate(self):
        directory = tempfile.mkdtemp(dir=ROOT / '_opam-testing-theorems/checks',
                                     prefix='property-temporary-')
        directory = Path(directory)
        config = directory / 'Property.toml'
        config.write_text('precondition = "Pre"\ngoal = "Goal"\n')
        publication = rocq.translate_property(FIXTURES / 'temporary.watsup', config,
                                              directory / 'spec', profile='p4')
        plan = rocq.publication_plan(publication)
        self.assertEqual([f['name'] for f in plan['inputs']], ['x'])
        self.assertGreaterEqual(sum(c['temporary'] for c in plan['calls']), 3)
        original = rocq.render_original(FIXTURES / 'temporary.watsup', config,
                                         publication=publication)
        self.assertNotIn('Goal_eval', original)
        self.assertIn('Step_eval', original)
        self.assertNotIn('Inductive Step_eval', original)
        compiled = json.loads((publication / json.loads((publication / 'PassEvidence.json').read_text())['evidence_dir'] / 'Compilation.json').read_text())
        # A closed concrete witness checks both the temporary AL rules and
        # the state carried through their successive fresh calls.
        (directory / 'Original.v').write_text(original)
        (directory / 'Automation.v').write_text(automation(Path(compiled['spec'])))
        (directory / 'Check.v').write_text('''
From Coq Require Import String NArith.
From ALCoq Require Import Execution Values.
From P4Spec.Generated Require Import InductiveRelations.
Require Import Original Automation.
Open Scope string_scope.
Open Scope N_scope.
Example generated_pre : predicate (mkInput 0).
Proof. econstructor; replay. Qed.
Example source_pre : exists final,
  Pre_eval 0 (Pre_paths tt) None {| next_fresh := 0 |}
(Success (3, "FRESH__0", "FRESH__1")) final.
Proof. eexists; replay. Qed.
Theorem source_equivalent : forall x,
  predicate (mkInput x) <-> exists z a b final,
  Pre_eval x (Pre_paths tt) None {| next_fresh := 0 |} (Success (z,a,b)) final.
Proof.
  intro x; split; intro H.
  - do 4 eexists; replay.
  - econstructor; replay.
Qed.
Print Assumptions source_equivalent.
Print Assumptions generated_pre.
Print Assumptions source_pre.
''')
        for file in ('Original.v', 'Automation.v', 'Check.v'):
            result = subprocess.run(
                ['bash', str(ROOT / 'environment/env.sh'), 'coqc', '-q',
                 '-Q', compiled['support'], 'ALCoq',
                 '-Q', compiled['spec'], 'P4Spec', file], cwd=directory,
                capture_output=True, text=True, timeout=120)
            (directory / (file + '.log')).write_text(result.stdout + result.stderr)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(result.stdout.count('Closed under the global context'), 3)
        # Goal stays outside generator conditions; at size 4, z = x + 3
        # cannot reach its required value 999.
        model, samples = self.derive(directory, FIXTURES / 'temporary.watsup', config, publication,
                                    reformulate_fresh=True)
        for sample in samples:
            if sample is not None:
                self.assertEqual(debug(compile_debug(model), sample).status, 'failed')


if __name__ == '__main__':
    unittest.main()
