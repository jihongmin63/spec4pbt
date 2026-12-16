"""Fresh property publications for execution API regression tests.

The checked-in demo and its fixed Original/candidate sources remain unchanged.
"""
from pathlib import Path
import tempfile

from scripts.property.prepare import prepare_property
from scripts.property import rocq

ROOT = Path(__file__).resolve().parents[2]


def prepare_demo():
    directory = Path(tempfile.mkdtemp(prefix='property-v2-demo.',
                                     dir=ROOT / '_opam-testing-theorems/checks'))
    spec = directory / 'Specification.watsup'
    spec.write_text((ROOT / 'specification/property_replay_demo/source/Property.watsup').read_text())
    manifest = directory / 'Specification.toml'
    manifest.write_text('id="v2_demo"\nprofile="fixture"\nsources=["Specification.watsup"]\n')
    prop = directory / 'property'
    prop.mkdir()
    (prop / 'Property.spectec').write_text(
        'property [v2_demo]:\n  (x : nat)\n  c = $(x + 4)\n'
        '  -- External: x b\n  -- B: b c\n')
    prepared = prepare_property(prop, manifest)
    candidate = prop / 'candidates/v002'
    candidate.mkdir()
    helper = candidate / 'Helper.watsup'
    helper.write_text('var n : nat\nrelation Helper: nat nat hint(input %0)\n'
                      'rule Helper/main: n n\nrelation Goal: GOAL nat nat hint(input %0 %1)\n'
                      'rule Goal/main: GOAL n n\n')
    config = candidate / 'Property.toml'
    config.write_text('precondition="Helper"\ngoal="Goal"\n')
    rocq.translate_property(helper, config, prepared.publication / 'candidates/v002',
                            profile='candidate_v002')
    plan = rocq.publication_plan(prepared.publication)
    projection = 'input_' + plan['inputs'][0]['coq_name']
    header = ('Require Import Property.Original Property.candidates.v001.Candidate.\n'
              'From Coq Require Import NArith List.\n'
              'From ALCoq Require Import Execution.\n'
              'From FixtureSpec.Generated Require Import InductiveRelations.\n'
              'From CandidateV002Spec.Generated Require Import InductiveRelations.\n')
    (candidate / 'Candidate.v').write_text(header + f'''Inductive predicate : Original.Input -> Prop :=
| step : forall (input : Original.Input) (output : N) (final : FreshState) (paths : list PathId),
    Property.candidates.v001.Candidate.predicate input ->
    Helper_paths tt = paths ->
    Helper_eval (Original.{projection} input) paths None
      {{| next_fresh := 0 |}} (Success output) final ->
    predicate input.
''')
    (candidate / 'Equivalence.v').write_text(header + '''Require Property.candidates.v002.Candidate.
#[local] Hint Constructors Helper_eval Helper_eval_path : helper.
#[local] Hint Extern 0 (_ = _) => reflexivity : helper.
Theorem equivalent : forall input,
 Property.candidates.v001.Candidate.predicate input <->
 Property.candidates.v002.Candidate.predicate input.
Proof.
 intro input; split; intro H.
 - econstructor; [exact H | reflexivity |].
   unfold Helper_paths. eauto 8 with helper nocore.
 - inversion H; subst; assumption.
Qed.
''')
    return prop
