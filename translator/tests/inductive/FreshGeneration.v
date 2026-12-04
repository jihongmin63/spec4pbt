From Coq Require Import NArith.
From QuickChick Require Import QuickChick.
From Coq Require Import String Ascii.
From ALCoq Require Import Execution.
From P4Spec.Generated Require Import InductiveRelations.
Import QcDefaultNotation.
Require Extraction.
Derive Arbitrary for ascii.
Derive Arbitrary for string.

Open Scope N_scope.

Record Input := mkInput { input_n : N }.
#[global] Instance showInput : Show Input :=
  {| show := fun i => show (input_n i) |}.

Inductive predicate : Input -> Prop :=
| two_fresh : forall (n : N) (first second : string) (middle final : FreshState) (first_paths second_paths : list PathId),
    fresh_typeId_paths tt = first_paths ->
    fresh_typeId_eval first_paths None {| next_fresh := 0 |}
      (Success first) middle ->
    fresh_typeId_paths tt = second_paths ->
    fresh_typeId_eval second_paths None middle (Success second) final ->
    predicate (mkInput n).

Definition encode_input (i : Input) : N := input_n i.
Theorem generator_factory : forall x : Input, predicate x -> true = true.
Proof.
  quickchick 2.
  Extraction "fresh_generator.ml" GenSizedSuchThat_predicate_O encode_input.
  intros; reflexivity.
Qed.
Print Assumptions generator_factory.
