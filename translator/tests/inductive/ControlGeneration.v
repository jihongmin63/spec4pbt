From QuickChick Require Import QuickChick.
From Coq Require Import NArith List.
From ALCoq Require Import Execution.
From FixtureSpec.Generated Require Import InductiveRelations.
Import QcDefaultNotation.

(* Exact public start indices, with mutually recursive callees in left_eval. *)
Inductive predicate : N -> Prop :=
| accepted : forall n value paths final,
    left_paths tt = paths ->
    left_eval n paths None {| next_fresh := 0 |} (Success value) final ->
    predicate n.
Theorem generator_factory : forall n, predicate n -> true = true.
Proof. quickchick 2. intros; reflexivity. Qed.
Print Assumptions generator_factory.
