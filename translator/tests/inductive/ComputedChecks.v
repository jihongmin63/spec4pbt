From Coq Require Import NArith.
From Coq Require Import Arith.
From ALCoq Require Import Execution Values.
From FixtureSpec.Generated Require Import InductiveRelations.
From FixtureSpec Require Import DirectAutomation.

(* The constructor form emitted before computation closure conversion. This
   comparison quantifies over every input, outcome and initial/final state. *)
Open Scope N_scope.

Inductive before_normalization : N -> FreshState -> EvalResult N -> FreshState -> Prop :=
| before_success : forall n s,
    equal_value nat_ops n 7 = true ->
    before_normalization n s (Success (N.succ n)) s
| before_unmatch : forall n s,
    equal_value nat_ops n 7 = false ->
    before_normalization n s Unmatch s.

Theorem computation_normalization_equivalent n s o t :
  Pre_eval n (Pre_paths tt) None s o t <-> before_normalization n s o t.
Proof.
  split.
  - intro H. repeat invert_generated; [apply before_unmatch | apply before_success]; assumption.
  - intro H. inversion H; subst; direct_construct.
Qed.
Print Assumptions computation_normalization_equivalent.
