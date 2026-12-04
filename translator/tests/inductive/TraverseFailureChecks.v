From Coq Require Import NArith.
From Coq Require Import String List Arith.
From ALCoq Require Import Execution Values.
From ALCoq.Builtins Require Import P4.
From P4Spec.Generated Require Import InductiveRelations.
Import ListNotations.
From P4Spec Require Import DirectAutomation.
Open Scope string_scope.

Open Scope N_scope.

Definition state n : FreshState := {| next_fresh := n |}.

Lemma first_step_succeeds :
  step_eval 0 (step_paths tt) None (state 0) (Success 0) (state 1).
Proof.
  unfold state. direct_construct.
Qed.

Lemma second_step_unmatches :
  step_eval 1 (step_paths tt) None (state 1) Unmatch (state 2).
Proof.
  unfold state. direct_construct.
Qed.

Lemma remaining_list_unmatches :
  each_step_path_1_iteration_1 [1; 2]
    (state 1) Unmatch (state 2).
Proof.
  unfold state. direct_construct.
Qed.

Lemma first_failure_stops_iteration :
  each_step_eval [0; 1; 2] (each_step_paths tt) None
    (state 0) Unmatch (state 2).
Proof.
  unfold state. direct_construct.
Qed.

Print Assumptions first_failure_stops_iteration.

Theorem first_step_error_propagates x xs s err t :
  step_eval x (step_paths tt) None s (Error err) t ->
  each_step_eval (x :: xs) (each_step_paths tt) None s (Error err) t.
Proof.
  intros. direct_construct.
Qed.

Theorem successful_step_preserves_tail_error x xs s value middle err t :
  step_eval x (step_paths tt) None s (Success value) middle ->
  each_step_path_1_iteration_1 xs middle (Error err) t ->
  each_step_eval (x :: xs) (each_step_paths tt) None s (Error err) t.
Proof.
  intros. direct_construct.
Qed.

Theorem successful_step_preserves_tail_unmatch x xs s value middle t :
  step_eval x (step_paths tt) None s (Success value) middle ->
  each_step_path_1_iteration_1 xs middle Unmatch t ->
  each_step_eval (x :: xs) (each_step_paths tt) None s Unmatch t.
Proof.
  intros. direct_construct.
Qed.

Print Assumptions first_step_error_propagates.
Print Assumptions successful_step_preserves_tail_error.
Print Assumptions successful_step_preserves_tail_unmatch.

Definition step_result n s : EvalResult N :=
  if andb
      (equal_value text_ops "FRESH__0"
        (String.append "FRESH__" (print_nat (next_fresh s))))
      (equal_value nat_ops n 0%N)
  then Success n else Unmatch.


Lemma step_direct n s o t :
  step_eval n (step_paths tt) None s o t <->
  o = step_result n s /\ t = state (S (next_fresh s)).
Proof.
  destruct s as [counter]. split.
  - intro H. repeat invert_generated;
      unfold fresh_typeId_fresh_text in *;
      unfold step_result; cbn [String.append next_fresh] in *;
      repeat match goal with
      | E : equal_value _ _ _ = _ |- _ => rewrite E
      end;
      cbn [andb]; split; reflexivity.
  - intros [-> ->]. unfold step_result. cbn [next_fresh].
    destruct (equal_value text_ops "FRESH__0"
      (String.append "FRESH__" (print_nat counter))) eqn:Etext;
      destruct (equal_value nat_ops n 0%N) eqn:Enum;
      cbn [andb].
    all: unfold state; eauto 24 with direct nocore.

Qed.


Lemma each_direct xs s o t :
  each_step_eval xs (each_step_paths tt) None s o t <->
  each_step_path_1_iteration_1 xs s o t.
Proof.
  split.
  - intro H. repeat first [
      invert_relation each_step_eval
      | invert_relation each_step_eval
      | invert_relation each_step_eval_path ]; assumption.
  - intro H. destruct o; direct_construct.
Qed.

Print Assumptions step_direct.
Print Assumptions each_direct.
