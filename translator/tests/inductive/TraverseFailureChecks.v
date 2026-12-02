From Coq Require Import NArith.
From Coq Require Import String List Arith.
From ALCoq Require Import Execution Values.
From ALCoq.Builtins Require Import P4.
From P4Spec.Generated Require Import InductiveRelations.
Import ListNotations.
From P4Spec Require Import DirectAutomation.
Open Scope string_scope.

Open Scope N_scope.

Definition state n : State := {| next_fresh := n |}.

Lemma first_step_succeeds :
  g_p4_dec_step_execute 0 (state 0) (Success 0) (state 1).
Proof.
  unfold state. direct_construct.
Qed.

Lemma second_step_unmatches :
  g_p4_dec_step_execute 1 (state 1) Unmatch (state 2).
Proof.
  unfold state. direct_construct.
Qed.

Lemma remaining_list_unmatches :
  g_p4_dec_each_x5f_step_traverse_1_at_1 [1; 2]
    (state 1) Unmatch (state 2).
Proof.
  unfold state. direct_construct.
Qed.

Lemma first_failure_stops_iteration :
  g_p4_dec_each_x5f_step_execute [0; 1; 2]
    (state 0) Unmatch (state 2).
Proof.
  unfold state. direct_construct.
Qed.

Print Assumptions first_failure_stops_iteration.

Theorem first_step_error_propagates x xs s err t :
  g_p4_dec_step_execute x s (Error err) t ->
  g_p4_dec_each_x5f_step_execute (x :: xs) s (Error err) t.
Proof.
  intros. direct_construct.
Qed.

Theorem successful_step_preserves_tail_error x xs s value middle err t :
  g_p4_dec_step_execute x s (Success value) middle ->
  g_p4_dec_each_x5f_step_traverse_1_at_1 xs middle (Error err) t ->
  g_p4_dec_each_x5f_step_execute (x :: xs) s (Error err) t.
Proof.
  intros. direct_construct.
Qed.

Theorem successful_step_preserves_tail_unmatch x xs s value middle t :
  g_p4_dec_step_execute x s (Success value) middle ->
  g_p4_dec_each_x5f_step_traverse_1_at_1 xs middle Unmatch t ->
  g_p4_dec_each_x5f_step_execute (x :: xs) s Unmatch t.
Proof.
  intros. direct_construct.
Qed.

Print Assumptions first_step_error_propagates.
Print Assumptions successful_step_preserves_tail_error.
Print Assumptions successful_step_preserves_tail_unmatch.

Definition step_result n s : Outcome N :=
  if andb
      (equal_value text_ops "FRESH__0"
        (String.append "FRESH__" (print_nat (next_fresh s))))
      (equal_value nat_ops n 0%N)
  then Success n else Unmatch.


Lemma step_direct n s o t :
  g_p4_dec_step_execute n s o t <->
  o = step_result n s /\ t = state (S (next_fresh s)).
Proof.
  destruct s as [counter]. split.
  - intro H. repeat invert_generated;
      unfold g_p4_dec_fresh_x5f_typeId_fresh_text in *;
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
  g_p4_dec_each_x5f_step_execute xs s o t <->
  g_p4_dec_each_x5f_step_traverse_1_at_1 xs s o t.
Proof.
  split.
  - intro H. repeat first [
      invert_relation g_p4_dec_each_x5f_step_execute
      | invert_relation g_p4_dec_each_x5f_step_scan
      | invert_relation g_p4_dec_each_x5f_step_branch ]; assumption.
  - intro H. destruct o; direct_construct.
Qed.

Print Assumptions step_direct.
Print Assumptions each_direct.
