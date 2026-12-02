From Coq Require Import NArith.
From Coq Require Import Arith ZArith Lia String.
From ALCoq Require Import Execution Values.
From FixtureSpec.Generated Require Import Casts References InductiveRelations Relations_0000.
From FixtureSpec Require Import DirectAutomation.
Open Scope string_scope.

Open Scope N_scope.
Set Universe Polymorphism.

Definition division_error : ExecutionError :=
  error_at "@WORKSPACE@/translator/tests/inductive/control.watsup:4.16-4.24"
    (primitive_error (HostKind HostAssertion) "partial expression failed").

Lemma error_direct s o t :
  g_fixture_dec_error_execute s o t <-> o = Error division_error /\ t = s.
Proof.
  split.
  - intro H. repeat (invert_generated; cbn in *; try discriminate); auto.
  - intros [-> ->]. try unfold division_error. direct_construct.
Qed.

Lemma always_direct n s o t :
  g_fixture_rel_Always_execute n s o t <-> o = Success tt /\ t = s.
Proof.
  split.
  - intro H. repeat (invert_generated; cbn in *; try discriminate); auto.
  - intros [-> ->]. try unfold division_error. direct_construct.
Qed.

(* A negated judgment that succeeds makes its rule unmatch. *)
Theorem negated_success_unmatches n s o t :
  g_fixture_rel_Refuted_execute n s o t <-> o = Unmatch /\ t = s.
Proof.
  split.
  - intro H. repeat (invert_generated; cbn in *; try discriminate); auto.
  - intros [-> ->]. try unfold division_error. direct_construct.
Qed.

Lemma faulty_direct n s o t :
  g_fixture_rel_Faulty_execute n s o t <-> o = Error division_error /\ t = s.
Proof.
  split.
  - intro H. repeat (invert_generated; cbn in *; try discriminate); auto.
  - intros [-> ->]. try unfold division_error. direct_construct.
Qed.

(* An error inside a negated judgment propagates and blocks the later rule. *)
Theorem negated_error_propagates n s o t :
  g_fixture_rel_Shielded_execute n s o t <-> o = Error division_error /\ t = s.
Proof.
  split.
  - intro H. repeat (invert_generated; cbn in *; try discriminate); auto.
  - intros [-> ->]. try unfold division_error. direct_construct.
Qed.

Definition left_value n : N := if N.even n then 10 else 20.
Definition right_value n : N := if N.even n then 20 else 10.

Lemma left_value_succ n : left_value (N.succ n) = right_value n.
Proof.
  unfold left_value, right_value. rewrite N.even_succ, <- N.negb_even.
  now destruct (N.even n).
Qed.

Lemma right_value_succ n : right_value (N.succ n) = left_value n.
Proof.
  unfold left_value, right_value. rewrite N.even_succ, <- N.negb_even.
  now destruct (N.even n).
Qed.

Lemma predecessor_cast n :
  g_fixture_cast_0 (Z.sub (Z.of_N (N.succ n)) (Z.of_N 1)) = Some n.
Proof.
  unfold g_fixture_cast_0.
  replace (Z.sub (Z.of_N (N.succ n)) (Z.of_N 1)) with (Z.of_N n) by (rewrite N2Z.inj_succ; lia).
  rewrite (proj2 (Z.leb_le 0 (Z.of_N n)) (N2Z.is_nonneg n)).
  now rewrite N2Z.id.
Qed.

#[local] Hint Extern 0 (_ = _) => rewrite predecessor_cast; reflexivity : direct.

Lemma successor_nonzero n : equal_value nat_ops (N.succ n) 0%N = false.
Proof. apply N.eqb_neq. apply N.succ_0_discr. Qed.
#[local] Hint Extern 0 (_ = _) => rewrite successor_nonzero; reflexivity : direct.

(* Discharge clauses whose guards are false for a successor input. *)
Ltac successor_guards :=
  rewrite ?successor_nonzero in *;
  repeat match goal with
  | H : context [g_fixture_cast_0 (Z.sub (Z.of_N (N.succ ?k)) (Z.of_N 1))] |- _ =>
      rewrite (predecessor_cast k) in H
  end;
  repeat match goal with
  | H : Some _ = Some _ |- _ => injection H as H; subst
  end;
  try match goal with
  | H : _ = _ |- _ => solve [cbn in H; discriminate H]
  end.

(* Mutually recursive calls alternate between the two functions. *)
Theorem mutual_calls_alternate n :
  (forall s o t, g_fixture_dec_left_execute n s o t <->
     o = Success (left_value n) /\ t = s) /\
  (forall s o t, g_fixture_dec_right_execute n s o t <->
     o = Success (right_value n) /\ t = s).
Proof.
  induction n as [|n [IHleft IHright]] using N.peano_ind.
  - split; intros s o t; split.
    all: try solve [intro H; repeat (invert_generated; cbn in *; try discriminate); auto].
    all: intros [-> ->]; unfold left_value, right_value; direct_construct.
  - split; intros s o t; split.
    all: try solve [intro H;
      repeat first [
        progress successor_guards
        | match goal with H : g_fixture_dec_left_execute _ _ _ _ |- _ =>
            apply IHleft in H; destruct H as [E T]; subst end
        | match goal with H : g_fixture_dec_right_execute _ _ _ _ |- _ =>
            apply IHright in H; destruct H as [E T]; subst end
        | invert_generated ];
      rewrite ?left_value_succ, ?right_value_succ; auto].
    all: intros [-> ->]; rewrite ?left_value_succ, ?right_value_succ.
    all: assert (L : forall s, g_fixture_dec_left_execute n s (Success (left_value n)) s)
      by (intro; apply IHleft; auto).
    all: assert (R : forall s, g_fixture_dec_right_execute n s (Success (right_value n)) s)
      by (intro; apply IHright; auto).
    all: eauto 14 using predecessor_cast with direct nocore.
Qed.

Lemma apply_source A B (reference : FunctionRef A B) input s o t :
  R_apply A B reference input s o t ->
  match reference in FunctionRef X Y return X -> State -> Outcome Y -> State -> Prop with
  | Ref_g_fixture_dec_left => g_fixture_dec_left_execute
  end input s o t.
Proof. intro H. induction H. assumption. Qed.

(* A function reference reaches the mutually recursive group. *)
Theorem callback_reaches_mutual_group n s o t :
  g_fixture_dec_through_x5f_left_execute n s o t <->
  o = Success (left_value n) /\ t = s.
Proof.
  destruct (mutual_calls_alternate n) as [Hleft _].
  split.
  - intro H. repeat first [
      match goal with C : R_apply _ _ _ _ _ _ _ |- _ =>
        apply apply_source, Hleft in C; destruct C as [E T]; subst end
      | invert_relation g_fixture_dec_through_x5f_left_execute
      | invert_relation g_fixture_dec_through_x5f_left_scan
      | invert_relation g_fixture_dec_through_x5f_left_branch
      | invert_relation g_fixture_dec_through_x5f_left_after_call_1_at_1
      | invert_relation g_fixture_dec_apply_x5f_nat_execute
      | invert_relation g_fixture_dec_apply_x5f_nat_scan
      | invert_relation g_fixture_dec_apply_x5f_nat_branch
      | invert_relation g_fixture_dec_apply_x5f_nat_after_call_1_at_1 ]; auto.
  - intros [-> ->]. assert (L : g_fixture_dec_left_execute n s (Success (left_value n)) s)
      by (apply Hleft; auto). direct_construct.
Qed.

Example mutual_recursion : g_fixture_dec_left 2 10.
Proof.
  exists {| next_fresh := 0 |}.
  apply (proj1 (mutual_calls_alternate 2)). split; reflexivity.
Qed.

Example callback_through_mutual_group : g_fixture_dec_through_x5f_left 1 20.
Proof.
  exists {| next_fresh := 0 |}.
  apply callback_reaches_mutual_group. split; reflexivity.
Qed.

Print Assumptions negated_success_unmatches.
Print Assumptions negated_error_propagates.
Print Assumptions mutual_calls_alternate.
Print Assumptions callback_reaches_mutual_group.
Print Assumptions mutual_recursion.
Print Assumptions callback_through_mutual_group.
