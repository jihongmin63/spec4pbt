From Coq Require Import NArith.
From Coq Require Import Arith List String.
Import ListNotations.
From ALCoq Require Import Execution Values.
From FixtureSpec.Generated Require Import References InductiveRelations.
From FixtureSpec Require Import DirectAutomation.

Open Scope N_scope.
Set Universe Polymorphism.

Lemma identity_direct n s o t :
  g_fixture_dec_identity_execute n s o t <-> o = Success n /\ t = s.
Proof.
  split.
  - intro H. repeat invert_generated; auto.
  - intros [-> ->]. direct_construct.
Qed.

Lemma apply_source A B (reference : FunctionRef A B) input s o t :
  R_apply A B reference input s o t ->
  match reference in FunctionRef X Y return X -> State -> Outcome Y -> State -> Prop with
  | Ref_g_fixture_dec_identity => g_fixture_dec_identity_execute
  end input s o t.
Proof. intro H. induction H. assumption. Qed.

Lemma apply_reference_direct n s o t :
  R_apply N N Ref_g_fixture_dec_identity n s o t <->
  o = Success n /\ t = s.
Proof.
  split.
  - intro H. apply apply_source, identity_direct in H. exact H.
  - intros [-> ->]. direct_construct.
Qed.

Lemma after_identity (A : Type) (ops : ValueOps A)
    before state after final :
  g_fixture_dec_apply_after_call_1_at_1 A ops before state after final ->
  after = before /\ final = state.
Proof. intro H. induction H; auto. Qed.

(* Induction over the polymorphic relation keeps its type indices aligned;
   plain inversion would leave heterogeneous equalities between Type indices. *)
Lemma apply_branch_step (A : Type) (ops : ValueOps A)
    (reference : FunctionRef A A) input branch s o t :
  g_fixture_dec_apply_branch A ops reference input branch s o t ->
  R_apply A A reference input s o t.
Proof.
  intro H. induction H.
  match goal with K : g_fixture_dec_apply_after_call_1_at_1 _ _ _ _ _ _ |- _ =>
    apply after_identity in K; destruct K as [E T]; subst end.
  assumption.
Qed.

Lemma apply_scan_step (A : Type) (ops : ValueOps A)
    (reference : FunctionRef A A) input branches saved s o t :
  g_fixture_dec_apply_scan A ops reference input branches saved s o t ->
  match branches with
  | [] => o = match saved with Some (_, value) => Success value | None => Unmatch end /\ t = s
  | [_] => saved = None -> R_apply A A reference input s o t
  | _ => True
  end.
Proof.
  intro H. induction H; simpl; auto.
  - destruct scan_rest as [|b rest]; simpl in *; auto.
    intro E. subst. destruct IHg_fixture_dec_apply_scan as [E T]; subst.
    now apply apply_branch_step in H.
  - destruct scan_rest as [|b rest]; simpl; auto.
    intro E. now apply apply_branch_step in H.
  - destruct scan_rest as [|b rest]; simpl in *; auto.
    intro E. destruct IHg_fixture_dec_apply_scan as [E' T]; subst.
    now apply apply_branch_step in H.
  - destruct scan_rest; simpl; auto; discriminate.
Qed.

Lemma apply_step (A : Type) (ops : ValueOps A)
    (reference : FunctionRef A A) input s o t :
  g_fixture_dec_apply_execute A ops reference input s o t ->
  exists result middle,
    R_apply A A reference input s result middle /\
    g_fixture_dec_apply_after_call_1_at_1 A ops result middle o t.
Proof.
  intro H. induction H; subst.
  match goal with C : g_fixture_dec_apply_scan _ _ _ _ _ _ _ _ _ |- _ =>
    apply apply_scan_step in C; specialize (C eq_refl) end.
  exists scan_outcome, scan_final. split; [assumption |].
  destruct scan_outcome; direct_construct.
Qed.

Lemma apply_direct n s o t :
  g_fixture_dec_apply_execute N nat_ops Ref_g_fixture_dec_identity n s o t <->
  o = Success n /\ t = s.
Proof.
  split.
  - intro H. apply apply_step in H.
    destruct H as [result [middle [C K]]].
    apply apply_reference_direct in C. destruct C as [E T].
    apply after_identity in K. destruct K as [E' T']. subst. auto.
  - intros [-> ->]. direct_construct.
Qed.

Lemma call_direct n s o t :
  g_fixture_dec_call_x5f_identity_execute n s o t <->
  o = Success n /\ t = s.
Proof.
  split.
  - intro H. repeat first [
      match goal with C : g_fixture_dec_apply_execute _ _ _ _ _ _ _ |- _ =>
        apply apply_direct in C; destruct C as [E T]; subst end
      | invert_generated ]; auto.
  - intros [-> ->]. direct_construct.
Qed.

Lemma polymorphic_branch (A : Type) (ops : ValueOps A) value branch s o t :
  g_fixture_dec_poly_x5f_identity_branch A ops value branch s o t ->
  o = Success value /\ t = s.
Proof. intro H. induction H; auto. Qed.

Lemma polymorphic_scan (A : Type) (ops : ValueOps A) value branches saved s o t :
  g_fixture_dec_poly_x5f_identity_scan A ops value branches saved s o t ->
  match branches with
  | [] => o = match saved with Some (_, v) => Success v | None => Unmatch end /\ t = s
  | [_] => saved = None -> o = Success value /\ t = s
  | _ => True
  end.
Proof.
  intro H. induction H; simpl; auto.
  - apply polymorphic_branch in H. destruct H as [E T]. discriminate.
  - apply polymorphic_branch in H. destruct H as [E T]. discriminate.
  - destruct scan_rest as [|b rest]; simpl in *; auto.
    intro E. apply polymorphic_branch in H. destruct H as [E' T].
    destruct IHg_fixture_dec_poly_x5f_identity_scan as [E'' T']. subst.
    inversion E'; auto.
  - destruct scan_rest; simpl; auto; discriminate.
Qed.

Lemma polymorphic_direct (A : Type) (ops : ValueOps A) (value : A) s o t :
  g_fixture_dec_poly_x5f_identity_execute A ops value s o t <->
  o = Success value /\ t = s.
Proof.
  split.
  - intro H. induction H; subst.
    match goal with C : g_fixture_dec_poly_x5f_identity_scan _ _ _ _ _ _ _ _ |- _ =>
      apply polymorphic_scan in C; exact (C eq_refl) end.
  - intros [-> ->]. direct_construct.
Qed.

Print Assumptions apply_reference_direct.
Print Assumptions apply_direct.
Print Assumptions call_direct.
Print Assumptions polymorphic_direct.
Print Assumptions apply_source.
Print Assumptions after_identity.
Print Assumptions apply_step.

Definition type_capabilities : ValueOps Type :=
  {| equal_value := fun _ _ => true; compare_value := fun _ _ => Eq;
     print_value := fun _ _ => "type"%string; unparse_value := fun _ => Some "type"%string |}.
Example polymorphic_execution_above_set s :
  g_fixture_dec_poly_x5f_identity_execute Type type_capabilities N s (@Success Type N) s.
Proof. apply polymorphic_direct. split; reflexivity. Qed.
Print Assumptions polymorphic_execution_above_set.
