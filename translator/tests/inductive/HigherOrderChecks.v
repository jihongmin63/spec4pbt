From Coq Require Import NArith.
From Coq Require Import Arith List String.
Import ListNotations.
From ALCoq Require Import Execution Values.
From FixtureSpec.Generated Require Import References InductiveRelations.
From FixtureSpec Require Import DirectAutomation.

Open Scope N_scope.
Set Universe Polymorphism.

Lemma identity_direct n s o t :
  identity_eval n (identity_paths tt) None s o t <-> o = Success n /\ t = s.
Proof.
  split.
  - intro H. repeat invert_generated; auto.
  - intros [-> ->]. direct_construct.
Qed.

Lemma apply_source A B (reference : FunctionRef A B) input s o t :
  Apply A B reference input s o t ->
  match reference in FunctionRef X Y return X -> FreshState -> EvalResult Y -> FreshState -> Prop with
  | Ref_identity => fun input => identity_eval input (identity_paths tt) None
  end input s o t.
Proof. intro H. induction H. assumption. Qed.

Lemma apply_reference_direct n s o t :
  Apply N N Ref_identity n s o t <->
  o = Success n /\ t = s.
Proof.
  split.
  - intro H. apply apply_source, identity_direct in H. exact H.
  - intros [-> ->]. direct_construct.
Qed.

Lemma after_identity (A : Type) (ops : ValueOps A)
    before state after final :
  apply_path_1_after_call_1 A ops before state after final ->
  after = before /\ final = state.
Proof. intro H. induction H; auto. Qed.

(* Induction over the polymorphic relation keeps its type indices aligned;
   plain inversion would leave heterogeneous equalities between Type indices. *)
Lemma apply_branch_step (A : Type) (ops : ValueOps A)
    (reference : FunctionRef A A) input branch s o t :
  apply_eval_path A ops reference input branch s o t ->
  Apply A A reference input s o t.
Proof.
  intro H. induction H.
  match goal with K : apply_path_1_after_call_1 _ _ _ _ _ _ |- _ =>
    apply after_identity in K; destruct K as [E T]; subst end.
  assumption.
Qed.

Lemma apply_selection_step (A : Type) (ops : ValueOps A)
    (reference : FunctionRef A A) input branches saved s o t :
  apply_eval A ops reference input branches saved s o t ->
  match branches with
  | [] => o = match saved with Some (_, value) => Success value | None => Unmatch end /\ t = s
  | [_] => saved = None -> Apply A A reference input s o t
  | _ => True
  end.
Proof.
  intro H. induction H; simpl; auto.
  - destruct remaining_paths as [|b rest]; simpl in *; auto.
    intro E. subst. destruct IHapply_eval as [E T]; subst.
    now apply apply_branch_step in H.
  - destruct remaining_paths as [|b rest]; simpl; auto.
    intro E. now apply apply_branch_step in H.
  - destruct remaining_paths as [|b rest]; simpl in *; auto.
    intro E. destruct IHapply_eval as [E' T]; subst.
    now apply apply_branch_step in H.
  - destruct remaining_paths; simpl; auto; discriminate.
Qed.

Lemma apply_step (A : Type) (ops : ValueOps A)
    (reference : FunctionRef A A) input s o t :
  apply_eval A ops reference input (apply_paths tt) None s o t ->
  exists result middle,
    Apply A A reference input s result middle /\
    apply_path_1_after_call_1 A ops result middle o t.
Proof.
  intro H. apply apply_selection_step in H. specialize (H eq_refl).
  exists o, t. split; [exact H|]. destruct o; direct_construct.
Qed.

Lemma apply_direct n s o t :
  apply_eval N nat_ops Ref_identity n (apply_paths tt) None s o t <->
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
  call_identity_eval n (call_identity_paths tt) None s o t <->
  o = Success n /\ t = s.
Proof.
  split.
  - intro H. repeat first [
      match goal with C : apply_eval _ _ _ _ (apply_paths tt) None _ _ _ |- _ =>
        apply apply_direct in C; destruct C as [E T]; subst end
      | invert_generated ]; auto.
  - intros [-> ->]. direct_construct.
Qed.

Lemma polymorphic_branch (A : Type) (ops : ValueOps A) value branch s o t :
  poly_identity_eval_path A ops value branch s o t ->
  o = Success value /\ t = s.
Proof. intro H. induction H; auto. Qed.

Lemma polymorphic_selection (A : Type) (ops : ValueOps A) value branches saved s o t :
  poly_identity_eval A ops value branches saved s o t ->
  match branches with
  | [] => o = match saved with Some (_, v) => Success v | None => Unmatch end /\ t = s
  | [_] => saved = None -> o = Success value /\ t = s
  | _ => True
  end.
Proof.
  intro H. induction H; simpl; auto.
  - apply polymorphic_branch in H. destruct H as [E T]. discriminate.
  - apply polymorphic_branch in H. destruct H as [E T]. discriminate.
  - destruct remaining_paths as [|b rest]; simpl in *; auto.
    intro E. apply polymorphic_branch in H. destruct H as [E' T].
    destruct IHpoly_identity_eval as [E'' T']. subst.
    inversion E'; auto.
  - destruct remaining_paths; simpl; auto; discriminate.
Qed.

Lemma polymorphic_direct (A : Type) (ops : ValueOps A) (value : A) s o t :
  poly_identity_eval A ops value (poly_identity_paths tt) None s o t <->
  o = Success value /\ t = s.
Proof.
  split.
  - intro H. apply polymorphic_selection in H. exact (H eq_refl).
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
  poly_identity_eval Type type_capabilities N (poly_identity_paths tt) None s (@Success Type N) s.
Proof. apply polymorphic_direct. split; reflexivity. Qed.
Print Assumptions polymorphic_execution_above_set.
