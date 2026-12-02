From Coq Require Import NArith.
From Coq Require Import Arith String.
From ALCoq Require Import Execution Values.
From FixtureSpec.Generated Require Import InductiveRelations Relations_0000.
From FixtureSpec Require Import DirectAutomation.
Open Scope string_scope.

Open Scope N_scope.

Lemma identity_direct n s o t :
  g_fixture_rel_Identity_execute n s o t <-> o = Success n /\ t = s.
Proof.
  split.
  - intro H. repeat (invert_generated; cbn in *; try discriminate); auto.
  - intros [-> ->]. direct_construct.
Qed.

Definition called_first : BranchId :=
  {| branch_name := "Called/first/first";
     branch_location := "@WORKSPACE@/translator/tests/inductive/simple.watsup:7.12-7.18" |}.
Definition called_second : BranchId :=
  {| branch_name := "Called/fallback/fallback";
     branch_location := "@WORKSPACE@/translator/tests/inductive/simple.watsup:9.12-9.21" |}.

(* Both normal rules succeed, including when their returned values are equal. *)
Lemma called_direct n s o t :
  g_fixture_rel_Called_execute n s o t <->
  o = Error (InternalErr (Nondeterminism called_first called_second)) /\ t = s.
Proof.
  split.
  - intro H. repeat invert_generated; auto.
  - intros [-> ->]. unfold called_first, called_second. direct_construct.
Qed.

Theorem overlapping_successes_exclude_success n value s t :
  ~ g_fixture_rel_Called_execute n s (Success value) t.
Proof.
  intro H. apply called_direct in H. destruct H as [H _]. discriminate H.
Qed.

Definition division_error : ExecutionError :=
  error_at "@WORKSPACE@/translator/tests/inductive/simple.watsup:12.16-12.24"
    (primitive_error (HostKind HostAssertion) "partial expression failed").

Lemma error_direct s o t :
  g_fixture_dec_error_execute s o t <-> o = Error division_error /\ t = s.
Proof.
  split.
  - intro H. repeat (invert_generated; cbn in *; try discriminate); auto.
  - intros [-> ->]. try unfold division_error. direct_construct.
Qed.

Theorem public_identity_uses_direct n : g_fixture_rel_Identity n n.
Proof.
  unfold g_fixture_rel_Identity. eexists. direct_construct.
Qed.

Lemma sink_direct s o t :
  g_fixture_dec_sink_execute s o t <-> o = Unmatch /\ t = s.
Proof.
  split.
  - intro H. repeat (invert_generated; cbn in *; try discriminate); auto.
  - intros [-> ->]. try unfold division_error. direct_construct.
Qed.

Lemma fallback_direct s o t :
  g_fixture_dec_fallback_execute s o t <-> o = Success 9 /\ t = s.
Proof.
  split.
  - intro H. repeat (invert_generated; cbn in *; try discriminate); auto.
  - intros [-> ->]. try unfold division_error. direct_construct.
Qed.

Lemma wraperror_direct s o t :
  g_fixture_dec_wraperror_execute s o t <-> o = Error division_error /\ t = s.
Proof.
  split.
  - intro H. repeat (invert_generated; cbn in *; try discriminate); auto.
  - intros [-> ->]. try unfold division_error. direct_construct.
Qed.

Lemma never_direct n s o t :
  g_fixture_rel_Never_execute n s o t <-> o = Unmatch /\ t = s.
Proof.
  split.
  - intro H. repeat (invert_generated; cbn in *; try discriminate); auto.
  - intros [-> ->]. try unfold division_error. direct_construct.
Qed.

Lemma negated_direct n s o t :
  g_fixture_rel_Negated_execute n s o t <-> o = Success tt /\ t = s.
Proof.
  split.
  - intro H. repeat (invert_generated; cbn in *; try discriminate); auto.
  - intros [-> ->]. try unfold division_error. direct_construct.
Qed.

(* An unbound external supplies no evidence for any outcome or final state. *)
Lemma arbitrary_direct s o t :
  g_fixture_dec_arbitrary_execute s o t <-> False.
Proof.
  split; [| contradiction].
  intro H. inversion H; subst;
    match goal with U : @UnboundExternal _ _ _ _ _ _ _ |- _ => inversion U end.
Qed.

Print Assumptions identity_direct.
Print Assumptions called_direct.
Print Assumptions overlapping_successes_exclude_success.
Print Assumptions error_direct.
Print Assumptions public_identity_uses_direct.
Print Assumptions sink_direct.
Print Assumptions fallback_direct.
Print Assumptions wraperror_direct.
Print Assumptions never_direct.
Print Assumptions negated_direct.
Print Assumptions arbitrary_direct.
