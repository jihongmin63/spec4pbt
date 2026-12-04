From Coq Require Import NArith.
From Coq Require Import Arith String.
From ALCoq Require Import Execution Values.
From FixtureSpec.Generated Require Import InductiveRelations Relations_0000.
From FixtureSpec Require Import DirectAutomation.
Open Scope string_scope.

Open Scope N_scope.

Lemma identity_direct n s o t :
  Identity_eval n (Identity_paths tt) None s o t <-> o = Success n /\ t = s.
Proof.
  split.
  - intro H. repeat (invert_generated; cbn in *; try discriminate); auto.
  - intros [-> ->]. direct_construct.
Qed.

Definition called_first : PathId :=
  {| path_name := "Called/first/first";
     path_location := "@WORKSPACE@/translator/tests/inductive/simple.watsup:7.12-7.18" |}.
Definition called_second : PathId :=
  {| path_name := "Called/fallback/fallback";
     path_location := "@WORKSPACE@/translator/tests/inductive/simple.watsup:9.12-9.21" |}.

(* Both normal rules succeed, including when their returned values are equal. *)
Lemma called_direct n s o t :
  Called_eval n (Called_paths tt) None s o t <->
  o = Error (InternalErr (Nondeterminism called_first called_second)) /\ t = s.
Proof.
  split.
  - intro H. repeat invert_generated; auto.
  - intros [-> ->]. unfold called_first, called_second. direct_construct.
Qed.

Theorem overlapping_successes_exclude_success n value s t :
  ~ Called_eval n (Called_paths tt) None s (Success value) t.
Proof.
  intro H. apply called_direct in H. destruct H as [H _]. discriminate H.
Qed.

Definition division_error : ExecutionError :=
  error_at "@WORKSPACE@/translator/tests/inductive/simple.watsup:12.16-12.24"
    (primitive_error (HostKind HostAssertion) "partial expression failed").

Lemma error_direct s o t :
  error_eval (error_paths tt) None s o t <-> o = Error division_error /\ t = s.
Proof.
  split.
  - intro H. repeat (invert_generated; cbn in *; try discriminate); auto.
  - intros [-> ->]. try unfold division_error. direct_construct.
Qed.

Theorem public_identity_uses_direct n : Identity n n.
Proof.
  unfold Identity. eexists. direct_construct.
Qed.

Lemma sink_direct s o t :
  sink_eval (sink_paths tt) None s o t <-> o = Unmatch /\ t = s.
Proof.
  split.
  - intro H. repeat (invert_generated; cbn in *; try discriminate); auto.
  - intros [-> ->]. try unfold division_error. direct_construct.
Qed.

Lemma fallback_direct s o t :
  fallback_eval (fallback_paths tt) None s o t <-> o = Success 9 /\ t = s.
Proof.
  split.
  - intro H. repeat (invert_generated; cbn in *; try discriminate); auto.
  - intros [-> ->]. try unfold division_error. direct_construct.
Qed.

Lemma wraperror_direct s o t :
  wraperror_eval (wraperror_paths tt) None s o t <-> o = Error division_error /\ t = s.
Proof.
  split.
  - intro H. repeat (invert_generated; cbn in *; try discriminate); auto.
  - intros [-> ->]. try unfold division_error. direct_construct.
Qed.

Lemma never_direct n s o t :
  Never_eval n (Never_paths tt) None s o t <-> o = Unmatch /\ t = s.
Proof.
  split.
  - intro H. repeat (invert_generated; cbn in *; try discriminate); auto.
  - intros [-> ->]. try unfold division_error. direct_construct.
Qed.

Lemma negated_direct n s o t :
  Negated_eval n (Negated_paths tt) None s o t <-> o = Success tt /\ t = s.
Proof.
  split.
  - intro H. repeat (invert_generated; cbn in *; try discriminate); auto.
  - intros [-> ->]. try unfold division_error. direct_construct.
Qed.

(* An unbound external supplies no evidence for any outcome or final state. *)
Lemma arbitrary_direct s o t :
  arbitrary_eval (arbitrary_paths tt) None s o t <-> False.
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
