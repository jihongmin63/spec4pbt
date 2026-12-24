From QuickChick Require Import QuickChick.
From QuickChick Require Import CheckerProofs.

Definition never (_ : Prop) : Prop := False.
(* Exact blocked source. Arbitrary local predicate heads are unsupported,
   independently of spelling; failure must roll back raw/public declarations. *)
Inductive Closed : nat -> Prop :=
| closed : forall (not : Prop -> Prop),
    not = never -> not False -> Closed 0.
Fail QuickChick Derive Generator for (fun out => Closed out).
Fail Check GenSizedSuchThat_Closed_O_raw.
Fail Check GenSizedSuchThatClosed.
Lemma no_closed : forall out, ~ Closed out.
Proof. intros out H. inversion H; subst. assumption. Qed.

Inductive Alpha : nat -> Prop :=
| alpha : forall (predicate : Prop -> Prop),
    predicate = never -> predicate False -> Alpha 0.
Fail QuickChick Derive Generator for (fun out => Alpha out).
Fail Check GenSizedSuchThat_Alpha_O_raw.
Lemma alpha_equivalent : forall out, Closed out <-> Alpha out.
Proof.
  intro out. split; intro H; inversion H; subst;
    (econstructor; [reflexivity|assumption]).
Qed.
Inductive Higher (not : Prop -> Prop) : nat -> Prop :=
| higher : not False -> Higher not 0.
Fail QuickChick Derive Generator for (fun out => Higher predicate out).
Fail Check GenSizedSuchThat_Higher_IO_raw.
Inductive HigherAlpha (predicate : Prop -> Prop) : nat -> Prop :=
| higher_alpha : predicate False -> HigherAlpha predicate 0.
Fail QuickChick Derive Generator for (fun out => HigherAlpha predicate out).
Lemma higher_alpha_equivalent : forall predicate out,
  Higher predicate out <-> HigherAlpha predicate out.
Proof. intros predicate out; split; intro H; inversion H; subst; constructor; assumption. Qed.

(* Zeta-reduced form is supported and must retain the positive empty check. *)
Inductive Reduced : nat -> Prop :=
| reduced : (let not := never in not False) -> Reduced 0.
QuickChick Derive Generator for (fun out => Reduced out).
Print GenSizedSuchThat_Reduced_O_raw.
Lemma no_reduced : forall out, ~ Reduced out.
Proof. intros out H. inversion H; subst. assumption. Qed.
Lemma reduced_equivalent : forall out, Closed out <-> Reduced out.
Proof.
  intro out. split; intro H; exfalso;
    [apply (no_closed out)|apply (no_reduced out)]; assumption.
Qed.
Lemma reduced_execution : forall f i s ambient seed,
  run (GenSizedSuchThat_Reduced_O_raw f i s) ambient seed = None.
Proof. intros f i s ambient seed; destruct f; reflexivity. Qed.
Theorem reduced_raw_safe : forall f i s,
  Safe Reduced (GenSizedSuchThat_Reduced_O_raw f i s).
Proof. intros f i s ambient out [seed H]. rewrite reduced_execution in H. discriminate. Qed.
Theorem reduced_public_safe : forall size,
  Safe Reduced (@arbitrarySizeST nat Reduced GenSizedSuchThatReduced size).
Proof. intros. apply reduced_raw_safe. Qed.

(* Actual library head, qualified head, and two transparent alias levels. *)
Definition negate := Corelib.Init.Logic.not.
Definition negate_again := negate.
Inductive Library : nat -> Prop := library : ~ False -> Library 0.
Inductive Qualified : nat -> Prop := qualified : Corelib.Init.Logic.not False -> Qualified 0.
Inductive Aliased : nat -> Prop := aliased : negate_again False -> Aliased 0.
QuickChick Derive Generator for (fun out => Library out).
QuickChick Derive Generator for (fun out => Qualified out).
QuickChick Derive Generator for (fun out => Aliased out).
Print GenSizedSuchThat_Library_O_raw.
Print GenSizedSuchThat_Aliased_O_raw.
Lemma library_execution : forall f i s ambient seed,
  run (GenSizedSuchThat_Library_O_raw f i s) ambient seed = Some 0.
Proof. intros f i s ambient seed; destruct f; reflexivity. Qed.
Lemma qualified_execution : forall f i s ambient seed,
  run (GenSizedSuchThat_Qualified_O_raw f i s) ambient seed = Some 0.
Proof. intros f i s ambient seed; destruct f; reflexivity. Qed.
Lemma aliased_execution : forall f i s ambient seed,
  run (GenSizedSuchThat_Aliased_O_raw f i s) ambient seed = Some 0.
Proof. intros f i s ambient seed; destruct f; reflexivity. Qed.
Theorem library_raw_safe : forall f i s, Safe Library (GenSizedSuchThat_Library_O_raw f i s).
Proof.
  intros f i s ambient out [seed H]. rewrite library_execution in H.
  inversion H; subst. constructor. exact (fun H => H).
Qed.
Theorem library_public_safe : forall size,
  Safe Library (@arbitrarySizeST nat Library GenSizedSuchThatLibrary size).
Proof. intros. apply library_raw_safe. Qed.
Theorem qualified_raw_safe : forall f i s, Safe Qualified (GenSizedSuchThat_Qualified_O_raw f i s).
Proof.
  intros f i s ambient out [seed H]. rewrite qualified_execution in H.
  inversion H; subst. constructor. exact (fun H => H).
Qed.
Theorem aliased_raw_safe : forall f i s, Safe Aliased (GenSizedSuchThat_Aliased_O_raw f i s).
Proof.
  intros f i s ambient out [seed H]. rewrite aliased_execution in H.
  inversion H; subst. constructor. exact (fun H => H).
Qed.
Theorem aliased_public_safe : forall size,
  Safe Aliased (@arbitrarySizeST nat Aliased GenSizedSuchThatAliased size).
Proof. intros. apply aliased_raw_safe. Qed.

(* A distinct global constant named [not] is an ordinary positive predicate. *)
Module Shadow.
Definition not (_ : Prop) : Prop := False.
Inductive Empty : nat -> Prop := empty : not False -> Empty 0.
QuickChick Derive Generator for (fun out => Empty out).
Print GenSizedSuchThat_Empty_O_raw.
Lemma execution : forall f i s ambient seed,
  run (GenSizedSuchThat_Empty_O_raw f i s) ambient seed = None.
Proof. intros f i s ambient seed; destruct f; reflexivity. Qed.
Theorem raw_safe : forall f i s, Safe Empty (GenSizedSuchThat_Empty_O_raw f i s).
Proof. intros f i s ambient out [seed H]. rewrite execution in H. discriminate. Qed.
Theorem public_safe : forall size,
  Safe Empty (@arbitrarySizeST nat Empty GenSizedSuchThatEmpty size).
Proof. intros. apply raw_safe. Qed.
End Shadow.

(* A local binder named [not] remains accepted when used as a value. *)
Inductive NameOnly : nat -> Prop := name_only : forall not : nat, not = 0 -> NameOnly not.
QuickChick Derive Generator for (fun out => NameOnly out).
Lemma name_execution : forall f i s ambient seed,
  run (GenSizedSuchThat_NameOnly_O_raw f i s) ambient seed = Some 0.
Proof. intros f i s ambient seed; destruct f; reflexivity. Qed.
Theorem name_raw_safe : forall f i s, Safe NameOnly (GenSizedSuchThat_NameOnly_O_raw f i s).
Proof.
  intros f i s ambient out [seed H]. rewrite name_execution in H.
  inversion H; subst. constructor. reflexivity.
Qed.
Theorem name_public_safe : forall size,
  Safe NameOnly (@arbitrarySizeST nat NameOnly GenSizedSuchThatNameOnly size).
Proof. intros. apply name_raw_safe. Qed.

Definition pinned_false_checker : DecOpt False := @dec_decOpt False Dec_False.
Lemma pinned_checker_sound_pos : @DecOptSoundPos False pinned_false_checker.
Proof. exact (@decSoundPos False Dec_False). Qed.
Lemma pinned_checker_sound_neg : @DecOptSoundNeg False pinned_false_checker.
Proof. exact (@decSoundNeg False Dec_False). Qed.

Print Assumptions no_closed.
Print Assumptions alpha_equivalent.
Print Assumptions higher_alpha_equivalent.
Print Assumptions no_reduced.
Print Assumptions reduced_equivalent.
Print Assumptions reduced_execution.
Print Assumptions reduced_raw_safe.
Print Assumptions reduced_public_safe.
Print Assumptions library_execution.
Print Assumptions qualified_execution.
Print Assumptions aliased_execution.
Print Assumptions library_raw_safe.
Print Assumptions library_public_safe.
Print Assumptions qualified_raw_safe.
Print Assumptions aliased_raw_safe.
Print Assumptions aliased_public_safe.
Print Assumptions Shadow.execution.
Print Assumptions Shadow.raw_safe.
Print Assumptions Shadow.public_safe.
Print Assumptions name_execution.
Print Assumptions name_raw_safe.
Print Assumptions name_public_safe.
Print Assumptions pinned_checker_sound_pos.
Print Assumptions pinned_checker_sound_neg.
