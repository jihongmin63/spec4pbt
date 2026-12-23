From QuickChick Require Import QuickChick CheckerProofs.

Module Producer.
Definition replacement : nat -> nat -> nat -> G (option nat) :=
  fun _ _ _ => returnGen (Some 0).
Inductive Empty : nat -> Prop :=
| step : forall (rec : nat -> nat -> nat -> G (option nat)) n,
    rec = replacement -> Empty n -> Empty (S n).
QuickChick Derive Explain Generator for (fun out => Empty out).
Print GenSizedSuchThat_Empty_O_raw.
Lemma empty_has_no_inhabitants : forall n, ~ Empty n.
Proof. intros n H; induction H; assumption. Qed.
Lemma raw_execution : forall f i s a seed,
  run (GenSizedSuchThat_Empty_O_raw f i s) a seed = None.
Proof.
  induction f as [|f IH]; intros i [|s] a seed; cbn; try reflexivity.
  destruct (randomSplit seed) as [left_seed right_seed].
  rewrite (IH i (Nat.sub s 0) a left_seed); reflexivity.
Qed.
Theorem raw_safe : forall f i s, Safe Empty (GenSizedSuchThat_Empty_O_raw f i s).
Proof. intros f i s a out [seed H]; rewrite raw_execution in H; discriminate. Qed.
Lemma public_execution : forall s a seed,
  run (@arbitrarySizeST nat Empty GenSizedSuchThatEmpty s) a seed = None.
Proof. intros; apply raw_execution. Qed.
Theorem public_safe : forall s, Safe Empty (@arbitrarySizeST nat Empty GenSizedSuchThatEmpty s).
Proof. intro s; exact (raw_safe (S s) s s). Qed.
Lemma excludes_old_invalid_output : forall f i s a,
  ~ Support (GenSizedSuchThat_Empty_O_raw f i s) a (Some 1).
Proof. intros f i s a [seed H]; rewrite raw_execution in H; discriminate. Qed.

Inductive Alpha : nat -> Prop :=
| alpha : forall (producer : nat -> nat -> nat -> G (option nat)) n,
    producer = replacement -> Alpha n -> Alpha (S n).
QuickChick Derive Generator for (fun out => Alpha out).
Lemma alpha_has_no_inhabitants : forall n, ~ Alpha n.
Proof. intros n H; induction H; assumption. Qed.
Lemma alpha_equivalent : forall n, Empty n <-> Alpha n.
Proof. intro n; split; intro H; exfalso; [eapply empty_has_no_inhabitants|eapply alpha_has_no_inhabitants]; eassumption. Qed.
Lemma alpha_execution : forall f i s a seed,
  run (GenSizedSuchThat_Alpha_O_raw f i s) a seed = None.
Proof.
  induction f as [|f IH]; intros i [|s] a seed; cbn; try reflexivity.
  destruct (randomSplit seed) as [left_seed right_seed].
  rewrite (IH i (Nat.sub s 0) a left_seed); reflexivity.
Qed.
Lemma alpha_execution_equal : forall f i s a seed,
  run (GenSizedSuchThat_Empty_O_raw f i s) a seed =
  run (GenSizedSuchThat_Alpha_O_raw f i s) a seed.
Proof. intros; rewrite raw_execution, alpha_execution; reflexivity. Qed.
Theorem alpha_raw_safe : forall f i s, Safe Alpha (GenSizedSuchThat_Alpha_O_raw f i s).
Proof. intros f i s a out [seed H]; rewrite alpha_execution in H; discriminate. Qed.
Theorem alpha_public_safe : forall s, Safe Alpha (@arbitrarySizeST nat Alpha GenSizedSuchThatAlpha s).
Proof. intro s; exact (alpha_raw_safe (S s) s s). Qed.
End Producer.

Module Checker.
Definition replacement : nat -> nat -> nat -> nat -> option bool :=
  fun _ _ _ _ => Some true.
Inductive Checked : nat -> Prop :=
| checked : forall (rec : nat -> nat -> nat -> nat -> option bool) n,
    rec = replacement -> Checked n -> Checked (S n).
Inductive Root : nat -> Prop := root : Checked 1 -> Root 0.
QuickChick Derive Explain Generator for (fun out => Root out).
Print DecOpt_Checked_I_raw.
Print GenSizedSuchThat_Root_O_raw.
Lemma checked_has_no_inhabitants : forall n, ~ Checked n.
Proof. intros n H; induction H; assumption. Qed.
Lemma root_has_no_inhabitants : forall n, ~ Root n.
Proof. intros n H; destruct H; apply (checked_has_no_inhabitants 1); assumption. Qed.
Lemma checker_zero_fuel : forall i s n, DecOpt_Checked_I_raw 0 i s n = None.
Proof. intros; reflexivity. Qed.
Lemma checker_zero_input : forall f i s, DecOpt_Checked_I_raw (S f) i s 0 = Some false.
Proof. intros; reflexivity. Qed.
Lemma checker_one_input : forall f i s, DecOpt_Checked_I_raw (S f) i s 1 = match f with 0 => None | S _ => Some false end.
Proof. intros [|f] i s; reflexivity. Qed.
Definition actual_checker : DecOpt (Checked 1) :=
  {| decOpt := fun s => DecOpt_Checked_I_raw (S s) s s 1 |}.
Theorem checker_sound_pos : @DecOptSoundPos (Checked 1) actual_checker.
Proof. intros s H; change (DecOpt_Checked_I_raw (S s) s s 1 = Some true) in H; rewrite checker_one_input in H; destruct s; discriminate. Qed.
Lemma raw_execution : forall f i s a seed,
  run (GenSizedSuchThat_Root_O_raw f i s) a seed = None.
Proof. intros f i s a seed; destruct f; reflexivity. Qed.
Theorem raw_safe : forall f i s, Safe Root (GenSizedSuchThat_Root_O_raw f i s).
Proof. intros f i s a out [seed H]; rewrite raw_execution in H; discriminate. Qed.
Lemma public_execution : forall s a seed,
  run (@arbitrarySizeST nat Root GenSizedSuchThatRoot s) a seed = None.
Proof. intros; apply raw_execution. Qed.
Theorem public_safe : forall s, Safe Root (@arbitrarySizeST nat Root GenSizedSuchThatRoot s).
Proof. intro s; exact (raw_safe (S s) s s). Qed.
Lemma excludes_old_invalid_output : forall f i s a,
  ~ Support (GenSizedSuchThat_Root_O_raw f i s) a (Some 0).
Proof. intros f i s a [seed H]; rewrite raw_execution in H; discriminate. Qed.
Inductive AlphaChecked : nat -> Prop :=
| alpha_checked : forall (checker : nat -> nat -> nat -> nat -> option bool) n,
    checker = replacement -> AlphaChecked n -> AlphaChecked (S n).
Inductive AlphaRoot : nat -> Prop := alpha_root : AlphaChecked 1 -> AlphaRoot 0.
QuickChick Derive Generator for (fun out => AlphaRoot out).
Lemma alpha_checked_has_no_inhabitants : forall n, ~ AlphaChecked n.
Proof. intros n H; induction H; assumption. Qed.
Lemma alpha_root_has_no_inhabitants : forall n, ~ AlphaRoot n.
Proof. intros n H; destruct H; apply (alpha_checked_has_no_inhabitants 1); assumption. Qed.
Lemma alpha_equivalent : forall n, Root n <-> AlphaRoot n.
Proof. intro n; split; intro H; exfalso; [eapply root_has_no_inhabitants|eapply alpha_root_has_no_inhabitants]; eassumption. Qed.
Lemma alpha_raw_execution : forall f i s a seed,
  run (GenSizedSuchThat_AlphaRoot_O_raw f i s) a seed = None.
Proof. intros f i s a seed; destruct f; reflexivity. Qed.
Lemma alpha_execution_equal : forall f i s a seed,
  run (GenSizedSuchThat_Root_O_raw f i s) a seed =
  run (GenSizedSuchThat_AlphaRoot_O_raw f i s) a seed.
Proof. intros; rewrite raw_execution, alpha_raw_execution; reflexivity. Qed.
Theorem alpha_raw_safe : forall f i s, Safe AlphaRoot (GenSizedSuchThat_AlphaRoot_O_raw f i s).
Proof. intros f i s a out [seed H]; rewrite alpha_raw_execution in H; discriminate. Qed.
Theorem alpha_public_safe : forall s, Safe AlphaRoot (@arbitrarySizeST nat AlphaRoot GenSizedSuchThatAlphaRoot s).
Proof. intro s; exact (alpha_raw_safe (S s) s s). Qed.
End Checker.

Print Assumptions Producer.empty_has_no_inhabitants.
Print Assumptions Producer.raw_execution.
Print Assumptions Producer.raw_safe.
Print Assumptions Producer.public_execution.
Print Assumptions Producer.public_safe.
Print Assumptions Producer.excludes_old_invalid_output.
Print Assumptions Producer.alpha_has_no_inhabitants.
Print Assumptions Producer.alpha_equivalent.
Print Assumptions Producer.alpha_execution.
Print Assumptions Producer.alpha_execution_equal.
Print Assumptions Producer.alpha_raw_safe.
Print Assumptions Producer.alpha_public_safe.
Print Assumptions Checker.checked_has_no_inhabitants.
Print Assumptions Checker.root_has_no_inhabitants.
Print Assumptions Checker.checker_zero_fuel.
Print Assumptions Checker.checker_zero_input.
Print Assumptions Checker.checker_one_input.
Print Assumptions Checker.checker_sound_pos.
Print Assumptions Checker.raw_execution.
Print Assumptions Checker.raw_safe.
Print Assumptions Checker.public_execution.
Print Assumptions Checker.public_safe.
Print Assumptions Checker.excludes_old_invalid_output.
Print Assumptions Checker.alpha_checked_has_no_inhabitants.
Print Assumptions Checker.alpha_root_has_no_inhabitants.
Print Assumptions Checker.alpha_equivalent.
Print Assumptions Checker.alpha_raw_execution.
Print Assumptions Checker.alpha_execution_equal.
Print Assumptions Checker.alpha_raw_safe.
Print Assumptions Checker.alpha_public_safe.
