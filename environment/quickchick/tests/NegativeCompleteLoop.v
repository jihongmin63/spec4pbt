From QuickChick Require Import QuickChick CheckerProofs.
Inductive Loop : Prop := step : Loop -> Loop.
Lemma no_loop : ~ Loop.
Proof. intro H. induction H as [H IH]. exact IH. Qed.
QuickChick Derive Checker for Loop.
#[local] Instance loop_check : DecOpt Loop := DecOptLoop.
Lemma raw_checker_none : forall f i s, DecOpt_Loop__raw f i s = None.
Proof. induction f as [|f IH]; intros i s; cbn [DecOpt_Loop__raw]; [reflexivity|rewrite IH; reflexivity]. Qed.
Lemma checker_none s : @decOpt Loop loop_check s = None.
Proof. change (DecOpt_Loop__raw (S s) s s = None). apply raw_checker_none. Qed.
#[local] Instance loop_sound_pos : @DecOptSoundPos Loop loop_check.
Proof. intros s E; rewrite checker_none in E; discriminate. Qed.
#[local] Instance loop_sound_neg : @DecOptSoundNeg Loop loop_check.
Proof. intros s E; exact no_loop. Qed.
#[local] Instance loop_monotonic : @DecOptSizeMonotonic Loop loop_check.
Proof. intros s t b H E; rewrite checker_none in E; discriminate. Qed.
Lemma no_negative_contract : ~ @DecOptCompleteNeg Loop loop_check.
Proof. intro H. destruct (@complete_neg Loop loop_check H no_loop) as [s E]. rewrite checker_none in E; discriminate. Qed.
Inductive NeedsNegative : nat -> Prop := needsNegative : ~ Loop -> NeedsNegative 0.
QuickChick Derive (Generator, Soundness) for (fun out => NeedsNegative out).
Check Sound_GenSizedSuchThatNeedsNegative.
QuickChick Derive (Generator, Correctness) for (fun out => NeedsNegative out).
