From QuickChick Require Import QuickChick CheckerProofs.
From Coq Require Import List.
Import ListNotations.

Module Target.
Inductive Zero : nat -> Prop := zero : Zero 0.
QuickChick Derive (Generator, Correctness) for (fun out => Zero out).
Check Correct_GenSizedSuchThatZero.
Check CorrectSizedST_GenSizedSuchThatZero.
Definition different : GenSizedSuchThat nat Zero :=
  {| arbitrarySizeST := fun _ => returnGen (Some 1) |}.
Fail Definition wrong_target : FamilyCert Zero (@arbitrarySizeST nat Zero different) :=
  Correct_GenSizedSuchThatZero.
End Target.

Module Negative.
Inductive Loop : Prop := step : Loop -> Loop.
Lemma no_loop : ~ Loop.
Proof. intro H. induction H as [H IH]. exact IH. Qed.
#[local] Instance loop_check : DecOpt Loop := {| decOpt := fun _ => None |}.
#[local] Instance loop_pos : @DecOptSoundPos Loop loop_check.
Proof. intros s E; discriminate. Qed.
#[local] Instance loop_neg : @DecOptSoundNeg Loop loop_check.
Proof. intros s E; discriminate. Qed.
#[local] Instance loop_mon : @DecOptSizeMonotonic Loop loop_check.
Proof. intros s t b H E; discriminate. Qed.
Lemma no_negative_contract : ~ @DecOptCompleteNeg Loop loop_check.
Proof. intro H. destruct (@complete_neg Loop loop_check H no_loop) as [s E]. discriminate. Qed.
Inductive NeedsNegative : nat -> Prop := needsNegative : ~ Loop -> NeedsNegative 0.
QuickChick Derive (Generator, Soundness) for (fun out => NeedsNegative out).
Fail QuickChick Derive (Generator, Correctness) for (fun out => NeedsNegative out).
Check GenSizedSuchThatNeedsNegative.
Check Sound_GenSizedSuchThatNeedsNegative.
Fail Check Correct_GenSizedSuchThatNeedsNegative.
Fail Check Monotone_SCC.
Fail Check Complete_branch.
Definition retained_hint : GenSizedSuchThat nat NeedsNegative := ltac:(typeclasses eauto).
End Negative.

Module ZeroWeight.
Inductive Weighted : nat -> Prop := retained : Weighted 0 | excluded : Weighted 1.
QuickChickWeights [(retained,1); (excluded,0)].
QuickChick Derive (Generator, Soundness) for (fun out => Weighted out).
Fail QuickChick Derive (Generator, Correctness) for (fun out => Weighted out).
Check GenSizedSuchThatWeighted.
Check Sound_GenSizedSuchThatWeighted.
Fail Check Correct_GenSizedSuchThatWeighted.
Fail Check Monotone_SCC.
Definition retained_hint : GenSizedSuchThat nat Weighted := ltac:(typeclasses eauto).
End ZeroWeight.

Module FunctionIndex.
Inductive Indexed : (nat -> nat) -> nat -> Prop := indexed : forall f, Indexed f 0.
QuickChick Derive (Generator, Soundness) for (fun out => Indexed f out).
Fail QuickChick Derive (Generator, Correctness) for (fun out => Indexed f out).
Check GenSizedSuchThatIndexed.
Check Sound_GenSizedSuchThatIndexed.
Fail Check Correct_GenSizedSuchThatIndexed.
Fail Check Monotone_SCC.
Definition retained_hint f : GenSizedSuchThat nat (fun out => Indexed f out) := ltac:(typeclasses eauto).
End FunctionIndex.

Module TotalNegative.
Inductive Never : Prop := .
#[local] Instance total_check : DecOpt Never := {| decOpt := fun _ => Some false |}.
#[local] Instance total_pos : @DecOptSoundPos Never total_check.
Proof. intros s E; discriminate. Qed.
#[local] Instance total_neg : @DecOptSoundNeg Never total_check.
Proof. intros s E H; destruct H. Qed.
#[local] Instance total_mon : @DecOptSizeMonotonic Never total_check.
Proof. intros s t b H E; exact E. Qed.
#[local] Instance total_complete_pos : @DecOptCompletePos Never total_check.
Proof. intro H; destruct H. Qed.
#[local] Instance total_complete_neg : @DecOptCompleteNeg Never total_check.
Proof. intro H; exists 0; reflexivity. Qed.
Inductive Good : nat -> Prop := good : ~ Never -> Good 0.
QuickChick Derive (Generator, Correctness) for (fun out => Good out).
Check Correct_GenSizedSuchThatGood.
Print Assumptions Correct_GenSizedSuchThatGood.
End TotalNegative.

Module PositiveWeights.
Inductive Weighted : nat -> Prop := first : Weighted 0 | second : Weighted 1.
QuickChickWeights [(first,2); (second,3)].
QuickChick Derive (Generator, Correctness) for (fun out => Weighted out).
Check Correct_GenSizedSuchThatWeighted.
Print Assumptions Correct_GenSizedSuchThatWeighted.
End PositiveWeights.

Module Rollback.
Inductive Copy : nat -> nat -> Prop := copy : forall n, Copy n n.
Set QuickChick Debug FailPublication.
Fail QuickChick Derive (Generator, Correctness) for (fun out => Copy n out).
Unset QuickChick Debug FailPublication.
Fail Check GenSizedSuchThatCopy.
Fail Check GenSizedSuchThat_Copy_IO_raw.
Fail Check Correct_GenSizedSuchThatCopy.
Fail Check Monotone_SCC.
Fail Check Complete_branch.
Section Inputs.
Variable n : nat.
QuickChick Derive (Generator, Correctness) for (fun out => Copy n out).
QuickChick Derive (Generator, Correctness) for (fun out => Copy n out).
End Inputs.
Check Correct_GenSizedSuchThatCopy.
Print Assumptions Correct_GenSizedSuchThatCopy.
End Rollback.

Module DerivedNegativeLoop.
(* The engine's recursive bounded checker is also incomplete negatively. *)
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
Fail QuickChick Derive (Generator, Correctness) for (fun out => NeedsNegative out).
Check GenSizedSuchThatNeedsNegative.
Check Sound_GenSizedSuchThatNeedsNegative.
Fail Check Correct_GenSizedSuchThatNeedsNegative.
Definition retained_hint : GenSizedSuchThat nat NeedsNegative := ltac:(typeclasses eauto).
End DerivedNegativeLoop.

Print Assumptions Negative.no_negative_contract.
Print Assumptions DerivedNegativeLoop.raw_checker_none.
Print Assumptions DerivedNegativeLoop.no_negative_contract.

Module SimpleBoundary.
Inductive Value := value.
Fail QuickChick Derive (Generator, Correctness) for Value.
Fail Check GenSizedValue.
End SimpleBoundary.
