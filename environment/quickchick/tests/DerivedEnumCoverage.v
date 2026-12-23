From QuickChick Require Import QuickChick CheckerProofs.
From Coq Require Import List Arith Lia.

Lemma backtrack_uncertain {A} (l : LazyList.LazyList (option A)) (k : A -> option bool) :
  forall b, b = true \/ LazyList.In_ll None l ->
  Enumerators.lazylist_backtrack_opt l k b <> Some false.
Proof.
  induction l as [|[x|] tail IH]; intros b H; cbn in *.
  - destruct H as [->|[]]; discriminate.
  - destruct (k x) as [[|]|]; try discriminate.
    + apply (IH tt b). destruct H as [H|[H|H]]; try discriminate; auto.
    + apply (IH tt true); auto.
  - apply (IH tt true); auto.
Qed.
Lemma incomplete_search_never_false {A} (e : E A) k n :
  Enumerators.enumeratingOpt (Enumerators.enumIncomplete e) k n <> Some false.
Proof.
  apply backtrack_uncertain; right.
  unfold Enumerators.enumIncomplete, Enumerators.enumerate; cbn.
  apply LazyList.lazy_in_or_app; right; cbn; auto.
Qed.

Module DerivedEnumTail.
(* Exact original definitions and ordinary request; no supplied dictionaries. *)
Inductive Chain := stop | more : Chain -> Chain.
Fixpoint depth (c : Chain) : nat :=
  match c with stop => 0 | more tail => S (depth tail) end.
Inductive HasDepth : nat -> Prop :=
| has_depth : forall c n, depth c = n -> HasDepth n.
Inductive Root : nat -> Prop :=
| root : ~ HasDepth 3 -> Root 0.
QuickChick Derive Explain Generator for (fun out => Root out).
Print EnumSized_Chain__raw.
Print DecOpt_HasDepth_I_raw.
Print GenSizedSuchThat_Root_O_raw.
Lemma depth_three_exists : HasDepth 3.
Proof. eapply has_depth with (c := more (more (more stop))); reflexivity. Qed.
Lemma root_has_no_inhabitants : forall out, ~ Root out.
Proof. intros out H; destruct H as [H]; exact (H depth_three_exists). Qed.
Lemma derived_enum_is_truncated :
  ~ LazyList.In_ll (more (more (more stop)))
      (Enumerators.run (EnumSized_Chain__sized 1) 1).
Proof. vm_compute; intuition discriminate. Qed.
Lemma raw_checker_uncertain : forall f, DecOpt_HasDepth_I_raw f 1 1 3 = None.
Proof. intros [|f]; reflexivity. Qed.
Lemma raw_checker_true : forall f, DecOpt_HasDepth_I_raw f 2 2 3 = Some true.
Proof. intros [|f]; reflexivity. Qed.
Lemma sized_checker_uncertain : DecOpt_HasDepth_I_sized 1 3 = None.
Proof. reflexivity. Qed.
Lemma sized_checker_true : DecOpt_HasDepth_I_sized 2 3 = Some true.
Proof. reflexivity. Qed.
Lemma raw_checker_never_false : forall f i s n,
  DecOpt_HasDepth_I_raw f i s n <> Some false.
Proof.
  intros [|f] i s n; cbn [DecOpt_HasDepth_I_raw].
  all: match goal with |- context [Enumerators.enumeratingOpt (Enumerators.enumIncomplete ?e) ?k ?a] =>
    pose proof (incomplete_search_never_false e k a) as H;
    destruct (Enumerators.enumeratingOpt (Enumerators.enumIncomplete e) k a) as [[|]|] eqn:E;
    cbn in *; try discriminate; try tauto
  end.
Qed.
Definition actual_checker : DecOpt (HasDepth 3) :=
  {| decOpt := fun s => DecOpt_HasDepth_I_sized s 3 |}.
Theorem checker_sound_pos : @DecOptSoundPos (HasDepth 3) actual_checker.
Proof. intros s H; exact depth_three_exists. Qed.
Theorem checker_sound_neg : @DecOptSoundNeg (HasDepth 3) actual_checker.
Proof. intros s H; exfalso; exact (raw_checker_never_false (S s) s s 3 H). Qed.
Lemma checker_large_true : forall s, DecOpt_HasDepth_I_sized (S (S s)) 3 = Some true.
Proof. intros [|s]; reflexivity. Qed.
Theorem checker_size_monotonic : @DecOptSizeMonotonic (HasDepth 3) actual_checker.
Proof.
  intros [|[|s]] t b Hle H; cbn [decOpt actual_checker] in H; try discriminate.
  change (DecOpt_HasDepth_I_sized (S (S s)) 3 = Some b) in H.
  rewrite checker_large_true in H; inversion H; subst b.
  destruct t as [|[|t]]; try lia.
  change (DecOpt_HasDepth_I_sized (S (S t)) 3 = Some true).
  apply checker_large_true.
Qed.
Lemma raw_valid_execution : forall f i s ambient seed,
  Generators.run (GenSizedSuchThat_Root_O_raw f i s) ambient seed = None.
Proof.
  intros [|f] i s ambient seed;
  cbn [GenSizedSuchThat_Root_O_raw].
  all: destruct (DecOpt_HasDepth_I_sized (S i) 3) as [[|]|] eqn:E; try reflexivity.
  all: exfalso; exact (raw_checker_never_false (S (S i)) (S i) (S i) 3 E).
Qed.
Theorem raw_soundness : forall f i s, Safe Root (GenSizedSuchThat_Root_O_raw f i s).
Proof. intros f i s a x [seed H]; rewrite raw_valid_execution in H; discriminate. Qed.
Lemma public_valid_execution : forall s ambient seed,
  Generators.run (@arbitrarySizeST nat Root GenSizedSuchThatRoot s) ambient seed = None.
Proof. intros; apply raw_valid_execution. Qed.
Theorem public_soundness : forall s, Safe Root (@arbitrarySizeST nat Root GenSizedSuchThatRoot s).
Proof. intros s a x [seed H]; rewrite public_valid_execution in H; discriminate. Qed.
End DerivedEnumTail.

Print Assumptions backtrack_uncertain.
Print Assumptions incomplete_search_never_false.
Print Assumptions DerivedEnumTail.depth_three_exists.
Print Assumptions DerivedEnumTail.root_has_no_inhabitants.
Print Assumptions DerivedEnumTail.derived_enum_is_truncated.
Print Assumptions DerivedEnumTail.raw_checker_uncertain.
Print Assumptions DerivedEnumTail.raw_checker_true.
Print Assumptions DerivedEnumTail.sized_checker_uncertain.
Print Assumptions DerivedEnumTail.sized_checker_true.
Print Assumptions DerivedEnumTail.raw_checker_never_false.
Print Assumptions DerivedEnumTail.checker_sound_pos.
Print Assumptions DerivedEnumTail.checker_sound_neg.
Print Assumptions DerivedEnumTail.checker_large_true.
Print Assumptions DerivedEnumTail.checker_size_monotonic.
Print Assumptions DerivedEnumTail.raw_valid_execution.
Print Assumptions DerivedEnumTail.raw_soundness.
Print Assumptions DerivedEnumTail.public_valid_execution.
Print Assumptions DerivedEnumTail.public_soundness.

Module FiniteCoverage.
Inductive Color := red | green.
Inductive Box := box : Color -> Box.
Definition code (b : Box) := match b with box red => 0 | box green => 1 end.
Inductive HasCode : nat -> Prop := has_code : forall b n, code b = n -> HasCode n.
QuickChick Derive Explain Checker for (HasCode n).
Print DecOpt_HasCode_I_raw.
Lemma finite_negative : forall f i s, DecOpt_HasCode_I_raw f i s 2 = Some false.
Proof. intros [|f] i s; reflexivity. Qed.
Lemma finite_positive : forall f i s, DecOpt_HasCode_I_raw f i s 1 = Some true.
Proof. intros [|f] i s; reflexivity. Qed.
Lemma no_code_two : ~ HasCode 2.
Proof. intros H; inversion H as [b n E]; destruct b as [[|]]; cbn in E; discriminate. Qed.
End FiniteCoverage.
Print Assumptions FiniteCoverage.finite_negative.
Print Assumptions FiniteCoverage.finite_positive.
Print Assumptions FiniteCoverage.no_code_two.

Module CustomCoverage.
Inductive Color := red | green.
(* This dictionary intentionally omits an inhabitant of a finite type. *)
#[local] Instance partial_color : EnumSized Color :=
  {| enumSized := fun _ => Enumerators.returnEnum red |}.
Definition code c := match c with red => 0 | green => 1 end.
Inductive HasCode : nat -> Prop := has_code : forall c n, code c = n -> HasCode n.
QuickChick Derive Explain Checker for (HasCode n).
Lemma inhabited : HasCode 1.
Proof. apply (has_code green); reflexivity. Qed.
Lemma custom_incomplete : forall f i s, DecOpt_HasCode_I_raw f i s 1 = None.
Proof. intros [|f] i s; reflexivity. Qed.
Lemma custom_witness : forall f i s, DecOpt_HasCode_I_raw f i s 0 = Some true.
Proof. intros [|f] i s; reflexivity. Qed.
(* A newly derived outer producer cannot make this dictionary exhaustive. *)
Inductive Box := box : Color -> Box.
Definition box_code b := match b with box c => code c end.
Inductive HasBoxCode : nat -> Prop := has_box_code : forall b n, box_code b = n -> HasBoxCode n.
QuickChick Derive Explain Checker for (HasBoxCode n).
Lemma nested_custom_incomplete : forall f i s, DecOpt_HasBoxCode_I_raw f i s 1 = None.
Proof. intros [|f] i s; reflexivity. Qed.
Lemma nested_custom_witness : forall f i s, DecOpt_HasBoxCode_I_raw f i s 0 = Some true.
Proof. intros [|f] i s; reflexivity. Qed.
End CustomCoverage.
Print Assumptions CustomCoverage.inhabited.
Print Assumptions CustomCoverage.custom_incomplete.
Print Assumptions CustomCoverage.custom_witness.
Print Assumptions CustomCoverage.nested_custom_incomplete.
Print Assumptions CustomCoverage.nested_custom_witness.

Module ConstrainedCoverage.
Import DerivedEnumTail.
QuickChick Derive Explain Enumerator for (fun out => Root out).
Print EnumSizedSuchThat_Root_O_raw.
Lemma constrained_zero :
  Enumerators.run (EnumSizedSuchThat_Root_O_sized 0) 0 =
  LazyList.lcons None (fun _ => LazyList.lnil).
Proof. reflexivity. Qed.
End ConstrainedCoverage.
Print Assumptions ConstrainedCoverage.constrained_zero.

Module ConstrainedScan.
Import DerivedEnumTail.
Inductive AtDepth : nat -> Prop := at_depth : forall c, depth c = 3 -> AtDepth 7.
QuickChick Derive Explain Enumerator for (fun out => AtDepth out).
Print EnumSizedSuchThat_AtDepth_O_raw.
Lemma constrained_incomplete_tail :
  LazyList.In_ll None (Enumerators.run (EnumSizedSuchThat_AtDepth_O_sized 1) 1).
Proof. vm_compute; auto. Qed.
Lemma constrained_no_false_positive :
  ~ LazyList.In_ll (Some 7) (Enumerators.run (EnumSizedSuchThat_AtDepth_O_sized 1) 1).
Proof. vm_compute; intuition discriminate. Qed.
Lemma constrained_found_witness :
  LazyList.In_ll (Some 7) (Enumerators.run (EnumSizedSuchThat_AtDepth_O_sized 2) 2).
Proof. vm_compute; auto. Qed.
End ConstrainedScan.
Print Assumptions ConstrainedScan.constrained_incomplete_tail.
Print Assumptions ConstrainedScan.constrained_no_false_positive.
Print Assumptions ConstrainedScan.constrained_found_witness.

Module MutualCoverage.
Inductive L := endL | stepL : R -> L
with R := stepR : L -> R.
Fixpoint depthL l := match l with endL => 0 | stepL r => S (depthR r) end
with depthR r := match r with stepR l => S (depthL l) end.
Inductive HasDepth : nat -> Prop := has_depth : forall l n, depthL l = n -> HasDepth n.
QuickChick Derive Explain Checker for (HasDepth n).
Lemma mutual_uncertain : @decOpt (HasDepth 4) _ 0 = None.
Proof. reflexivity. Qed.
Lemma mutual_witness : @decOpt (HasDepth 4) _ 4 = Some true.
Proof. reflexivity. Qed.
Lemma depth_four_exists : HasDepth 4.
Proof. apply (has_depth (stepL (stepR (stepL (stepR endL))))); reflexivity. Qed.
End MutualCoverage.
Print Assumptions MutualCoverage.mutual_uncertain.
Print Assumptions MutualCoverage.mutual_witness.
Print Assumptions MutualCoverage.depth_four_exists.
