From QuickChick Require Import QuickChick CheckerProofs LazyList.
From Coq Require Import List.
Module EnumSelf.
Definition replacement : nat -> nat -> nat -> E (option nat) :=
  fun _ _ _ => returnEnum (Some 0).
Inductive Empty : nat -> Prop :=
| step : forall (rec : nat -> nat -> nat -> E (option nat)) n,
    rec = replacement -> Empty n -> Empty (S n).
QuickChick Derive Explain Enumerator for (fun out => Empty out).
Print EnumSizedSuchThat_Empty_O_raw.
Lemma raw_execution : forall f i s a,
  Enumerators.run (EnumSizedSuchThat_Empty_O_raw f i s) a = retLazyList None.
Proof.
  induction f as [|f IH]; intros i s a; [reflexivity|].
  cbn; rewrite IH; reflexivity.
Qed.
Lemma excludes_some : forall f i s a out,
  ~ semEnumSize (EnumSizedSuchThat_Empty_O_raw f i s) a (Some out).
Proof. intros f i s a out H; unfold semEnumSize in H; rewrite raw_execution in H; cbn in H; destruct H; [discriminate|contradiction]. Qed.
End EnumSelf.
Module MutualProducer.
Definition replacement : nat -> nat -> nat -> G (option nat) := fun _ _ _ => returnGen (Some 0).
Inductive Left : nat -> Prop :=
| left : forall (GenSizedSuchThat_Right_O : nat -> nat -> nat -> G (option nat)) n,
    GenSizedSuchThat_Right_O = replacement -> Right n -> Left (S n)
with Right : nat -> Prop :=
| right : forall (rec : nat -> nat -> nat -> G (option nat)) n,
    rec = replacement -> Left n -> Right (S n).
QuickChick Derive Explain Generator for (fun out => Left out).
Print GenSizedSuchThat_Left_O_raw.
Print GenSizedSuchThat_Right_O_raw.
Lemma both_execution : forall f,
  (forall i s a seed, Generators.run (GenSizedSuchThat_Left_O_raw f i s) a seed = None) /\
  (forall i s a seed, Generators.run (GenSizedSuchThat_Right_O_raw f i s) a seed = None).
Proof.
  induction f as [|f [IHl IHr]]; split; intros i [|s] a seed; cbn; try reflexivity;
  destruct (randomSplit seed) as [seed1 seed2];
  [rewrite (IHr i (Nat.sub s 0) a seed1)|rewrite (IHl i (Nat.sub s 0) a seed1)]; reflexivity.
Qed.
Lemma raw_safe : forall f i s, Safe Left (GenSizedSuchThat_Left_O_raw f i s).
Proof. intros f i s a out [seed H]; rewrite (proj1 (both_execution f)) in H; discriminate. Qed.
End MutualProducer.
Module MutualChecker.
Definition replacement : nat -> nat -> nat -> nat -> option bool := fun _ _ _ _ => Some true.
Inductive Left : nat -> Prop :=
| left : forall (DecOpt_Right_I : nat -> nat -> nat -> nat -> option bool) n,
    DecOpt_Right_I = replacement -> Right n -> Left (S n)
with Right : nat -> Prop :=
| right : forall (rec : nat -> nat -> nat -> nat -> option bool) n,
    rec = replacement -> Left n -> Right (S n).
QuickChick Derive Explain Checker for (Left n).
Print DecOpt_Left_I_raw.
Print DecOpt_Right_I_raw.
Lemma both_not_true : forall f,
  (forall i s n, DecOpt_Left_I_raw f i s n <> Some true) /\
  (forall i s n, DecOpt_Right_I_raw f i s n <> Some true).
Proof.
  induction f as [|f [IHl IHr]]; split; intros i s [|n]; cbn; try discriminate.
  - specialize (IHr i (s-1) n).
    destruct (DecOpt_Right_I_raw f i (s-1) n) as [[|]|]; cbn in *; congruence.
  - specialize (IHl i (s-1) n).
    destruct (DecOpt_Left_I_raw f i (s-1) n) as [[|]|]; cbn in *; congruence.
Qed.
End MutualChecker.
Module MutualEnum.
Definition replacement : nat -> nat -> nat -> E (option nat) := fun _ _ _ => returnEnum (Some 0).
Inductive Left : nat -> Prop :=
| left : forall (EnumSizedSuchThat_Right_O : nat -> nat -> nat -> E (option nat)) n,
    EnumSizedSuchThat_Right_O = replacement -> Right n -> Left (S n)
with Right : nat -> Prop :=
| right : forall (rec : nat -> nat -> nat -> E (option nat)) n,
    rec = replacement -> Left n -> Right (S n).
QuickChick Derive Explain Enumerator for (fun out => Left out).
Print EnumSizedSuchThat_Left_O_raw.
Print EnumSizedSuchThat_Right_O_raw.
Lemma both_execution : forall f,
  (forall i s a, Enumerators.run (EnumSizedSuchThat_Left_O_raw f i s) a = retLazyList None) /\
  (forall i s a, Enumerators.run (EnumSizedSuchThat_Right_O_raw f i s) a = retLazyList None).
Proof.
  induction f as [|f [IHl IHr]]; split; intros i s a; try reflexivity.
  - cbn; rewrite IHr; reflexivity.
  - cbn; rewrite IHl; reflexivity.
Qed.
End MutualEnum.

Module CrossProducer.
Definition replacement : nat -> G (option nat) := fun _ => returnGen (Some 1).
Inductive Leaf : nat -> Prop := leaf : Leaf 0.
Inductive Root : nat -> Prop :=
| root : forall (GenSizedSuchThat_Leaf_O : nat -> G (option nat)) n,
    GenSizedSuchThat_Leaf_O = replacement -> Leaf n -> Root n.
QuickChick Derive Explain Generator for (fun out => Root out).
Print GenSizedSuchThat_Root_O_raw.
Lemma raw_execution : forall f i s a seed,
  Generators.run (GenSizedSuchThat_Root_O_raw f i s) a seed = Some 0.
Proof. intros [|f] i s a seed; cbn; destruct (randomSplit seed); reflexivity. Qed.
Lemma raw_safe : forall f i s, Safe Root (GenSizedSuchThat_Root_O_raw f i s).
Proof. intros f i s a out [seed H]; rewrite raw_execution in H; inversion H; subst; econstructor; [reflexivity|constructor]. Qed.
Lemma public_execution : forall s a seed,
  Generators.run (@arbitrarySizeST nat Root GenSizedSuchThatRoot s) a seed = Some 0.
Proof. intros; apply raw_execution. Qed.
End CrossProducer.

Module CrossChecker.
Definition replacement : nat -> nat -> option bool := fun _ _ => Some true.
Inductive Checked : nat -> Prop := checked : Checked 0.
Inductive Root : nat -> Prop :=
| root : forall (DecOpt_Checked_I : nat -> nat -> option bool),
    DecOpt_Checked_I = replacement -> Checked 1 -> Root 0.
QuickChick Derive Explain Generator for (fun out => Root out).
Print GenSizedSuchThat_Root_O_raw.
Lemma raw_execution : forall f i s a seed,
  Generators.run (GenSizedSuchThat_Root_O_raw f i s) a seed = None.
Proof. intros [|f] i s a seed; reflexivity. Qed.
Lemma raw_safe : forall f i s, Safe Root (GenSizedSuchThat_Root_O_raw f i s).
Proof. intros f i s a out [seed H]; rewrite raw_execution in H; discriminate. Qed.
End CrossChecker.

Module CrossEnum.
Definition replacement : nat -> E (option nat) := fun _ => returnEnum (Some 1).
Inductive Leaf : nat -> Prop := leaf : Leaf 0.
Inductive Root : nat -> Prop :=
| root : forall (EnumSizedSuchThat_Leaf_O : nat -> E (option nat)) n,
    EnumSizedSuchThat_Leaf_O = replacement -> Leaf n -> Root n.
QuickChick Derive Explain Enumerator for (fun out => Root out).
Print EnumSizedSuchThat_Root_O_raw.
Lemma raw_execution : forall f i s a,
  Enumerators.run (EnumSizedSuchThat_Root_O_raw f i s) a = retLazyList (Some 0).
Proof. intros [|f] i s a; reflexivity. Qed.
End CrossEnum.

Module ReservedPrefixes.
Definition replacement : nat -> nat -> nat -> G (option nat) := fun _ _ _ => returnGen (Some 0).
Inductive Empty : nat -> Prop :=
| step : forall (qc_recursive qc_recursive0 qc_recursive_call : nat -> nat -> nat -> G (option nat)) n,
    qc_recursive = replacement -> qc_recursive0 = replacement -> qc_recursive_call = replacement ->
    Empty n -> Empty (S n).
QuickChick Derive Explain Generator for (fun out => Empty out).
Print GenSizedSuchThat_Empty_O_raw.
Lemma raw_execution : forall f i s a seed,
  Generators.run (GenSizedSuchThat_Empty_O_raw f i s) a seed = None.
Proof.
  induction f as [|f IH]; intros i [|s] a seed; cbn; try reflexivity.
  destruct (randomSplit seed) as [seed1 seed2].
  rewrite (IH i (Nat.sub s 0) a seed1); reflexivity.
Qed.
End ReservedPrefixes.

Module OrdinaryLocals.
Inductive Copy : nat -> nat -> Prop := copy : forall rec qc_recursive,
  qc_recursive = rec -> Copy rec qc_recursive.
QuickChick Derive Generator for (fun out => Copy rec out).
Lemma raw_execution : forall f i s rec a seed,
  Generators.run (GenSizedSuchThat_Copy_IO_raw f i s rec) a seed = Some rec.
Proof. intros [|f] i s rec a seed; reflexivity. Qed.
Lemma raw_safe : forall f i s rec, Safe (Copy rec) (GenSizedSuchThat_Copy_IO_raw f i s rec).
Proof. intros f i s rec a out [seed H]; rewrite raw_execution in H; inversion H; subst; constructor; reflexivity. Qed.
End OrdinaryLocals.

Module MutualDatatype.
Inductive A := mkA : B -> A
with B := b0 : B | mkB : A -> B.
Inductive Root : A -> Prop := root : forall a, Root a.
QuickChick Derive Explain Generator for (fun out => Root out).
Print GenSized_A__raw.
Lemma fuel_zero_left : forall i s a seed,
  Generators.run (GenSized_A__raw 0 i s) a seed = mkA b0.
Proof.
  intros; cbn.
  repeat match goal with
  | |- context [randomSplit ?seed] => destruct (randomSplit seed); cbn
  | |- context [if ?b then _ else _] => destruct b; cbn
  end; reflexivity.
Qed.
Lemma fuel_zero_right : forall i s a seed,
  Generators.run (GenSized_B__raw 0 i s) a seed = b0.
Proof.
  intros; cbn.
  repeat match goal with
  | |- context [randomSplit ?seed] => destruct (randomSplit seed); cbn
  | |- context [if ?b then _ else _] => destruct b; cbn
  end; reflexivity.
Qed.
End MutualDatatype.

Print Assumptions EnumSelf.raw_execution.
Print Assumptions EnumSelf.excludes_some.
Print Assumptions MutualProducer.both_execution.
Print Assumptions MutualProducer.raw_safe.
Print Assumptions MutualChecker.both_not_true.
Print Assumptions MutualEnum.both_execution.
Print Assumptions CrossProducer.raw_execution.
Print Assumptions CrossProducer.raw_safe.
Print Assumptions CrossProducer.public_execution.
Print Assumptions CrossChecker.raw_execution.
Print Assumptions CrossChecker.raw_safe.
Print Assumptions CrossEnum.raw_execution.
Print Assumptions ReservedPrefixes.raw_execution.
Print Assumptions OrdinaryLocals.raw_execution.
Print Assumptions OrdinaryLocals.raw_safe.
Print Assumptions MutualDatatype.fuel_zero_left.
Print Assumptions MutualDatatype.fuel_zero_right.
