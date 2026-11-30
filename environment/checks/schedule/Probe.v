From QuickChick Require Import QuickChick.
From Coq Require Import List.
Import ListNotations.
Inductive Zero : nat -> Prop := ZeroIntro : Zero 0.
Inductive Edge : nat -> nat -> Prop := EdgeIntro : forall n, Edge n (S n).
Inductive Tagged : nat -> list nat -> Prop := TaggedIntro : forall n, Tagged n [n].
Record Input := mkInput { head : nat; tail : list nat }.
#[global] Instance ShowInput : Show Input :=
  {| show := fun i => show (head i, tail i) |}.
Inductive Mixed : Input -> Prop := MixedIntro : forall n es,
  Zero n -> Tagged n (n :: es) -> Mixed (mkInput n es).
Theorem reorder : forall x y, Edge x y -> Zero x -> true = true.
Proof.
  quickchick 2.
  Extraction "Reorder.ml" theorem.
  intros; reflexivity.
Qed.
Theorem whole : forall n xs, Zero n -> Tagged n xs -> true = true.
Proof.
  quickchick 2.
  Extraction "Whole.ml" theorem.
  intros; reflexivity.
Qed.
Theorem mixed : forall x, Mixed x -> true = true.
Proof.
  quickchick 2.
  Extraction "Mixed.ml" theorem.
  intros; reflexivity.
Qed.
