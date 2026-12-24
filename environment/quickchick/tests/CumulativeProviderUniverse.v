From QuickChick Require Import QuickChick.
From Coq Require Import List.
Set Universe Polymorphism.
Cumulative Inductive Container (A : Type) : Type :=
| ContainerValues : list A -> Container A.
Monomorphic Inductive ContainerSource : forall A : Type, Container A -> Prop :=
| ContainerSourceValue : forall A (value : Container A), ContainerSource A value.
Inductive SmallSource : nat -> Prop := SmallSourceZero : SmallSource 0.
Monomorphic Inductive ContainerUse : Container nat -> Prop :=
| ContainerUseValue : forall small value,
    SmallSource small -> ContainerSource nat value -> ContainerUse value.
QuickChick Derive Generator for (fun value => ContainerUse value).
