From QuickChick Require Import QuickChick.
From Coq Require Import List.
Unset Elimination Schemes.
Inductive Bag (A : Set) : Set := bag : list A -> Bag A.
Inductive Entry (K V : Set) : Set := entry : K -> V -> Entry K V.
Inductive Key : Set := key : nat -> Key.
Inductive Tree : Set := leaf | branch : Bag (Entry Key Tree) -> Tree.
Inductive Same : Bag (Entry Key Tree) -> Bag (Entry Key Tree) -> bool -> Prop :=
| same : forall x y, x = y -> Same x y true.
Section Derive.
Variables x y : Bag (Entry Key Tree).
QuickChick Derive Generator for (fun b => Same x y b).
End Derive.
