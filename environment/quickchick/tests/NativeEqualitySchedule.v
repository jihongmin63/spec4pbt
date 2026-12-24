From QuickChick Require Import QuickChick.
From Coq Require Import List NArith.
Set Universe Polymorphism.
Unset Elimination Schemes.
Cumulative Inductive Bag (A : Type) : Type := BagValue : list A -> Bag A.
Inductive Tree : Set := Node : list Forest -> Tree
with Forest : Set := Leaf : Tree -> Forest | Empty : Forest.
Set Elimination Schemes.
Inductive CompareBag : Bag N -> Bag N -> nat -> Prop :=
| BagRule : forall x y, x = y -> CompareBag x y 0.
Inductive CompareTree : Tree -> Tree -> nat -> Prop :=
| TreeRule : forall x y, x = y -> CompareTree x y 0.
Section DeriveBag.
Variables x y : Bag N.
QuickChick Derive Generator for (fun output => CompareBag x y output).
End DeriveBag.
Section DeriveTree.
Variables x y : Tree.
QuickChick Derive Generator for (fun output => CompareTree x y output).
End DeriveTree.

(* The availability probe must publish no helper or hint. *)
Fail Check Bag_rec.
Fail Check Tree_rec.
Fail Definition leaked_equality : Dec_Eq Tree := ltac:(typeclasses eauto).
