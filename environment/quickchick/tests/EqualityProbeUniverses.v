From QuickChick Require Import QuickChick.
From Coq Require Import List.
Set Universe Polymorphism.
Unset Elimination Schemes.
Inductive Tree : Set := leaf | branch : list Tree -> Tree.
Inductive Wrapper : Set := wrap : list Tree -> Wrapper.
Inductive Box (A : Type) : Type := box : A -> Box A.
Class Operations (A : Type) := { operation : A -> A }.
#[global] Instance wrapper_ops : Operations Wrapper := {| operation := fun x => x |}.
Declare ML Module "coq-quickchick-equality-probe-universes".
Goal True. equality_probe_universes. exact I. Qed.
Inductive Same : Wrapper -> Wrapper -> bool -> Prop := same : forall x y, x = y -> Same x y true.
Section Test. Variables x y : Wrapper.
QuickChick Derive (Generator, Correctness) for (fun b => Same x y b).
End Test.
Print Assumptions Correct_GenSizedSuchThatSame.
Inductive BoxSame : Box nat -> Box nat -> bool -> Prop :=
| boxSame : forall x y, x = y -> BoxSame x y true.
Section PolyTest. Variables x y : Box nat.
QuickChick Derive (Generator, Correctness) for (fun b => BoxSame x y b).
End PolyTest.
Print Assumptions Correct_GenSizedSuchThatBoxSame.
