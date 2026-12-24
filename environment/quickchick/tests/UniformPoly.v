From QuickChick Require Import QuickChick.
From Coq Require Import List.
Import ListNotations.
Set Universe Polymorphism.
Inductive Uniform (A : Type) : A -> A -> Prop := UI : forall x, Uniform A x x.
Section Probe.
Variable A : Type.
Variable x : A.
QuickChick Derive Generator for (fun y => Uniform A x y).
Set Printing Universes.
Print GenSizedSuchThatUniform.
End Probe.

Print Assumptions GenSizedSuchThatUniform.
