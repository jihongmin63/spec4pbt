From QuickChick Require Import QuickChick.
From Coq Require Import List.
Import ListNotations.
Inductive Uniform (A : Set) : A -> A -> Prop := UI : forall x, Uniform A x x.
Section Probe.
Variable A : Set.
Variable x : A.
QuickChick Derive Generator for (fun y => Uniform A x y).
Print All.
End Probe.
