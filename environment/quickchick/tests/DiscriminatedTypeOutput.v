From QuickChick Require Import QuickChick.
Inductive Discriminated : forall A : Type, A -> nat -> Prop :=
| natural : forall n, Discriminated nat n 0
| boolean : forall b, Discriminated bool b 1.
Section Open.
Variable A : Type.
QuickChick Derive Generator for (fun x => Discriminated A x 0).
End Open.
