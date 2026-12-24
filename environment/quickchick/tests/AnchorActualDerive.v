From QuickChick Require Import QuickChick.
Inductive Anchor : forall A : Type, A -> Prop := here : forall A x, Anchor A x.
Section Open.
Variable A : Type.
QuickChick Derive Generator for (fun x => Anchor A x).
End Open.
