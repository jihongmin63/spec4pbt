From QuickChick Require Import QuickChick.
Set Universe Polymorphism.
Set Primitive Projections.
Record Box (A : Type) := { unbox : A }.
Arguments unbox {A} _.
Inductive Project (A : Type) : Box A -> A -> Prop :=
| ProjectRule : forall b : Box A, Project A b (unbox b).
Section Derive.
Variables (A : Type) (b : Box A).
QuickChick Derive Generator for (fun output => Project A b output).
End Derive.
