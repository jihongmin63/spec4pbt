From QuickChick Require Import QuickChick.
From Coq Require Import List ZArith.
Record ValueOps (A : Type) := { equal_value : A -> A -> bool }.
Inductive Call : Type -> Type :=
| Reverse : forall X : Type, ValueOps X -> list X -> Call (list X)
| Constant : Z -> Call Z.
Inductive Execute : forall A : Type, Call A -> A -> Prop :=
| ReverseRule : forall X ops xs, Execute (list X) (Reverse X ops xs) (rev xs)
| ConstantRule : forall z, Execute Z (Constant z) z.
Section Derive.
Variables (A : Type) (c : Call A).
QuickChick Derive Generator for (fun output => Execute A c output).
End Derive.
