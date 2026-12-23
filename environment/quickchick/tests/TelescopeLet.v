From QuickChick Require Import QuickChick.
Set Universe Polymorphism.

Inductive Remember (A : Type) (marker : nat) : A -> A -> Prop :=
| RememberRule : forall input,
    let saved := input in Remember A marker input saved.
Section Derive.
Variables (A : Type) (marker : nat) (input : A).
QuickChick Derive Generator for (fun output => Remember A marker input output).
End Derive.
