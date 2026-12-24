From QuickChick Require Import QuickChick.
Inductive SizedLet : forall n : nat, let count := n in nat -> Prop :=
| SizedLetRule : forall n, SizedLet n n.
Section Derive.
Variable n : nat.
QuickChick Derive Generator for (fun value => SizedLet n value).
End Derive.
