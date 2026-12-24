From QuickChick Require Import QuickChick.
Unset Elimination Schemes.
Inductive Action (A : Type) : Type := Return : A -> Action A | Unmatched : Action A.
Definition inspect (n : nat) : Action nat := if Nat.eqb n 0 then Unmatched nat else Return nat n.
Inductive Ground : nat -> nat -> Prop := ground : forall n, inspect n = Unmatched nat -> Ground n 7.
Section Derive.
Variable n : nat.
QuickChick Derive Generator for (fun out => Ground n out).
End Derive.
