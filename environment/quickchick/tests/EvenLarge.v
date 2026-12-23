From QuickChick Require Import QuickChick.
From Coq Require Import NArith.
Inductive Even : nat -> nat -> Prop :=
| EZ : Even 0 0
| ES : forall n k, Even n k -> Even (S (S n)) (S k).
Section Derive.
Variable n : nat.
QuickChick Derive Generator for (fun k => Even n k).
End Derive.
Definition large_input := N.to_nat 20002%N.
