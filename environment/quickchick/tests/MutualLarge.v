From QuickChick Require Import QuickChick.
From Coq Require Import NArith.
Inductive Even : nat -> nat -> Prop :=
| EZ : Even 0 0
| ES : forall n k, Odd n k -> Even (S n) (S k)
with Odd : nat -> nat -> Prop :=
| OZ : Odd 0 0
| OS : forall n k, Even n k -> Odd (S n) (S k).
Section Derive.
Variable n : nat.
QuickChick Derive Generator for (fun k => Even n k).
End Derive.
Definition large_input := N.to_nat 10002%N.
