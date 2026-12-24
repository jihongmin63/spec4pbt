From QuickChick Require Import QuickChick.

(* A premise names the result of a computation that evaluates on an open
   argument. The generator continues with the evaluated field, while the next
   premise still uses the name, so completeness has to equate both. *)
Fixpoint twice (n : nat) : nat := match n with O => O | S m => S (S (twice m)) end.
Definition widen (n : nat) : option nat := Some (twice n).
Inductive Next : nat -> nat -> option nat -> Prop :=
| next_value : forall a n, Next a n (Some (a + n))
| next_none : forall a n, Next a n None.
Inductive Last : nat -> option nat -> option nat -> Prop :=
| last_value : forall a n, Last a (Some n) (Some a)
| last_none : forall a, Last a None None.
Inductive Evaluated : nat -> option nat -> Prop :=
| evaluated : forall n a b c o r, widen n = Some a -> widen 1 = Some b -> widen 1 = Some c ->
    Next ((n - twice 1) * a + b) c o -> Last b o r -> Evaluated n r.

Section Derive.
Variable n : nat.
QuickChick Derive Generator for (fun r => Evaluated n r).
End Derive.
