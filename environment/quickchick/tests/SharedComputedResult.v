From QuickChick Require Import QuickChick.

(* A rule reads the same computed value into two fields. The generator is
   rewritten with one equation, so completeness has to relate both fields
   before a call that uses one matches the premise that uses the other. *)
Definition width (n : nat) : option nat :=
  match n with O => None | S m => Some m end.
Inductive First : nat -> nat -> option nat -> Prop :=
| first_value : forall a n, First a n (Some (a + n))
| first_none : forall a n, First a n None.
Inductive Second : nat -> option nat -> option nat -> Prop :=
| second_value : forall b v r, First b v r -> Second b (Some v) r
| second_none : forall b, Second b None None.
Inductive Shared : nat -> option nat -> Prop :=
| shared : forall n a b o r, width n = Some a -> width n = Some b ->
    First b n o -> Second a o r -> Shared n r
| shared_none : forall n, width n = None -> Shared n None.

Section Derive.
Variable n : nat.
QuickChick Derive Generator for (fun r => Shared n r).
End Derive.
