From QuickChick Require Import QuickChick.
Module Single.
Inductive Even : nat -> Prop := EZ : Even 0 | ES : forall n, Even n -> Even (S (S n)).
QuickChick Derive Generator for (fun n => Even n).
End Single.
Module Mutual.
Inductive Even : nat -> Prop := EZ : Even 0 | ES : forall n, Odd n -> Even (S n)
with Odd : nat -> Prop := OZ : Odd 0 | OS : forall n, Even n -> Odd (S n).
QuickChick Derive Generator for (fun n => Even n).
End Mutual.
(* Inspect the raw families themselves, including the fuel=0 arm. *)
Goal forall size seed, run (Single.GenSizedSuchThat_Even_O_raw 0 size size) size seed = Some 0.
Proof. reflexivity. Qed.
Goal forall size seed, run (Mutual.GenSizedSuchThat_Even_O_raw 0 size size) size seed = Some 0.
Proof. reflexivity. Qed.
Goal forall size seed, run (Mutual.GenSizedSuchThat_Odd_O_raw 0 size size) size seed = Some 0.
Proof. reflexivity. Qed.
