From QuickChick Require Import QuickChick.
From Coq Require Import List ZArith.
Import ListNotations.
(* The result is an input, so the rule's list is compared with a field of it and
   the context names one list twice. The computed premise must be transported to
   the other name while its own result is still an open witness. *)
Definition slice (l : list nat) (a b : nat) : option (list nat) :=
  if Nat.leb (a + b) (length l) then Some (firstn b (skipn a l)) else None.
Inductive res := Ok (l : list nat) (n : option nat) (r : list nat) | Bad.
Inductive step : list (nat * nat) -> nat -> nat -> nat -> Prop :=
| step_c : forall l s, step l s 0 s.
Inductive sliced : list nat -> list nat * list nat * list nat -> nat -> option res -> nat -> Prop :=
| sliced_c : forall args v p p' r l l' s o s', v = (p, p', r) ->
    Nat.leb (length p) 100 = true ->
    slice args 0 (length p) = Some l ->
    Nat.leb (length p) 100 = true ->
    slice r 0 (length p) = Some l' ->
    Nat.eqb (length l) (length l') = true ->
    step (combine l l') s o s' ->
    sliced args v s (Some (Ok args None r)) s'.
Section S. Variables (a : list nat) (v : list nat * list nat * list nat) (s : nat) (o : option res).
QuickChick Derive Generator for (fun s' => sliced a v s o s').
End S.
