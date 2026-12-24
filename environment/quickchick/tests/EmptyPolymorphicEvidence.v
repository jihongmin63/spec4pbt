From QuickChick Require Import QuickChick.
From Coq Require Import String.

(* A universe-polymorphic relation without constructors, used at Set. The
   certificate of the relation is stated at its own levels, so its evidence is
   eliminated instead of being converted to the premise of the caller. *)
Set Universe Polymorphism.
Inductive Event (A : Type) := Returned : A -> Event A | Thrown : nat -> Event A.
Inductive Outcome (A : Type) := Success : A -> Outcome A | Error : nat -> Outcome A.
Definition import {A} (e : Event A) : Outcome A :=
  match e with Returned _ v => Success _ v | Thrown _ n => Error _ n end.
Inductive Unbound (I O : Type) (name : string) (input : I) :
  nat -> Event O -> nat -> Prop := .
Unset Universe Polymorphism.

Inductive Call : bool -> nat -> Outcome bool -> nat -> Prop :=
| call_unmatched : forall s, Call true s (Error _ 0) s
| call_returned : forall b s e s' v,
    @Unbound (bool * nat) bool "f" (b, s) s e s' ->
    import e = Success _ v -> Call b s (Success _ v) s'
| call_thrown : forall b s e s' n,
    @Unbound (bool * nat) bool "f" (b, s) s e s' ->
    import e = Error _ n -> Call b s (Error _ n) s'.

Section Derive.
Variables (b : bool) (s : nat).
QuickChick Derive Generator for (fun '(o, s') => Call b s o s').
End Derive.
