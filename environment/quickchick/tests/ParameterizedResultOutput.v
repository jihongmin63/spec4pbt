From QuickChick Require Import QuickChick.
From Coq Require Import List.
Import ListNotations.

(* A premise result such as [Done v] is an output even when its constructor
   carries a type built from type indices that are already fixed, as in
   [@Done (bag (entry K V)) v]. Guessing [v] before the call would leave only
   coincidental hits. K and V are indices here, not uniform parameters. *)
Inductive result (A : Type) := Done : A -> result A | Skip : result A.
Arguments Done {A} _.
Arguments Skip {A}.
Inductive entry (K V : Set) : Set := Entry : K -> V -> entry K V.
Arguments Entry {K V} _ _.
Inductive bag (A : Set) : Set := Bag : list A -> bag A.
Arguments Bag {A} _.

Inductive step : forall K V : Set, bool -> K -> V -> nat -> result (bag (entry K V)) -> nat -> Prop :=
| step_done : forall K V k v s, step K V true k v s (Done (Bag [Entry k v; Entry k v])) (S s)
| step_skip : forall K V k v s, step K V false k v s Skip s.

Inductive scan : forall K V : Set, list bool -> K -> V -> nat -> result (bag (entry K V)) -> nat -> Prop :=
| scan_nil : forall K V k v s, scan K V [] k v s Skip s
| scan_hit : forall K V b bs k v s value s',
    step K V b k v s (Done value) s' -> scan K V (b :: bs) k v s (Done value) s'
| scan_next : forall K V b bs k v s middle outcome s',
    step K V b k v s Skip middle -> scan K V bs k v middle outcome s' ->
    scan K V (b :: bs) k v s outcome s'.

Inductive call : nat -> bool -> result (list nat) -> nat -> Prop :=
| call_done : forall k v (value : bag (entry nat bool)) s,
    scan nat bool [false; true] k v 3 (Done value) s ->
    call k v (Done [k; k]) s.

Section Call.
Variables (k : nat) (v : bool).
QuickChick Derive Generator for (fun '(outcome, s) => call k v outcome s).
End Call.
Section Scan.
Variables (K V : Set) (bs : list bool) (k : K) (v : V) (s : nat).
QuickChick Derive Generator for (fun '(outcome, s') => scan K V bs k v s outcome s').
End Scan.
