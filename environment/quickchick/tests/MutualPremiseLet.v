From QuickChick Require Import QuickChick.
Set Universe Polymorphism.
Unset Implicit Arguments.

(* A constructor definition supplies a recursive input; it is never an output
   to be sampled. One call per branch exposes an erroneous extra mode that
   additional calls or branches can accidentally make available. *)
Inductive LetHop : nat -> nat -> Prop :=
| LetHopHere : forall state, LetHop state state
| LetHopNext : forall state,
    let later := S state in
    forall result, LetShift later result -> LetHop state result
with LetShift : nat -> nat -> Prop :=
| LetShiftHere : forall state, LetShift state state
| LetShiftNext : forall state,
    let later := S state in
    forall result, LetHop later result -> LetShift state result.

Section Generate.
Context (state : nat).
QuickChick Derive Generator for (fun result => LetHop state result).
End Generate.

