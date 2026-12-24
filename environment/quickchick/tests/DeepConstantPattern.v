From QuickChick Require Import QuickChick.
From Coq Require Import List String.
Import ListNotations.
Open Scope string_scope.
(* A string in a rule's output becomes one nested match per constructor. The
   certificates must accept this depth without treating it as a loop. *)
Inductive kind := First | Second | Third.
Inductive Entry : kind -> list (string * nat) -> Prop :=
| first : Entry First [("count", 1)]
| second : Entry Second [("size_in_bytes", 1); ("index", 2)]
| third : Entry Third [].
Inductive Uses : kind -> nat -> Prop :=
| uses : forall k, Entry k [("count", 1)] -> Uses k 1
| other : forall k, Entry k [("size_in_bytes", 1); ("index", 2)] -> Uses k 2.
Section Derive.
Variable k : kind.
QuickChick Derive Generator for (fun n => Uses k n).
End Derive.
