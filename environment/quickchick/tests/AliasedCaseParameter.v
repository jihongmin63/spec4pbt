From QuickChick Require Import QuickChick.
From Coq Require Import List String.
Import ListNotations.

(* A constructor field has an aliased element type, while the premise that
   tests the field is written with the type behind the alias. The executable
   and the premise are then convertible matches with different parameters. *)
Definition label := string.
Inductive view := View (name : string) (fields : list label).
Inductive shape := Enum (name : string) (fields : list label) | Other (n : nat).
Definition as_view (s : shape) : option view :=
  match s with Enum n fs => Some (View n fs) | Other _ => None end.
Inductive Empty_fields : shape -> option string -> Prop :=
| empty_fields : forall s v n (fs : list string),
    as_view s = Some v -> v = View n fs ->
    (match fs with _ :: _ => false | _ => true end) = true ->
    Empty_fields s (Some n)
| other_fields : forall s, Empty_fields s None.

Section Derive.
Variable s : shape.
QuickChick Derive Generator for (fun out => Empty_fields s out).
End Derive.
