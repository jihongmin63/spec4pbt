From QuickChick Require Import QuickChick.
From Coq Require Import List.
Import ListNotations.

(* The output [p] is drawn as raw data and then tested and split. The rule also
   mentions a part of it with the same type. Its completeness witness is the
   value that the rule returns, not any value that passes the first test. *)
Definition key (_ : unit) : nat := 1.
Inductive prog := Empty | Snoc (p : prog) (n : nat) | Semi (p : prog).
Inductive outcome := Ok (l : list nat) | Err | Unmatched.
Inductive after : prog -> nat -> outcome -> nat -> outcome -> nat -> Prop :=
| after_ok : forall p n l s, after p n (Ok l) s (Ok (app l [n])) s
| after_err : forall p n s, after p n Err s Err s.
Inductive flat : prog -> nat -> outcome -> nat -> Prop :=
| flat_exec : forall p k s o f, key tt = k -> flat_branch p k s o f -> flat p s o f
with flat_branch : prog -> nat -> nat -> outcome -> nat -> Prop :=
| flat_snoc : forall p k s q n o f o' f', key tt = k ->
    (match p with Snoc _ _ => true | _ => false end) = true ->
    p = Snoc q n -> flat q s o f -> after p n o f o' f' ->
    flat_branch p k s o' f'
| flat_unmatched : forall p k s, key tt = k ->
    (match p with Snoc _ _ => true | _ => false end) = false ->
    flat_branch p k s Unmatched s.
Section S. Variables (s : nat).
QuickChick Derive Generator for (fun '(p, o, f) => flat p s o f).
End S.
