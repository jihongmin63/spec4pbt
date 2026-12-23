From QuickChick Require Import QuickChick.
From Coq Require Import List.

(* [update_item] is a bare alias of [add_item]. The relation parser reads such
   an alias through, so the generator computes with [add_item] while the
   evidence of a rule still mentions [update_item]. *)
Inductive Action (A : Type) : Type :=
| Return : A -> Action A | Unmatched | Raise : nat -> Action A.
Arguments Return {A}. Arguments Unmatched {A}. Arguments Raise {A}.
Definition add_item (x : option nat) (l : list nat) : Action (list nat) :=
  match x with Some n => Return (n :: l) | None => Raise 3 end.
Definition insert_item := add_item.
Definition update_item := insert_item.
Inductive Updated : option nat -> list nat -> list nat + nat -> Prop :=
| updated : forall x l r, update_item x l = Return r -> Updated x l (inl r)
| skipped : forall x l, update_item x l = Unmatched -> Updated x l (inr 0)
| raised : forall x l e, update_item x l = Raise e -> Updated x l (inr (S e)).

Section Derive.
Variables (x : option nat) (l : list nat).
QuickChick Derive Generator for (fun output => Updated x l output).
End Derive.
