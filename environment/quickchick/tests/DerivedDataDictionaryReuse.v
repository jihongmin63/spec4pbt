From QuickChick Require Import QuickChick.
From Coq Require Import List.
Inductive Item : Set := item : bool -> Item.
Inductive Single : Item -> Prop := single : forall x, Single x.
QuickChick Derive Generator for (fun x => Single x).
(* A later derivation reuses the automatically derived data dictionary. *)
Inductive Batch : list Item -> Prop := batch : forall xs, Batch xs.
QuickChick Derive Generator for (fun xs => Batch xs).
