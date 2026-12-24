From QuickChick Require Import QuickChick.
From Coq Require Import String List.
Inductive Identifier : Set := identifier : string -> Identifier.
Definition Name := Identifier.
Definition Names := list Name.
Inductive AnyName : Name -> Prop := anyName : forall n, AnyName n.
QuickChick Derive Generator for (fun n => AnyName n).
Inductive AnyNames : Names -> Prop := anyNames : forall ns, AnyNames ns.
QuickChick Derive Generator for (fun ns => AnyNames ns).
Definition AliasedList (A : Set) := list A.
Inductive AnyAliasedList : AliasedList Name -> Prop :=
| anyAliasedList : forall ns, AnyAliasedList ns.
QuickChick Derive Generator for (fun ns => AnyAliasedList ns).
