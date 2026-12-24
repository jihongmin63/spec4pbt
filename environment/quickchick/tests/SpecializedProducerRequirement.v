From QuickChick Require Import QuickChick.
From Coq Require Import List.
Set Universe Polymorphism.
Inductive Item : Set := item : bool -> Item.
(* The generic relation needs an unconstrained dictionary only after its
   formal type parameter is specialized at a constrained call site. *)
Inductive Any (A : Set) : A -> Prop := any : forall x, Any A x.
Inductive Direct : Item -> Prop := direct : forall x, Any Item x -> Direct x.
QuickChick Derive Generator for (fun x => Direct x).
Inductive NestedItem : Set := nestedItem : nat -> NestedItem.
Inductive Nested : list NestedItem -> Prop := nested : forall xs, Any (list NestedItem) xs -> Nested xs.
QuickChick Derive Generator for (fun xs => Nested xs).

Print Assumptions GenSizedSuchThatDirect.
Print Assumptions GenSizedSuchThatNested.

Inductive AliasItem : Set := aliasItem : bool -> AliasItem.
Definition Alias := AliasItem.
Inductive Aliased : Alias -> Prop := aliased : forall x, Any Alias x -> Aliased x.
QuickChick Derive Generator for (fun x => Aliased x).
Print Assumptions GenSizedSuchThatAliased.

Inductive Forwarded (A : Set) : A -> Prop := forwarded : forall x, Any A x -> Forwarded A x.
Inductive TransitiveItem : Set := transitiveItem : bool -> TransitiveItem.
Inductive Transitive : TransitiveItem -> Prop :=
| transitive : forall x, Forwarded TransitiveItem x -> Transitive x.
QuickChick Derive Generator for (fun x => Transitive x).
Print Assumptions GenSizedSuchThatTransitive.
