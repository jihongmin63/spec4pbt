From QuickChick Require Import QuickChick.
From Coq Require Import List.
Unset Elimination Schemes.
Inductive A : Set := a1 : B -> A | a2 : list A -> A
with B : Set := b1 : C -> B | b2 : list B -> B
with C : Set := c1 : A -> C.
Inductive Any (T : Set) : T -> Prop := any : forall x, Any T x.
Inductive Root : A -> Prop := root : forall x, Any A x -> Root x.
QuickChick Derive Generator for (fun x => Root x).
Print Assumptions GenSizedSuchThatRoot.
