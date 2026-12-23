From QuickChick Require Import QuickChick.
From Coq Require Import List.
Unset Elimination Schemes.
Inductive Rose : Set := rose : list Rose -> Rose.
Inductive Any (A : Set) : A -> Prop := any : forall x, Any A x.
Inductive Root : Rose -> Prop := root : forall x, Any Rose x -> Root x.
QuickChick Derive Generator for (fun x => Root x).
Print Assumptions GenSizedSuchThatRoot.
