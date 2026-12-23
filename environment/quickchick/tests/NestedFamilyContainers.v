From QuickChick Require Import QuickChick.
From Coq Require Import List.
Set Universe Polymorphism.
Unset Elimination Schemes.
Inductive Envelope (A : Set) : Set := envelope : option (list (bool * A)) -> Envelope A.
Inductive Value : Set :=
| atom : bool -> Value
| nested : list (nat * list Value) -> Value
| packed : Envelope Value -> Value.
Inductive Any (A : Set) : A -> Prop := any : forall x, Any A x.
Inductive Root : Value -> Prop := root : forall x, Any Value x -> Root x.
QuickChick Derive Generator for (fun x => Root x).
Print Assumptions GenSizedSuchThatRoot.
