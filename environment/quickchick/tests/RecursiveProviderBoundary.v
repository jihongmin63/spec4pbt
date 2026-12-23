From QuickChick Require Import QuickChick.
From Coq Require Import List String.
Set Universe Polymorphism.
Unset Elimination Schemes.
Module Supported.
Inductive Value : Set := atom : bool -> Value | array : list Value -> Value | object : list Field -> Value
with Field : Set := field : string -> Value -> Field.
Inductive Any (A : Set) : A -> Prop := any : forall x, Any A x.
Inductive Root : Value -> Prop := root : forall x, Any Value x -> Root x.
QuickChick Derive (Generator, Soundness) for (fun x => Root x).
Check Sound_GenSizedSuchThatRoot.
Print Assumptions Sound_GenSizedSuchThatRoot.
End Supported.
Module SupportedFamily.
Inductive Value : Set := atom : bool -> Value | array : list Value -> Value | object : list Field -> Value
with Field : Set := field : string -> Value -> Field.
Inductive Any (A : Set) : A -> Prop := any : forall x, Any A x.
Inductive Root : Value -> Prop := root : forall x, Any Value x -> Root x.
QuickChick Derive (Generator, Correctness) for (fun x => Root x).
Check Correct_GenSizedSuchThatRoot.
Print Assumptions Correct_GenSizedSuchThatRoot.
End SupportedFamily.
