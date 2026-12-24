From QuickChick Require Import QuickChick.
From Coq Require Import NArith.
Module Higher.
Universe upper.
Constraint Set < upper.
Inductive Box (A : Type@{upper}) : Type@{upper} := box : A -> Box A.
Inductive Any : Box N -> Prop := any : forall value, Any value.
QuickChick Derive (Generator, Correctness) for (fun output => Any output).
Print Assumptions Correct_GenSizedSuchThatAny.
End Higher.
