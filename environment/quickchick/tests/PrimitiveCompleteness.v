From QuickChick Require Import QuickChick.
From Coq Require Import NArith ZArith List.
Inductive PrimitiveBundle := bundle : N -> Z -> list bool -> PrimitiveBundle.
Inductive AnyBundle : PrimitiveBundle -> Prop := any_bundle : forall value, AnyBundle value.
QuickChick Derive (Generator, Correctness) for (fun output => AnyBundle output).
Check Correct_GenSizedSuchThatAnyBundle.
Print Assumptions Correct_GenSizedSuchThatAnyBundle.
