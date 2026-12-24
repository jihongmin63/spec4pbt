From QuickChick Require Import QuickChick.
Inductive Input := node : nat -> Input.
Inductive Source : Input -> nat -> Prop := source : forall payload, Source (node payload) payload.
Inductive Pipeline : Input -> nat -> Prop :=
| pipeline : forall input payload output,
    input = node payload -> Source input output -> Pipeline input output.
Section Derive.
Variable input : Input.
QuickChick Derive (Generator, Correctness) for (fun output => Pipeline input output).
End Derive.
Print Assumptions Correct_GenSizedSuchThatPipeline.
