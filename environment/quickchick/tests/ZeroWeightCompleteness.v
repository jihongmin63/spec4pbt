From QuickChick Require Import QuickChick.
From Coq Require Import List.
Import ListNotations.
Inductive Weighted : nat -> Prop := retained : Weighted 0 | excluded : Weighted 1.
QuickChickWeights [(retained,1); (excluded,0)].
QuickChick Derive (Generator, Soundness) for (fun out => Weighted out).
Check Sound_GenSizedSuchThatWeighted.
QuickChick Derive (Generator, Correctness) for (fun out => Weighted out).
