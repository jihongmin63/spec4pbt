From QuickChick Require Import QuickChick.
Inductive Indexed : (nat -> nat) -> nat -> Prop := indexed : forall f, Indexed f 0.
QuickChick Derive (Generator, Soundness) for (fun out => Indexed f out).
Check Sound_GenSizedSuchThatIndexed.
QuickChick Derive (Generator, Correctness) for (fun out => Indexed f out).
