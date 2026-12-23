From QuickChick Require Import QuickChick.
Inductive First (provider : GenSized nat) : nat -> Prop :=
| first_base : First provider 0
| first_step : forall n, Second provider n -> First provider (S n)
with Second (provider : GenSized nat) : nat -> Prop :=
| second_step : forall n, First provider n -> Second provider (S n).
Section Derive.
Variable provider : GenSized nat.
QuickChick Derive (Generator, Correctness) for (fun n => First provider n).
End Derive.
Print Assumptions Correct_GenSizedSuchThatFirst.
Check CorrectSizedST_GenSizedSuchThatFirst.
Print Assumptions CorrectSizedST_GenSizedSuchThatFirst.
