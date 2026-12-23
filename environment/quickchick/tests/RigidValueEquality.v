From QuickChick Require Import QuickChick.
Inductive ValueDiag : nat -> nat -> nat -> Prop :=
| DiagRule : forall n, ValueDiag n n 0.
Section Derive.
Variables left_input right_input : nat.
QuickChick Derive Generator for (fun output => ValueDiag left_input right_input output).
End Derive.
Definition rejects_distinct : G bool :=
  bindGen (@arbitrarySizeST nat (fun output => ValueDiag 0 1 output) _ 2)
    (fun output => returnGen (match output with None => true | Some _ => false end)).
QuickChickWith (updMaxSuccess stdArgs 100) (forAll (MkGen (fun n seed => run rejects_distinct n seed)) (fun b => b)).
