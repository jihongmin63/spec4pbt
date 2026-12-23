From QuickChick Require Import QuickChick.
From Coq Require Import List.
Set Universe Polymorphism.
Inductive Action (A : Type) : Type :=
| Return : A -> Action A
| Unmatched : Action A.
Cumulative Record ValueOps (A : Type) := { equal_value : A -> A -> bool }.
Definition compute {A} (ops : ValueOps A) (xs : list A) : Action (list A) :=
  Return _ (filter (fun x => equal_value A ops x x) xs).
Unset Universe Polymorphism.
Monomorphic Inductive Executes : forall A : Type, ValueOps A -> list A -> list A -> Prop :=
| returned : forall A ops xs value,
    compute ops (map (fun x => x) xs) = Return _ value ->
    Executes A ops xs (map (fun x => x) value).
Set Universe Polymorphism.
Section Derive.
Variables (A : Type) (ops : ValueOps A) (xs : list A).
QuickChick Derive (Generator, Correctness) for (fun output => Executes A ops xs output).
End Derive.
Check Correct_GenSizedSuchThatExecutes.
Print Assumptions Correct_GenSizedSuchThatExecutes.
