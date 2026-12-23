From QuickChick Require Import QuickChick.
From Coq Require Import List.
Inductive Call : Type -> Type := Ask : Call nat.
Inductive Action (C : Type -> Type) : Type -> Type :=
| Return : forall A, A -> Action C A
| Unmatched : forall A, Action C A
| Raise : forall A, nat -> Action C A.
Definition computed (A : Type) (xs : list A) : Action Call (list A) := @Return Call (list A) xs.
Opaque computed.
Inductive Bag (A : Type) : Type := bag : list A -> Bag A.
Inductive Rel : forall A : Type, list A -> Bag A -> Prop :=
| rule : forall A xs ys, computed A xs = @Return Call (list A) ys -> Rel A xs (bag A ys).
Section Derive.
Variables (A : Type) (xs : list A).
QuickChick Derive Generator for (fun output => Rel A xs output).
End Derive.
