From QuickChick Require Import QuickChick.
From Coq Require Import List.
Import ListNotations.
Record ValueOps (A : Type) := { equal_value : A -> A -> bool }.
Inductive FunctionRef : Type -> Type -> Type := Identity : forall A, FunctionRef A A.
Inductive Apply : forall A B : Type, FunctionRef A B -> A -> B -> Prop :=
| IdentityRule : forall A x, Apply A A (Identity A) x x
with Map : forall X Y : Type, ValueOps X -> FunctionRef X Y -> list X -> list Y -> Prop :=
| MapNil : forall X Y ops r, Map X Y ops r [] []
| MapCons : forall X Y ops r x xs y ys,
    Apply X Y r x y -> Map X Y ops r xs ys -> Map X Y ops r (x :: xs) (y :: ys).
Section Derive.
Variables (X Y : Type) (ops : ValueOps X) (r : FunctionRef X Y) (xs : list X).
QuickChick Derive Generator for (fun ys => Map X Y ops r xs ys).
End Derive.
