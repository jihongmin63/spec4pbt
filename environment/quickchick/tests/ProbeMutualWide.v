From QuickChick Require Import QuickChick.
From Coq Require Import Arith List.
Import ListNotations.
Record ValueOps (A : Type) := { equal_value : A -> A -> bool }.
Inductive FunctionRef : Type -> Type -> Type := Identity : forall A, FunctionRef A A.
Inductive Apply : forall A B : Type, FunctionRef A B -> A -> B -> Prop :=
| IdentityRule : forall A x k, Wide 0 k -> Apply A A (Identity A) x x
with Map : forall X Y : Type, ValueOps X -> FunctionRef X Y -> list X -> list Y -> Prop :=
| MapNil : forall X Y ops r, Map X Y ops r [] []
| MapCons : forall X Y ops r x xs y ys,
    Apply X Y r x y -> Map X Y ops r xs ys -> Map X Y ops r (x :: xs) (y :: ys)
with Wide : nat -> nat -> Prop :=
| Wide0 : forall n, (n mod 16 = 0) -> Wide n 0
| Wide1 : forall n, (n mod 16 = 1) -> Wide n 1
| Wide2 : forall n, (n mod 16 = 2) -> Wide n 2
| Wide3 : forall n, (n mod 16 = 3) -> Wide n 3
| Wide4 : forall n, (n mod 16 = 4) -> Wide n 4
| Wide5 : forall n, (n mod 16 = 5) -> Wide n 5
| Wide6 : forall n, (n mod 16 = 6) -> Wide n 6
| Wide7 : forall n, (n mod 16 = 7) -> Wide n 7
| Wide8 : forall n, (n mod 16 = 8) -> Wide n 8
| Wide9 : forall n, (n mod 16 = 9) -> Wide n 9
| Wide10 : forall n, (n mod 16 = 10) -> Wide n 10
| Wide11 : forall n, (n mod 16 = 11) -> Wide n 11
| Wide12 : forall n, (n mod 16 = 12) -> Wide n 12
| Wide13 : forall n, (n mod 16 = 13) -> Wide n 13
| Wide14 : forall n, (n mod 16 = 14) -> Wide n 14
| Wide15 : forall n, (n mod 16 = 15) -> Wide n 15.
Section Derive.
Variables (X Y : Type) (ops : ValueOps X) (r : FunctionRef X Y) (xs : list X).
QuickChick Derive Generator for (fun ys => Map X Y ops r xs ys).
End Derive.
