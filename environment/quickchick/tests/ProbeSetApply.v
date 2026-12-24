From QuickChick Require Import QuickChick.
Inductive FunctionRef : Set -> Set -> Set :=
| RefPair : FunctionRef (bool * bool) bool
| RefNat : FunctionRef nat nat.
Inductive Apply : forall A B : Set, FunctionRef A B -> A -> B -> Prop :=
| PairRule : forall x y, Apply (bool * bool) bool RefPair (x, y) (andb x y)
| NatRule : forall n, Apply nat nat RefNat n (S n).
Section Derive.
Variables (A B : Set) (r : FunctionRef A B) (input : A).
QuickChick Derive Generator for (fun output => Apply A B r input output).
End Derive.
