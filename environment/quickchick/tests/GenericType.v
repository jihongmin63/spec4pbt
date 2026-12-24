From QuickChick Require Import QuickChick.
From Coq Require Import List.
Import ListNotations.
Inductive FunctionRef : Type -> Type -> Type :=
| RefNat : FunctionRef nat nat
| RefBool : FunctionRef bool bool.
Inductive R_apply : forall A B : Type, FunctionRef A B -> A -> B -> Prop :=
| ApplyNat : forall n, R_apply nat nat RefNat n n
| ApplyBool : forall b, R_apply bool bool RefBool b b.
Print R_apply.
Section Probe.
Variables (A B : Type) (f : FunctionRef A B) (x : A).
QuickChick Derive Generator for (fun y => R_apply A B f x y).
Print All.
End Probe.

