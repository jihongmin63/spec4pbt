From QuickChick Require Import QuickChick.
Set Universe Polymorphism.
Inductive Diag : Type -> Type -> nat -> Prop :=
| DiagRule : forall T, Diag T T 0.
Section Rigid.
Variables A B : Type.
Fail QuickChick Derive Generator for (fun n => Diag A B n).
End Rigid.
Inductive AnyRef : Type -> Type := Any : forall T, AnyRef T.
Inductive Narrow : forall T : Type, AnyRef T -> nat -> Prop :=
| NarrowRule : Narrow unit (Any unit) 0.
Section ArbitraryWitness.
Variables (T : Type) (r : AnyRef T).
Fail QuickChick Derive Generator for (fun n => Narrow T r n).
End ArbitraryWitness.
Inductive Rebound : forall T : Type, T -> T -> Prop :=
| ReboundRule : forall T x, Rebound T x x.
Section Flexible.
Variables (T : Type) (x : T).
QuickChick Derive Generator for (fun y => Rebound T x y).
End Flexible.
