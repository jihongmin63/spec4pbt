From QuickChick Require Import QuickChick.
From Coq Require Import Arith List.
Import ListNotations.
Definition succ_option (n : nat) := Some (S n).
Inductive EqOutputs : nat -> nat -> Prop :=
| EqPlain : forall n y, S n = y -> EqOutputs n y
| EqSome : forall n y, succ_option n = Some y -> EqOutputs n y
| EqGuard : forall n, (match n with 0 => true | S _ => false end) = true -> EqOutputs n n.
Section Derive.
Variable n : nat.
QuickChick Derive Generator for (fun y => EqOutputs n y).
End Derive.
Unset Elimination Schemes.
Inductive Token := TokenValue : (nat -> nat) -> Token.
Set Elimination Schemes.
Definition no_token (n : nat) : option Token := None.
Inductive GroundNone : nat -> nat -> Prop :=
| GroundNoneRule : forall n, no_token n = None -> GroundNone n n.
Section DeriveNone.
Variable n : nat.
QuickChick Derive Generator for (fun y => GroundNone n y).
End DeriveNone.
Inductive Call : Type -> Type := Ask : Call nat.
Inductive Action (C : Type -> Type) (A : Type) : Type :=
| Return : A -> Action C A
| Bind : forall B, C B -> (B -> Action C A) -> Action C A
| Unmatched : Action C A.
Definition unmatched_action (n : nat) : Action Call nat := @Unmatched Call nat.
Inductive GroundAction : nat -> nat -> Prop :=
| GroundActionRule : forall n, unmatched_action n = @Unmatched Call nat -> GroundAction n n.
Section DeriveAction.
Variable n : nat.
QuickChick Derive Generator for (fun y => GroundAction n y).
End DeriveAction.
