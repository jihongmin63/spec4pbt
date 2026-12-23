From QuickChick Require Import QuickChick.
From Coq Require Import List Bool Arith.
Set Universe Polymorphism.
(* Fixed research input: callback forwarding, dictionaries and state/outcome.
   This is a structure-preserving diagnostic, not a full translated spec. *)
Record ValueOps (A : Type) := MkOps { observe : A -> bool }.
Inductive Outcome (B : Type) := Success : B -> Outcome B | Failure : nat -> Outcome B.
Arguments Success {B} _.
Arguments Failure {B} _.
Inductive FunctionRef : Type -> Type -> Type :=
| RefId : forall A, ValueOps A -> FunctionRef A A
| RefNatBool : FunctionRef nat bool
| RefForward : forall A B, FunctionRef A B -> FunctionRef A B.
Polymorphic Inductive R_apply@{u +} : forall (A B : Type@{u}), FunctionRef A B -> A -> nat -> Outcome B -> nat -> Prop :=
| ApplyId : forall A ops x s, R_apply A A (RefId A ops) x s (Success x) s
| ApplyNatBool : forall n s, R_apply nat bool RefNatBool n s (Success (Nat.eqb n 0)) (S s)
| ApplyForward : forall A B r x s o t, R_apply A B r x s o t ->
    R_apply A B (RefForward A B r) x s o t.
Inductive Call : Type -> Type :=
| ApplyReference : forall A B, FunctionRef A B -> A -> Call B.
Polymorphic Inductive R_call@{u +} : forall (B : Type@{u}), Call B -> nat -> Outcome B -> nat -> Prop :=
| CallApply : forall A B r x s o t, R_apply A B r x s o t ->
    R_call B (ApplyReference A B r x) s o t.
Definition opsNat := MkOps nat (fun n => Nat.eqb n 0).
Definition opsBool := MkOps bool (fun b => b).
Fail Definition mismatched : FunctionRef nat bool := RefId nat opsNat.
Print FunctionRef.
Print R_apply.
Print Assumptions R_apply.
