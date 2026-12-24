From QuickChick Require Import QuickChick.
From Coq Require Import Arith List ZArith.
Import ListNotations.
Inductive LetPremise : nat -> nat -> Prop :=
| LetRule : forall x y,
    (let f := fun v : nat => (S v : nat) in f x = y) -> LetPremise x y
| BareBeta : forall x y,
    ((fun xs : list nat => List.length xs) [x]) = y -> LetPremise x y.
Section Derive.
Variable x : nat.
QuickChick Derive Generator for (fun y => LetPremise x y).
End Derive.
Inductive ArityLet : forall n : nat, let count := n in nat -> Prop :=
| ArityLetRule : forall n, ArityLet n n.
Section DeriveArity.
Variable n : nat.
QuickChick Derive Generator for (fun y => ArityLet n y).
End DeriveArity.
Inductive TelescopeLet (A : Type) : A -> A -> Prop :=
| TelescopeRule : forall x, let saved := x in TelescopeLet A x saved.
Section DeriveTelescope.
Variables (A : Type) (x : A).
QuickChick Derive Generator for (fun y => TelescopeLet A x y).
End DeriveTelescope.
Inductive Call : Type -> Type := Ask : Call Z.
Inductive Action (C : Type -> Type) (A : Type) : Type :=
| Return : A -> Action C A
| Bind : forall B, C B -> (B -> Action C A) -> Action C A
| Unmatched : Action C A.
Definition return_action (z : Z) := @Return Call Z z.
Inductive ReturnPremise : Z -> Z -> Prop :=
| ReturnRule : forall x y,
    (let f := fun z : Z => return_action z in f x = @Return Call Z y) -> ReturnPremise x y.
Section DeriveReturn.
Variable z : Z.
QuickChick Derive Generator for (fun output => ReturnPremise z output).
End DeriveReturn.
