From QuickChick Require Import QuickChick.
From Coq Require Import List.
Definition ClosedAlias := list nat.
Definition ParamAlias (A : Set) := list A.
Inductive Ref : Set -> Set -> Type :=
| ClosedRef : Ref ClosedAlias nat
| ParamRef : forall A : Set, Ref (ParamAlias A) (list A).
Inductive Apply : forall A B : Set, Ref A B -> A -> B -> Prop :=
| ClosedRule : forall xs, Apply (list nat) nat ClosedRef xs (length xs)
| ParamRule : forall A xs, Apply (list A) (ParamAlias A) (ParamRef A) xs xs.
Section Derive.
Variables (A B : Set) (reference : Ref A B) (input : A).
QuickChick Derive Generator for (fun output => Apply A B reference input output).
End Derive.

(* An alias used as a binder type must keep its class lookup head, including
   aliases to arrows and aliases nested under a type constructor. *)
Module AliasDictionaries.
Definition Token := nat -> nat.
#[local] Instance tokenGen : GenSized Token :=
  {| arbitrarySized := fun _ => returnGen (fun _ => 7) |}.
Typeclasses Opaque Token.
Inductive AnyToken : Token -> Prop := anyToken : forall t, AnyToken t.
QuickChick Derive Generator for (fun t => AnyToken t).
Goal True.
  let generator := eval cbv beta iota zeta delta - [tokenGen] in GenSizedSuchThatAnyToken in
  lazymatch generator with
  | context [tokenGen] => exact I
  | _ => fail "the alias-specific GenSized dictionary was lost"
  end.
Qed.
Definition Tokens (A : Type) := A -> nat.
#[local] Instance tokensGen (A : Type) : GenSized (Tokens A) :=
  {| arbitrarySized := fun _ => returnGen (fun _ => 11) |}.
Typeclasses Opaque Tokens.
Inductive AnyTokens (A : Type) : Tokens A -> Prop := anyTokens : forall t, AnyTokens A t.
Section Parameterized.
Variable A : Type.
QuickChick Derive Generator for (fun t => AnyTokens A t).
End Parameterized.
Goal True.
  let generator := eval cbv beta iota zeta delta - [tokensGen] in (@GenSizedSuchThatAnyTokens nat) in
  lazymatch generator with
  | context [@tokensGen] => exact I
  | _ => fail "the parameterized alias-specific GenSized dictionary was lost"
  end.
Qed.
Inductive AnyTokenList : list Token -> Prop :=
| anyTokenList : forall ts, AnyTokenList ts.
QuickChick Derive Generator for (fun ts => AnyTokenList ts).
Definition Counter := nat.
#[local] Instance counterEq : Dec_Eq Counter := Dec_eq_nat.
Typeclasses Opaque Counter.
Inductive SameCounter : Counter -> Counter -> bool -> Prop :=
| sameCounter : forall n, SameCounter n n true.
Section EqualityAlias.
Variables left right : Counter.
QuickChick Derive Generator for (fun b => SameCounter left right b).
End EqualityAlias.
Goal True.
  let generator := eval cbv beta iota zeta delta - [counterEq] in (@GenSizedSuchThatSameCounter 0 1) in
  lazymatch generator with
  | context [counterEq] => exact I
  | _ => fail "the alias-specific Dec_Eq dictionary was lost"
  end.
Qed.
End AliasDictionaries.

(* An explicit dictionary takes precedence even when its alias body is outside
   the scheduler IR. Looking inside the body before lookup breaks this case. *)
Module ComputedAliasDictionary.
Definition Token := (fix family (n : nat) : Set :=
  match n with O => nat | S n => family n end) O.
#[local] Instance tokenGen : GenSized Token :=
 {| arbitrarySized := fun _ => returnGen (0 : Token) |}.
Typeclasses Opaque Token.
Inductive AnyToken : Token -> Prop := anyToken : forall t, AnyToken t.
QuickChick Derive Generator for (fun t => AnyToken t).
Goal True.
 let generator := eval cbv beta iota zeta delta - [tokenGen] in GenSizedSuchThatAnyToken in
 lazymatch generator with
 | context [tokenGen] => exact I
 | _ => fail "the supplied computed-alias dictionary was lost"
 end.
Qed.
End ComputedAliasDictionary.
