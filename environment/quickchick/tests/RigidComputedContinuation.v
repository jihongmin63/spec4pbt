From QuickChick Require Import QuickChick.
From Coq Require Import List String.
Import ListNotations.
(* The family arity admits Type indices, but Invoke restricts constructor
   payload types to the monomorphic request domain. A transparent primitive
   is stuck on a record projection; both success and failure branches matter. *)
Inductive Request : Type -> Type := Ask : Request nat.
Set Universe Polymorphism.
Inductive Action (C : Type -> Type) : Type -> Type :=
| Return : forall A, A -> Action C A
| Invoke : forall A, C A -> Action C A
| Bind : forall A B, Action C A -> (A -> Action C B) -> Action C B
| OrElse : forall A, Action C A -> Action C A -> Action C A
| Unmatched : forall A, Action C A
| Raise : forall A, nat -> Action C A
| Fresh : Action C nat
| Choose : forall A, Action C A
| Negate : forall A, Action C A -> Action C unit.
Cumulative Record Operations (X : Type) := { display : X -> option string }.
Definition render {X} (ops : Operations X) (input : X) : Action Request string :=
  match display X ops input with Some s => @Return Request string s | None => @Raise Request string 3 end.
Unset Universe Polymorphism.
Monomorphic Inductive Rendered : forall X : Type, Operations X -> X -> list nat -> option (nat * string) -> nat -> string + nat -> nat -> Prop :=
| rendered : forall X ops input start s,
    render ops input = @Return Request string s -> Rendered X ops input [] None start (inl s) start
| skipped : forall X ops input start,
    render ops input = @Unmatched Request string -> Rendered X ops input [] None start (inr 0) start
| raised : forall X ops input start e,
    render ops input = @Raise Request string e -> Rendered X ops input [] None start (inr (S e)) start.
Set Universe Polymorphism.
Section Derive.
Variables (X : Type) (ops : Operations X) (input : X) (paths : list nat) (saved : option (nat * string)) (start : nat).
QuickChick Derive Generator for (fun '(output, final) => Rendered X ops input paths saved start output final).
End Derive.
Check GenSizedSuchThatRendered.
Print Assumptions GenSizedSuchThatRendered.
