From QuickChick Require Import QuickChick.
From Coq Require Import List String.

(* A result family whose value indices are rigid at a computed match. The
   scrutinee must be generalized together with the indices of the family. *)
Inductive Request : Type -> Type := Ask : Request nat.
Inductive Action (C : Type -> Type) : Type -> Type :=
| Return : forall A, A -> Action C A
| Unmatched : forall A, Action C A
| Raise : forall A, nat -> Action C A.
Definition render (shown : option string) : Action Request string :=
  match shown with
  | Some s => @Return Request string s
  | None => @Raise Request string 3
  end.
Inductive Rendered : option string -> string + nat -> Prop :=
| rendered : forall shown s,
    render shown = @Return Request string s -> Rendered shown (inl s)
| skipped : forall shown,
    render shown = @Unmatched Request string -> Rendered shown (inr 0)
| raised : forall shown e,
    render shown = @Raise Request string e -> Rendered shown (inr (S e)).

Section Derive.
Variable shown : option string.
QuickChick Derive Generator for (fun output => Rendered shown output).
End Derive.
