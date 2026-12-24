From QuickChick Require Import QuickChick.
#[local] Instance proof_equality_dec (n : nat) : Dec_Eq (n = n).
Proof. constructor. intros p q. left. exact (@dec_eq_uip nat _ n n p q). Defined.
Inductive NeedsIdentity (n : nat) (p q : n = n) : nat -> Prop :=
| checked_identity : p = q -> NeedsIdentity n p q 0.
Section Derive.
Variables (n : nat) (p q : n = n).
QuickChick Derive (Generator, Soundness) for (fun output => NeedsIdentity n p q output).
QuickChick Derive (Generator, Correctness) for (fun output => NeedsIdentity n p q output).
End Derive.
Print Assumptions proof_equality_dec.
