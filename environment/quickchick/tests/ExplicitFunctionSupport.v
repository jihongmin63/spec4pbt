From QuickChick Require Import QuickChick.
Definition Token := nat -> nat.
#[local] Instance tokenGen : GenSized Token :=
 {| arbitrarySized := fun _ => returnGen (fun _ => 7) |}.
Typeclasses Opaque Token.
Inductive AnyToken : Token -> Prop := anyToken : forall t, AnyToken t.
QuickChick Derive Generator for (fun t => AnyToken t).
Print Assumptions GenSizedSuchThatAnyToken.
