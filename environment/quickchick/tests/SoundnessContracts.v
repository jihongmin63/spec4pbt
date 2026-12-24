From QuickChick Require Import QuickChick.

Module Target.
Inductive Zero : nat -> Prop := zero : Zero 0.
QuickChick Derive (Generator, Soundness) for (fun out => Zero out).
Definition different : GenSizedSuchThat nat Zero :=
  {| arbitrarySizeST := fun _ => returnGen (Some 1) |}.
Fail Definition wrong_target : forall size,
  Safe Zero (@arbitrarySizeST nat Zero different size) :=
  Sound_GenSizedSuchThatZero.
Check Sound_GenSizedSuchThatZero.
End Target.

Module MissingChecker.
Definition Required (n : nat) : Prop := n = 0.
#[local] Instance unchecked (n : nat) : DecOpt (Required n) :=
  {| decOpt := fun _ => Some true |}.
Opaque Required.
Inductive Uses : nat -> nat -> Prop :=
| uses : forall n, Required n -> Uses n 0.
Fail QuickChick Derive (Generator, Soundness) for (fun out => Uses n out).
Fail Check GenSizedSuchThatUses.
Fail Check GenSizedSuchThat_Uses_IO_raw.
Fail Check GenSizedSuchThat_Uses_IO_sized.
Fail Check Sound_SCC.
Fail Definition leaked (n : nat) : GenSizedSuchThat nat (Uses n) :=
  ltac:(typeclasses eauto).
QuickChick Derive Generator for (fun out => Uses n out).
End MissingChecker.

Module RedundantMissingChecker.
Inductive Ready : Prop := ready.
#[local] Instance unchecked : DecOpt Ready :=
  {| decOpt := fun _ => Some true |}.
Inductive Uses : nat -> Prop := uses : Ready -> Uses 0.
Fail QuickChick Derive (Generator, Soundness) for (fun out => Uses out).
Fail Check GenSizedSuchThatUses.
End RedundantMissingChecker.

Module Rollback.
Inductive Copy : nat -> nat -> Prop := copy : forall n, Copy n n.
Set QuickChick Debug FailPublication.
Fail QuickChick Derive (Generator, Soundness) for (fun out => Copy n out).
Unset QuickChick Debug FailPublication.
Fail Check GenSizedSuchThatCopy.
Fail Check GenSizedSuchThat_Copy_IO_raw.
Fail Check Sound_GenSizedSuchThatCopy.
Fail Check Sound_SCC.
Section Inputs.
Variable n : nat.
QuickChick Derive (Generator, Soundness) for (fun out => Copy n out).
QuickChick Derive (Generator, Soundness) for (fun out => Copy n out).
End Inputs.
End Rollback.

Module Reordered.
Inductive Pair : nat -> nat -> Prop := pair_rule : forall n, Pair n (S n).
QuickChick Derive (Generator, Soundness) for (fun '(right_value, left_value) => Pair left_value right_value).
Definition actual : GenSizedSuchThat (nat * nat) (fun '(right_value,left_value) => Pair left_value right_value) := ltac:(typeclasses eauto).
End Reordered.

Module CheckerBridge.
Inductive Guard : nat -> Prop := guard : Guard 0.
Inductive Uses : nat -> nat -> Prop := uses : forall n, Guard n -> Uses n 0.
QuickChick Derive (Generator, Soundness) for (fun out => Uses n out).
Check SoundPos_DecOpt_Guard_I_raw.
End CheckerBridge.

Module ConstructorClashes.
(* A failed validation alternative can match the same input twice. This is
   the shape of the fixed Wasm instruction error alternatives. *)
Inductive Choice : Set :=
| c0 | c1 : nat -> Choice | c2 : nat -> nat -> Choice
| c3 : option nat -> Choice | c4 : list nat -> Choice
| c5 | c6 | c7 | c8 | c9 | c10 | c11.
Definition selected c := match c with c1 _ => true | _ => false end.
Definition rejected c := match c with c1 _ => false | _ => true end.
Inductive Scan : Choice -> nat -> Prop :=
| accepted : forall n, Scan (c1 n) n
| invalid : forall c, selected c = true -> rejected c = true -> Scan c 0.
Section Inputs.
Variable c : Choice.
QuickChick Derive (Generator, Soundness) for (fun out => Scan c out).
End Inputs.
End ConstructorClashes.
