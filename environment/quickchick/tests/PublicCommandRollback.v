From QuickChick Require Import QuickChick.
From Coq Require Import List.
Unset Elimination Schemes.
Inductive Tree : Set := Node : list Tree -> Tree.
Inductive Same : Tree -> Tree -> nat -> Prop := same : forall x y, x = y -> Same x y 0.
Set QuickChick Debug FailPublication.
Fail QuickChick Derive Generator for (fun n => Same x y n).
Unset QuickChick Debug FailPublication.
Fail Check GenSizedSuchThatSame.
Fail Check GenSizedSuchThat_Same_IIO_raw.
Fail Check GenSizedSuchThat_Same_IIO_sized.
Fail Definition leaked_dictionary : Dec_Eq Tree := ltac:(typeclasses eauto).
Fail Definition leaked_generator (x y : Tree) : GenSizedSuchThat nat (fun n => Same x y n) := ltac:(typeclasses eauto).
Section Derive.
Variables x y : Tree.
QuickChick Derive Generator for (fun n => Same x y n).
QuickChick Derive Generator for (fun n => Same x y n).
End Derive.
Fail Definition private_dictionary : Dec_Eq Tree := ltac:(typeclasses eauto).
Definition after_section (x y : Tree) : G (option nat) :=
 @arbitrarySizeST nat (fun n => Same x y n) _ 4.
