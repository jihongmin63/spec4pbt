From QuickChick Require Import QuickChick.
From Coq Require Import List.
Set Universe Polymorphism.
Inductive Item00 : Set :=
| Stop00 : Item00
| Link00 : Item01 -> Item00
with Item01 : Set :=
| Stop01 : Item01
| Link01 : Item02 -> Item01
with Item02 : Set :=
| Stop02 : Item02
| Link02 : Item03 -> Item02
with Item03 : Set :=
| Stop03 : Item03
| Link03 : Item04 -> Item03
with Item04 : Set :=
| Stop04 : Item04
| Link04 : Item05 -> Item04
with Item05 : Set :=
| Stop05 : Item05
| Link05 : Item06 -> Item05
with Item06 : Set :=
| Stop06 : Item06
| Link06 : Item07 -> Item06
with Item07 : Set :=
| Stop07 : Item07
| Link07 : Item08 -> Item07
with Item08 : Set :=
| Stop08 : Item08
| Link08 : Item09 -> Item08
with Item09 : Set :=
| Stop09 : Item09
| Link09 : Item10 -> Item09
with Item10 : Set :=
| Stop10 : Item10
| Link10 : Item11 -> Item10
with Item11 : Set :=
| Stop11 : Item11
| Link11 : Item00 -> Item11.

Inductive FunctionField : Set := functionField : (nat -> nat) -> FunctionField.
Inductive Indexed : nat -> Set := indexed : forall n, Indexed n.
Declare ML Module "coq-quickchick-native-equality-reuse".
Goal True. native_equality_reuse. exact I. Qed.
Inductive Batch : list Item01 -> Prop := batch : forall xs, Batch xs.
QuickChick Derive (Generator, Correctness) for (fun xs => Batch xs).
Check Correct_GenSizedSuchThatBatch.
Print Assumptions Correct_GenSizedSuchThatBatch.
