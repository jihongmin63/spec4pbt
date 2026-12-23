From QuickChick Require Import QuickChick.
From Coq Require Import String.

Module FiniteData.
Inductive Payload := number : nat -> Payload | flag : bool -> Payload | empty.
Inductive Any : Payload -> Prop := any : forall x, Any x.
QuickChick Derive (Generator, Correctness) for (fun x => Any x).
Check Correct_GenSizedSuchThatAny.
Print Assumptions Correct_GenSizedSuchThatAny.
End FiniteData.

Module RecursiveData.
Inductive Tree := leaf | fork : Tree -> Tree -> Tree.
Inductive Any : Tree -> Prop := any : forall x, Any x.
QuickChick Derive (Generator, Correctness) for (fun x => Any x).
Check Correct_GenSizedSuchThatAny.
Print Assumptions Correct_GenSizedSuchThatAny.
End RecursiveData.

Module StringData.
Inductive Any : string -> Prop := any : forall x, Any x.
QuickChick Derive (Generator, Correctness) for (fun x => Any x).
Check Correct_GenSizedSuchThatAny.
Print Assumptions Correct_GenSizedSuchThatAny.
End StringData.
Module PrimitiveRecord.
Record Entry := { entry_kind : bool; entry_location : string; entry_detail : string }.
Inductive AnyEntry : Entry -> Prop := any_entry : forall value, AnyEntry value.
QuickChick Derive (Generator, Correctness) for (fun value => AnyEntry value).
Print Assumptions Correct_GenSizedSuchThatAnyEntry.
End PrimitiveRecord.
