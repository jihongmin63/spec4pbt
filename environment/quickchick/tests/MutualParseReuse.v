From QuickChick Require Import QuickChick.
Inductive Node00 : nat -> nat -> Prop :=
| Base00 : forall n, Node00 n n
| Step00 : forall n result, Node01 n result -> Node00 n (S result)
with Node01 : nat -> nat -> Prop :=
| Base01 : forall n, Node01 n n
| Step01 : forall n result, Node02 n result -> Node01 n (S result)
with Node02 : nat -> nat -> Prop :=
| Base02 : forall n, Node02 n n
| Step02 : forall n result, Node03 n result -> Node02 n (S result)
with Node03 : nat -> nat -> Prop :=
| Base03 : forall n, Node03 n n
| Step03 : forall n result, Node04 n result -> Node03 n (S result)
with Node04 : nat -> nat -> Prop :=
| Base04 : forall n, Node04 n n
| Step04 : forall n result, Node05 n result -> Node04 n (S result)
with Node05 : nat -> nat -> Prop :=
| Base05 : forall n, Node05 n n
| Step05 : forall n result, Node06 n result -> Node05 n (S result)
with Node06 : nat -> nat -> Prop :=
| Base06 : forall n, Node06 n n
| Step06 : forall n result, Node07 n result -> Node06 n (S result)
with Node07 : nat -> nat -> Prop :=
| Base07 : forall n, Node07 n n
| Step07 : forall n result, Node08 n result -> Node07 n (S result)
with Node08 : nat -> nat -> Prop :=
| Base08 : forall n, Node08 n n
| Step08 : forall n result, Node09 n result -> Node08 n (S result)
with Node09 : nat -> nat -> Prop :=
| Base09 : forall n, Node09 n n
| Step09 : forall n result, Node10 n result -> Node09 n (S result)
with Node10 : nat -> nat -> Prop :=
| Base10 : forall n, Node10 n n
| Step10 : forall n result, Node11 n result -> Node10 n (S result)
with Node11 : nat -> nat -> Prop :=
| Base11 : forall n, Node11 n n
| Step11 : forall n result, Node12 n result -> Node11 n (S result)
with Node12 : nat -> nat -> Prop :=
| Base12 : forall n, Node12 n n
| Step12 : forall n result, Node13 n result -> Node12 n (S result)
with Node13 : nat -> nat -> Prop :=
| Base13 : forall n, Node13 n n
| Step13 : forall n result, Node14 n result -> Node13 n (S result)
with Node14 : nat -> nat -> Prop :=
| Base14 : forall n, Node14 n n
| Step14 : forall n result, Node15 n result -> Node14 n (S result)
with Node15 : nat -> nat -> Prop :=
| Base15 : forall n, Node15 n n
| Step15 : forall n result, Node16 n result -> Node15 n (S result)
with Node16 : nat -> nat -> Prop :=
| Base16 : forall n, Node16 n n
| Step16 : forall n result, Node17 n result -> Node16 n (S result)
with Node17 : nat -> nat -> Prop :=
| Base17 : forall n, Node17 n n
| Step17 : forall n result, Node18 n result -> Node17 n (S result)
with Node18 : nat -> nat -> Prop :=
| Base18 : forall n, Node18 n n
| Step18 : forall n result, Node19 n result -> Node18 n (S result)
with Node19 : nat -> nat -> Prop :=
| Base19 : forall n, Node19 n n
| Step19 : forall n result, Node20 n result -> Node19 n (S result)
with Node20 : nat -> nat -> Prop :=
| Base20 : forall n, Node20 n n
| Step20 : forall n result, Node21 n result -> Node20 n (S result)
with Node21 : nat -> nat -> Prop :=
| Base21 : forall n, Node21 n n
| Step21 : forall n result, Node22 n result -> Node21 n (S result)
with Node22 : nat -> nat -> Prop :=
| Base22 : forall n, Node22 n n
| Step22 : forall n result, Node23 n result -> Node22 n (S result)
with Node23 : nat -> nat -> Prop :=
| Base23 : forall n, Node23 n n
| Step23 : forall n result, Node00 n result -> Node23 n (S result).

Declare ML Module "coq-quickchick-mutual-parse-reuse".
Goal True. mutual_parse_reuse. exact I. Qed.
QuickChick Derive (Generator, Correctness) for (fun result => Node00 0 result).
Check Correct_GenSizedSuchThatNode00.
Print Assumptions Correct_GenSizedSuchThatNode00.
