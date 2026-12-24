(* Positive synthetic scaling regression: source inductives only; actual engine Derive. *)
From QuickChick Require Import QuickChick.
Set Universe Polymorphism.
Unset Implicit Arguments.

Inductive Cycle00 : nat -> nat -> Prop :=
| Base00 : forall n, Cycle00 n n
| Step00 : forall n result, Cycle01 n result -> Cycle00 n (S result)
with Cycle01 : nat -> nat -> Prop :=
| Base01 : forall n, Cycle01 n n
| Step01 : forall n result, Cycle02 n result -> Cycle01 n (S result)
with Cycle02 : nat -> nat -> Prop :=
| Base02 : forall n, Cycle02 n n
| Step02 : forall n result, Cycle03 n result -> Cycle02 n (S result)
with Cycle03 : nat -> nat -> Prop :=
| Base03 : forall n, Cycle03 n n
| Step03 : forall n result, Cycle04 n result -> Cycle03 n (S result)
with Cycle04 : nat -> nat -> Prop :=
| Base04 : forall n, Cycle04 n n
| Step04 : forall n result, Cycle05 n result -> Cycle04 n (S result)
with Cycle05 : nat -> nat -> Prop :=
| Base05 : forall n, Cycle05 n n
| Step05 : forall n result, Cycle06 n result -> Cycle05 n (S result)
with Cycle06 : nat -> nat -> Prop :=
| Base06 : forall n, Cycle06 n n
| Step06 : forall n result, Cycle07 n result -> Cycle06 n (S result)
with Cycle07 : nat -> nat -> Prop :=
| Base07 : forall n, Cycle07 n n
| Step07 : forall n result, Cycle08 n result -> Cycle07 n (S result)
with Cycle08 : nat -> nat -> Prop :=
| Base08 : forall n, Cycle08 n n
| Step08 : forall n result, Cycle09 n result -> Cycle08 n (S result)
with Cycle09 : nat -> nat -> Prop :=
| Base09 : forall n, Cycle09 n n
| Step09 : forall n result, Cycle10 n result -> Cycle09 n (S result)
with Cycle10 : nat -> nat -> Prop :=
| Base10 : forall n, Cycle10 n n
| Step10 : forall n result, Cycle11 n result -> Cycle10 n (S result)
with Cycle11 : nat -> nat -> Prop :=
| Base11 : forall n, Cycle11 n n
| Step11 : forall n result, Cycle12 n result -> Cycle11 n (S result)
with Cycle12 : nat -> nat -> Prop :=
| Base12 : forall n, Cycle12 n n
| Step12 : forall n result, Cycle13 n result -> Cycle12 n (S result)
with Cycle13 : nat -> nat -> Prop :=
| Base13 : forall n, Cycle13 n n
| Step13 : forall n result, Cycle14 n result -> Cycle13 n (S result)
with Cycle14 : nat -> nat -> Prop :=
| Base14 : forall n, Cycle14 n n
| Step14 : forall n result, Cycle15 n result -> Cycle14 n (S result)
with Cycle15 : nat -> nat -> Prop :=
| Base15 : forall n, Cycle15 n n
| Step15 : forall n result, Cycle16 n result -> Cycle15 n (S result)
with Cycle16 : nat -> nat -> Prop :=
| Base16 : forall n, Cycle16 n n
| Step16 : forall n result, Cycle17 n result -> Cycle16 n (S result)
with Cycle17 : nat -> nat -> Prop :=
| Base17 : forall n, Cycle17 n n
| Step17 : forall n result, Cycle18 n result -> Cycle17 n (S result)
with Cycle18 : nat -> nat -> Prop :=
| Base18 : forall n, Cycle18 n n
| Step18 : forall n result, Cycle19 n result -> Cycle18 n (S result)
with Cycle19 : nat -> nat -> Prop :=
| Base19 : forall n, Cycle19 n n
| Step19 : forall n result, Cycle20 n result -> Cycle19 n (S result)
with Cycle20 : nat -> nat -> Prop :=
| Base20 : forall n, Cycle20 n n
| Step20 : forall n result, Cycle21 n result -> Cycle20 n (S result)
with Cycle21 : nat -> nat -> Prop :=
| Base21 : forall n, Cycle21 n n
| Step21 : forall n result, Cycle22 n result -> Cycle21 n (S result)
with Cycle22 : nat -> nat -> Prop :=
| Base22 : forall n, Cycle22 n n
| Step22 : forall n result, Cycle23 n result -> Cycle22 n (S result)
with Cycle23 : nat -> nat -> Prop :=
| Base23 : forall n, Cycle23 n n
| Step23 : forall n result, Cycle24 n result -> Cycle23 n (S result)
with Cycle24 : nat -> nat -> Prop :=
| Base24 : forall n, Cycle24 n n
| Step24 : forall n result, Cycle25 n result -> Cycle24 n (S result)
with Cycle25 : nat -> nat -> Prop :=
| Base25 : forall n, Cycle25 n n
| Step25 : forall n result, Cycle26 n result -> Cycle25 n (S result)
with Cycle26 : nat -> nat -> Prop :=
| Base26 : forall n, Cycle26 n n
| Step26 : forall n result, Cycle27 n result -> Cycle26 n (S result)
with Cycle27 : nat -> nat -> Prop :=
| Base27 : forall n, Cycle27 n n
| Step27 : forall n result, Cycle28 n result -> Cycle27 n (S result)
with Cycle28 : nat -> nat -> Prop :=
| Base28 : forall n, Cycle28 n n
| Step28 : forall n result, Cycle29 n result -> Cycle28 n (S result)
with Cycle29 : nat -> nat -> Prop :=
| Base29 : forall n, Cycle29 n n
| Step29 : forall n result, Cycle30 n result -> Cycle29 n (S result)
with Cycle30 : nat -> nat -> Prop :=
| Base30 : forall n, Cycle30 n n
| Step30 : forall n result, Cycle31 n result -> Cycle30 n (S result)
with Cycle31 : nat -> nat -> Prop :=
| Base31 : forall n, Cycle31 n n
| Step31 : forall n result, Cycle32 n result -> Cycle31 n (S result)
with Cycle32 : nat -> nat -> Prop :=
| Base32 : forall n, Cycle32 n n
| Step32 : forall n result, Cycle33 n result -> Cycle32 n (S result)
with Cycle33 : nat -> nat -> Prop :=
| Base33 : forall n, Cycle33 n n
| Step33 : forall n result, Cycle34 n result -> Cycle33 n (S result)
with Cycle34 : nat -> nat -> Prop :=
| Base34 : forall n, Cycle34 n n
| Step34 : forall n result, Cycle35 n result -> Cycle34 n (S result)
with Cycle35 : nat -> nat -> Prop :=
| Base35 : forall n, Cycle35 n n
| Step35 : forall n result, Cycle36 n result -> Cycle35 n (S result)
with Cycle36 : nat -> nat -> Prop :=
| Base36 : forall n, Cycle36 n n
| Step36 : forall n result, Cycle37 n result -> Cycle36 n (S result)
with Cycle37 : nat -> nat -> Prop :=
| Base37 : forall n, Cycle37 n n
| Step37 : forall n result, Cycle38 n result -> Cycle37 n (S result)
with Cycle38 : nat -> nat -> Prop :=
| Base38 : forall n, Cycle38 n n
| Step38 : forall n result, Cycle39 n result -> Cycle38 n (S result)
with Cycle39 : nat -> nat -> Prop :=
| Base39 : forall n, Cycle39 n n
| Step39 : forall n result, Cycle40 n result -> Cycle39 n (S result)
with Cycle40 : nat -> nat -> Prop :=
| Base40 : forall n, Cycle40 n n
| Step40 : forall n result, Cycle41 n result -> Cycle40 n (S result)
with Cycle41 : nat -> nat -> Prop :=
| Base41 : forall n, Cycle41 n n
| Step41 : forall n result, Cycle42 n result -> Cycle41 n (S result)
with Cycle42 : nat -> nat -> Prop :=
| Base42 : forall n, Cycle42 n n
| Step42 : forall n result, Cycle43 n result -> Cycle42 n (S result)
with Cycle43 : nat -> nat -> Prop :=
| Base43 : forall n, Cycle43 n n
| Step43 : forall n result, Cycle44 n result -> Cycle43 n (S result)
with Cycle44 : nat -> nat -> Prop :=
| Base44 : forall n, Cycle44 n n
| Step44 : forall n result, Cycle45 n result -> Cycle44 n (S result)
with Cycle45 : nat -> nat -> Prop :=
| Base45 : forall n, Cycle45 n n
| Step45 : forall n result, Cycle46 n result -> Cycle45 n (S result)
with Cycle46 : nat -> nat -> Prop :=
| Base46 : forall n, Cycle46 n n
| Step46 : forall n result, Cycle47 n result -> Cycle46 n (S result)
with Cycle47 : nat -> nat -> Prop :=
| Base47 : forall n, Cycle47 n n
| Step47 : forall n result, Cycle48 n result -> Cycle47 n (S result)
with Cycle48 : nat -> nat -> Prop :=
| Base48 : forall n, Cycle48 n n
| Step48 : forall n result, Cycle49 n result -> Cycle48 n (S result)
with Cycle49 : nat -> nat -> Prop :=
| Base49 : forall n, Cycle49 n n
| Step49 : forall n result, Cycle50 n result -> Cycle49 n (S result)
with Cycle50 : nat -> nat -> Prop :=
| Base50 : forall n, Cycle50 n n
| Step50 : forall n result, Cycle51 n result -> Cycle50 n (S result)
with Cycle51 : nat -> nat -> Prop :=
| Base51 : forall n, Cycle51 n n
| Step51 : forall n result, Cycle52 n result -> Cycle51 n (S result)
with Cycle52 : nat -> nat -> Prop :=
| Base52 : forall n, Cycle52 n n
| Step52 : forall n result, Cycle53 n result -> Cycle52 n (S result)
with Cycle53 : nat -> nat -> Prop :=
| Base53 : forall n, Cycle53 n n
| Step53 : forall n result, Cycle54 n result -> Cycle53 n (S result)
with Cycle54 : nat -> nat -> Prop :=
| Base54 : forall n, Cycle54 n n
| Step54 : forall n result, Cycle55 n result -> Cycle54 n (S result)
with Cycle55 : nat -> nat -> Prop :=
| Base55 : forall n, Cycle55 n n
| Step55 : forall n result, Cycle56 n result -> Cycle55 n (S result)
with Cycle56 : nat -> nat -> Prop :=
| Base56 : forall n, Cycle56 n n
| Step56 : forall n result, Cycle57 n result -> Cycle56 n (S result)
with Cycle57 : nat -> nat -> Prop :=
| Base57 : forall n, Cycle57 n n
| Step57 : forall n result, Cycle58 n result -> Cycle57 n (S result)
with Cycle58 : nat -> nat -> Prop :=
| Base58 : forall n, Cycle58 n n
| Step58 : forall n result, Cycle59 n result -> Cycle58 n (S result)
with Cycle59 : nat -> nat -> Prop :=
| Base59 : forall n, Cycle59 n n
| Step59 : forall n result, Cycle60 n result -> Cycle59 n (S result)
with Cycle60 : nat -> nat -> Prop :=
| Base60 : forall n, Cycle60 n n
| Step60 : forall n result, Cycle61 n result -> Cycle60 n (S result)
with Cycle61 : nat -> nat -> Prop :=
| Base61 : forall n, Cycle61 n n
| Step61 : forall n result, Cycle62 n result -> Cycle61 n (S result)
with Cycle62 : nat -> nat -> Prop :=
| Base62 : forall n, Cycle62 n n
| Step62 : forall n result, Cycle63 n result -> Cycle62 n (S result)
with Cycle63 : nat -> nat -> Prop :=
| Base63 : forall n, Cycle63 n n
| Step63 : forall n result, Cycle64 n result -> Cycle63 n (S result)
with Cycle64 : nat -> nat -> Prop :=
| Base64 : forall n, Cycle64 n n
| Step64 : forall n result, Cycle65 n result -> Cycle64 n (S result)
with Cycle65 : nat -> nat -> Prop :=
| Base65 : forall n, Cycle65 n n
| Step65 : forall n result, Cycle66 n result -> Cycle65 n (S result)
with Cycle66 : nat -> nat -> Prop :=
| Base66 : forall n, Cycle66 n n
| Step66 : forall n result, Cycle67 n result -> Cycle66 n (S result)
with Cycle67 : nat -> nat -> Prop :=
| Base67 : forall n, Cycle67 n n
| Step67 : forall n result, Cycle68 n result -> Cycle67 n (S result)
with Cycle68 : nat -> nat -> Prop :=
| Base68 : forall n, Cycle68 n n
| Step68 : forall n result, Cycle69 n result -> Cycle68 n (S result)
with Cycle69 : nat -> nat -> Prop :=
| Base69 : forall n, Cycle69 n n
| Step69 : forall n result, Cycle70 n result -> Cycle69 n (S result)
with Cycle70 : nat -> nat -> Prop :=
| Base70 : forall n, Cycle70 n n
| Step70 : forall n result, Cycle71 n result -> Cycle70 n (S result)
with Cycle71 : nat -> nat -> Prop :=
| Base71 : forall n, Cycle71 n n
| Step71 : forall n result, Cycle72 n result -> Cycle71 n (S result)
with Cycle72 : nat -> nat -> Prop :=
| Base72 : forall n, Cycle72 n n
| Step72 : forall n result, Cycle73 n result -> Cycle72 n (S result)
with Cycle73 : nat -> nat -> Prop :=
| Base73 : forall n, Cycle73 n n
| Step73 : forall n result, Cycle74 n result -> Cycle73 n (S result)
with Cycle74 : nat -> nat -> Prop :=
| Base74 : forall n, Cycle74 n n
| Step74 : forall n result, Cycle75 n result -> Cycle74 n (S result)
with Cycle75 : nat -> nat -> Prop :=
| Base75 : forall n, Cycle75 n n
| Step75 : forall n result, Cycle76 n result -> Cycle75 n (S result)
with Cycle76 : nat -> nat -> Prop :=
| Base76 : forall n, Cycle76 n n
| Step76 : forall n result, Cycle77 n result -> Cycle76 n (S result)
with Cycle77 : nat -> nat -> Prop :=
| Base77 : forall n, Cycle77 n n
| Step77 : forall n result, Cycle78 n result -> Cycle77 n (S result)
with Cycle78 : nat -> nat -> Prop :=
| Base78 : forall n, Cycle78 n n
| Step78 : forall n result, Cycle79 n result -> Cycle78 n (S result)
with Cycle79 : nat -> nat -> Prop :=
| Base79 : forall n, Cycle79 n n
| Step79 : forall n result, Cycle80 n result -> Cycle79 n (S result)
with Cycle80 : nat -> nat -> Prop :=
| Base80 : forall n, Cycle80 n n
| Step80 : forall n result, Cycle81 n result -> Cycle80 n (S result)
with Cycle81 : nat -> nat -> Prop :=
| Base81 : forall n, Cycle81 n n
| Step81 : forall n result, Cycle82 n result -> Cycle81 n (S result)
with Cycle82 : nat -> nat -> Prop :=
| Base82 : forall n, Cycle82 n n
| Step82 : forall n result, Cycle83 n result -> Cycle82 n (S result)
with Cycle83 : nat -> nat -> Prop :=
| Base83 : forall n, Cycle83 n n
| Step83 : forall n result, Cycle00 n result -> Cycle83 n (S result).

QuickChick Derive (Generator, Correctness) for (fun result => Cycle00 0 result).
Check Correct_GenSizedSuchThatCycle00.
Print Assumptions Correct_GenSizedSuchThatCycle00.
