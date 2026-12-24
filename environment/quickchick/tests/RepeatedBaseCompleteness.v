From QuickChick Require Import QuickChick.
From Coq Require Import List.
Import ListNotations.
Inductive BaseTag := tag_00 | tag_01 | tag_02 | tag_03 | tag_04 | tag_05 | tag_06 | tag_07 | tag_08 | tag_09 | tag_10 | tag_11 | tag_12 | tag_13 | tag_14 | tag_15.
Inductive RepeatedBase : BaseTag -> nat -> Prop :=
| base_00 : RepeatedBase tag_00 0
| base_01 : RepeatedBase tag_01 0
| base_02 : RepeatedBase tag_02 0
| base_03 : RepeatedBase tag_03 0
| base_04 : RepeatedBase tag_04 0
| base_05 : RepeatedBase tag_05 0
| base_06 : RepeatedBase tag_06 0
| base_07 : RepeatedBase tag_07 0
| base_08 : RepeatedBase tag_08 0
| base_09 : RepeatedBase tag_09 0
| base_10 : RepeatedBase tag_10 0
| base_11 : RepeatedBase tag_11 0
| base_12 : RepeatedBase tag_12 0
| base_13 : RepeatedBase tag_13 0
| base_14 : RepeatedBase tag_14 0
| base_15 : RepeatedBase tag_15 0
| again : forall tag n, RepeatedBase tag n -> RepeatedBase tag (S n).
QuickChickWeights [(base_00,size); (base_01,1); (base_02,size); (base_03,1); (base_04,size); (base_05,1); (base_06,size); (base_07,1); (base_08,size); (base_09,1); (base_10,size); (base_11,1); (base_12,size); (base_13,1); (base_14,size); (base_15,1)].
Section Derive.
Variable input : BaseTag.
QuickChick Derive (Generator, Correctness) for (fun out => RepeatedBase input out).
Check Monotone_zero.
Print Assumptions Correct_GenSizedSuchThatRepeatedBase.
End Derive.
