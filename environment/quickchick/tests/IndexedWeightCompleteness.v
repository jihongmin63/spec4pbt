From QuickChick Require Import QuickChick.
From Coq Require Import List.
Import ListNotations.

(* Constructor-refined input cases with mixed constant/size weight sums. *)
Inductive WeightTag : Type :=
| tag_00
| tag_01
| tag_02
| tag_03
| tag_04
| tag_05
| tag_06
| tag_07
| tag_08
| tag_09
| tag_10
| tag_11
| tag_12
| tag_13
| tag_14
| tag_15
| tag_16
| tag_17
| tag_18
| tag_19
| tag_20
| tag_21
| tag_22
| tag_23
| tag_24
| tag_25
| tag_26
| tag_27
| tag_28
| tag_29
| tag_30
| tag_31.
Inductive IndexedWeightChoice : WeightTag -> nat -> Prop :=
| indexed_00 : IndexedWeightChoice tag_00 0
| indexed_01 : IndexedWeightChoice tag_01 1
| indexed_02 : IndexedWeightChoice tag_02 2
| indexed_03 : IndexedWeightChoice tag_03 3
| indexed_04 : IndexedWeightChoice tag_04 4
| indexed_05 : IndexedWeightChoice tag_05 5
| indexed_06 : IndexedWeightChoice tag_06 6
| indexed_07 : IndexedWeightChoice tag_07 7
| indexed_08 : IndexedWeightChoice tag_08 8
| indexed_09 : IndexedWeightChoice tag_09 9
| indexed_10 : IndexedWeightChoice tag_10 10
| indexed_11 : IndexedWeightChoice tag_11 11
| indexed_12 : IndexedWeightChoice tag_12 12
| indexed_13 : IndexedWeightChoice tag_13 13
| indexed_14 : IndexedWeightChoice tag_14 14
| indexed_15 : IndexedWeightChoice tag_15 15
| indexed_16 : IndexedWeightChoice tag_16 16
| indexed_17 : IndexedWeightChoice tag_17 17
| indexed_18 : IndexedWeightChoice tag_18 18
| indexed_19 : IndexedWeightChoice tag_19 19
| indexed_20 : IndexedWeightChoice tag_20 20
| indexed_21 : IndexedWeightChoice tag_21 21
| indexed_22 : IndexedWeightChoice tag_22 22
| indexed_23 : IndexedWeightChoice tag_23 23
| indexed_24 : IndexedWeightChoice tag_24 24
| indexed_25 : IndexedWeightChoice tag_25 25
| indexed_26 : IndexedWeightChoice tag_26 26
| indexed_27 : IndexedWeightChoice tag_27 27
| indexed_28 : IndexedWeightChoice tag_28 28
| indexed_29 : IndexedWeightChoice tag_29 29
| indexed_30 : IndexedWeightChoice tag_30 30
| indexed_31 : IndexedWeightChoice tag_31 31.
QuickChickWeights [(indexed_00,size); (indexed_01,1); (indexed_02,size); (indexed_03,1); (indexed_04,size); (indexed_05,1); (indexed_06,size); (indexed_07,1); (indexed_08,size); (indexed_09,1); (indexed_10,size); (indexed_11,1); (indexed_12,size); (indexed_13,1); (indexed_14,size); (indexed_15,1); (indexed_16,size); (indexed_17,1); (indexed_18,size); (indexed_19,1); (indexed_20,size); (indexed_21,1); (indexed_22,size); (indexed_23,1); (indexed_24,size); (indexed_25,1); (indexed_26,size); (indexed_27,1); (indexed_28,size); (indexed_29,1); (indexed_30,size); (indexed_31,1)].
Section Derive.
Variable input : WeightTag.
QuickChick Derive (Generator, Correctness) for (fun out => IndexedWeightChoice input out).
Print Assumptions Correct_GenSizedSuchThatIndexedWeightChoice.
End Derive.
