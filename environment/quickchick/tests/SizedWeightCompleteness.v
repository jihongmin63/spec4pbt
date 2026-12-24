From QuickChick Require Import QuickChick.
From Coq Require Import List.
Import ListNotations.

(* Large variable weight sums must use 1 <= S n directly. *)
Inductive SizedWeightChoice : nat -> Prop :=
| choice_00 : SizedWeightChoice 0
| choice_01 : SizedWeightChoice 1
| choice_02 : SizedWeightChoice 2
| choice_03 : SizedWeightChoice 3
| choice_04 : SizedWeightChoice 4
| choice_05 : SizedWeightChoice 5
| choice_06 : SizedWeightChoice 6
| choice_07 : SizedWeightChoice 7
| choice_08 : SizedWeightChoice 8
| choice_09 : SizedWeightChoice 9
| choice_10 : SizedWeightChoice 10
| choice_11 : SizedWeightChoice 11
| choice_12 : SizedWeightChoice 12
| choice_13 : SizedWeightChoice 13
| choice_14 : SizedWeightChoice 14
| choice_15 : SizedWeightChoice 15
| choice_16 : SizedWeightChoice 16
| choice_17 : SizedWeightChoice 17
| choice_18 : SizedWeightChoice 18
| choice_19 : SizedWeightChoice 19
| choice_20 : SizedWeightChoice 20
| choice_21 : SizedWeightChoice 21
| choice_22 : SizedWeightChoice 22
| choice_23 : SizedWeightChoice 23
| choice_24 : SizedWeightChoice 24
| choice_25 : SizedWeightChoice 25
| choice_26 : SizedWeightChoice 26
| choice_27 : SizedWeightChoice 27
| choice_28 : SizedWeightChoice 28
| choice_29 : SizedWeightChoice 29
| choice_30 : SizedWeightChoice 30
| choice_31 : SizedWeightChoice 31
| choice_32 : SizedWeightChoice 32
| choice_33 : SizedWeightChoice 33
| choice_34 : SizedWeightChoice 34
| choice_35 : SizedWeightChoice 35
| choice_36 : SizedWeightChoice 36
| choice_37 : SizedWeightChoice 37
| choice_38 : SizedWeightChoice 38
| choice_39 : SizedWeightChoice 39
| choice_40 : SizedWeightChoice 40
| choice_41 : SizedWeightChoice 41
| choice_42 : SizedWeightChoice 42
| choice_43 : SizedWeightChoice 43
| choice_44 : SizedWeightChoice 44
| choice_45 : SizedWeightChoice 45
| choice_46 : SizedWeightChoice 46
| choice_47 : SizedWeightChoice 47
| choice_48 : SizedWeightChoice 48
| choice_49 : SizedWeightChoice 49
| choice_50 : SizedWeightChoice 50
| choice_51 : SizedWeightChoice 51
| choice_52 : SizedWeightChoice 52
| choice_53 : SizedWeightChoice 53
| choice_54 : SizedWeightChoice 54
| choice_55 : SizedWeightChoice 55
| choice_56 : SizedWeightChoice 56
| choice_57 : SizedWeightChoice 57
| choice_58 : SizedWeightChoice 58
| choice_59 : SizedWeightChoice 59
| choice_60 : SizedWeightChoice 60
| choice_61 : SizedWeightChoice 61
| choice_62 : SizedWeightChoice 62
| choice_63 : SizedWeightChoice 63.
QuickChickWeights [(choice_00,size); (choice_01,size); (choice_02,size); (choice_03,size); (choice_04,size); (choice_05,size); (choice_06,size); (choice_07,size); (choice_08,size); (choice_09,size); (choice_10,size); (choice_11,size); (choice_12,size); (choice_13,size); (choice_14,size); (choice_15,size); (choice_16,size); (choice_17,size); (choice_18,size); (choice_19,size); (choice_20,size); (choice_21,size); (choice_22,size); (choice_23,size); (choice_24,size); (choice_25,size); (choice_26,size); (choice_27,size); (choice_28,size); (choice_29,size); (choice_30,size); (choice_31,size); (choice_32,size); (choice_33,size); (choice_34,size); (choice_35,size); (choice_36,size); (choice_37,size); (choice_38,size); (choice_39,size); (choice_40,size); (choice_41,size); (choice_42,size); (choice_43,size); (choice_44,size); (choice_45,size); (choice_46,size); (choice_47,size); (choice_48,size); (choice_49,size); (choice_50,size); (choice_51,size); (choice_52,size); (choice_53,size); (choice_54,size); (choice_55,size); (choice_56,size); (choice_57,size); (choice_58,size); (choice_59,size); (choice_60,size); (choice_61,size); (choice_62,size); (choice_63,size)].
QuickChick Derive (Generator, Correctness) for (fun out => SizedWeightChoice out).
Print Assumptions Correct_GenSizedSuchThatSizedWeightChoice.
