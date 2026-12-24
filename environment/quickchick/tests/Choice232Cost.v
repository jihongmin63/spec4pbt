(* Diagnostic source input only: 232 source-ordered branches, eight independent universes and value providers. Actual engine Derive and exact public certificate audit. *)
From QuickChick Require Import QuickChick.
Set Universe Polymorphism.
Unset Implicit Arguments.
Section Source.
Universes u0 u1 u2 u3 u4 u5 u6 u7.
Context (T0 : Type@{u0}).
Context (T1 : Type@{u1}).
Context (T2 : Type@{u2}).
Context (T3 : Type@{u3}).
Context (T4 : Type@{u4}).
Context (T5 : Type@{u5}).
Context (T6 : Type@{u6}).
Context (T7 : Type@{u7}).
Inductive Choice232 : nat -> Prop :=
| Branch000 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 0
| Branch001 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 1
| Branch002 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 2
| Branch003 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 3
| Branch004 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 4
| Branch005 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 5
| Branch006 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 6
| Branch007 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 7
| Branch008 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 8
| Branch009 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 9
| Branch010 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 10
| Branch011 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 11
| Branch012 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 12
| Branch013 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 13
| Branch014 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 14
| Branch015 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 15
| Branch016 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 16
| Branch017 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 17
| Branch018 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 18
| Branch019 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 19
| Branch020 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 20
| Branch021 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 21
| Branch022 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 22
| Branch023 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 23
| Branch024 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 24
| Branch025 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 25
| Branch026 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 26
| Branch027 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 27
| Branch028 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 28
| Branch029 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 29
| Branch030 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 30
| Branch031 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 31
| Branch032 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 32
| Branch033 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 33
| Branch034 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 34
| Branch035 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 35
| Branch036 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 36
| Branch037 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 37
| Branch038 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 38
| Branch039 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 39
| Branch040 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 40
| Branch041 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 41
| Branch042 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 42
| Branch043 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 43
| Branch044 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 44
| Branch045 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 45
| Branch046 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 46
| Branch047 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 47
| Branch048 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 48
| Branch049 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 49
| Branch050 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 50
| Branch051 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 51
| Branch052 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 52
| Branch053 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 53
| Branch054 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 54
| Branch055 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 55
| Branch056 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 56
| Branch057 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 57
| Branch058 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 58
| Branch059 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 59
| Branch060 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 60
| Branch061 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 61
| Branch062 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 62
| Branch063 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 63
| Branch064 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 64
| Branch065 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 65
| Branch066 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 66
| Branch067 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 67
| Branch068 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 68
| Branch069 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 69
| Branch070 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 70
| Branch071 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 71
| Branch072 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 72
| Branch073 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 73
| Branch074 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 74
| Branch075 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 75
| Branch076 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 76
| Branch077 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 77
| Branch078 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 78
| Branch079 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 79
| Branch080 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 80
| Branch081 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 81
| Branch082 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 82
| Branch083 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 83
| Branch084 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 84
| Branch085 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 85
| Branch086 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 86
| Branch087 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 87
| Branch088 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 88
| Branch089 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 89
| Branch090 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 90
| Branch091 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 91
| Branch092 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 92
| Branch093 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 93
| Branch094 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 94
| Branch095 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 95
| Branch096 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 96
| Branch097 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 97
| Branch098 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 98
| Branch099 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 99
| Branch100 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 100
| Branch101 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 101
| Branch102 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 102
| Branch103 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 103
| Branch104 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 104
| Branch105 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 105
| Branch106 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 106
| Branch107 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 107
| Branch108 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 108
| Branch109 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 109
| Branch110 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 110
| Branch111 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 111
| Branch112 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 112
| Branch113 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 113
| Branch114 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 114
| Branch115 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 115
| Branch116 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 116
| Branch117 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 117
| Branch118 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 118
| Branch119 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 119
| Branch120 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 120
| Branch121 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 121
| Branch122 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 122
| Branch123 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 123
| Branch124 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 124
| Branch125 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 125
| Branch126 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 126
| Branch127 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 127
| Branch128 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 128
| Branch129 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 129
| Branch130 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 130
| Branch131 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 131
| Branch132 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 132
| Branch133 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 133
| Branch134 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 134
| Branch135 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 135
| Branch136 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 136
| Branch137 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 137
| Branch138 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 138
| Branch139 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 139
| Branch140 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 140
| Branch141 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 141
| Branch142 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 142
| Branch143 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 143
| Branch144 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 144
| Branch145 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 145
| Branch146 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 146
| Branch147 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 147
| Branch148 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 148
| Branch149 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 149
| Branch150 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 150
| Branch151 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 151
| Branch152 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 152
| Branch153 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 153
| Branch154 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 154
| Branch155 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 155
| Branch156 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 156
| Branch157 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 157
| Branch158 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 158
| Branch159 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 159
| Branch160 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 160
| Branch161 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 161
| Branch162 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 162
| Branch163 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 163
| Branch164 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 164
| Branch165 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 165
| Branch166 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 166
| Branch167 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 167
| Branch168 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 168
| Branch169 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 169
| Branch170 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 170
| Branch171 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 171
| Branch172 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 172
| Branch173 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 173
| Branch174 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 174
| Branch175 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 175
| Branch176 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 176
| Branch177 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 177
| Branch178 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 178
| Branch179 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 179
| Branch180 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 180
| Branch181 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 181
| Branch182 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 182
| Branch183 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 183
| Branch184 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 184
| Branch185 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 185
| Branch186 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 186
| Branch187 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 187
| Branch188 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 188
| Branch189 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 189
| Branch190 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 190
| Branch191 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 191
| Branch192 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 192
| Branch193 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 193
| Branch194 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 194
| Branch195 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 195
| Branch196 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 196
| Branch197 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 197
| Branch198 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 198
| Branch199 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 199
| Branch200 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 200
| Branch201 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 201
| Branch202 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 202
| Branch203 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 203
| Branch204 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 204
| Branch205 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 205
| Branch206 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 206
| Branch207 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 207
| Branch208 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 208
| Branch209 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 209
| Branch210 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 210
| Branch211 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 211
| Branch212 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 212
| Branch213 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 213
| Branch214 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 214
| Branch215 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 215
| Branch216 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 216
| Branch217 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 217
| Branch218 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 218
| Branch219 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 219
| Branch220 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 220
| Branch221 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 221
| Branch222 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 222
| Branch223 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 223
| Branch224 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 224
| Branch225 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 225
| Branch226 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 226
| Branch227 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 227
| Branch228 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 228
| Branch229 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 229
| Branch230 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 230
| Branch231 : forall (value0 : T0) (value1 : T1) (value2 : T2) (value3 : T3) (value4 : T4) (value5 : T5) (value6 : T6) (value7 : T7), Choice232 231.
End Source.
Section Derive.
Universes v0 v1 v2 v3 v4 v5 v6 v7.
Context (T0 : Type@{v0}) (T1 : Type@{v1}) (T2 : Type@{v2}) (T3 : Type@{v3}).
Context (T4 : Type@{v4}) (T5 : Type@{v5}) (T6 : Type@{v6}) (T7 : Type@{v7}).
QuickChick Derive (Generator, Correctness) for
  (fun result => @Choice232 T0 T1 T2 T3 T4 T5 T6 T7 result).
Check Correct_GenSizedSuchThatChoice232.
(* Inspect the emitted constructor-selection AST; provider internals are leaves. *)
Context (g0 : GenSized T0) (g1 : GenSized T1) (g2 : GenSized T2) (g3 : GenSized T3).
Context (g4 : GenSized T4) (g5 : GenSized T5) (g6 : GenSized T6) (g7 : GenSized T7).
Ltac selection_stats program :=
  lazymatch program with
  | @backtrack_pair _ _ _ ?left ?right =>
      let left := eval cbv beta iota zeta in (left tt) in
      let right := eval cbv beta iota zeta in (right tt) in
      let ls := selection_stats left in let rs := selection_stats right in
      lazymatch ls with (?lc,?ld) => lazymatch rs with (?rc,?rd) =>
        let count := eval compute in (lc + rc) in
        let depth := eval compute in (S (Nat.max ld rd)) in constr:((count,depth))
      end end
  | @thunkGen _ ?body => let body := eval cbv beta iota zeta in (body tt) in selection_stats body
  | _ => constr:((1,0))
  end.
Goal True.
  let program := eval cbv beta iota zeta delta [GenSizedSuchThat_Choice232_IIIIIIIIO_raw] in
    (@GenSizedSuchThat_Choice232_IIIIIIIIO_raw 0 0 0 T0 T1 T2 T3 T4 T5 T6 T7 g0 g1 g2 g3 g4 g5 g6 g7) in
  let stats := selection_stats program in
  lazymatch stats with
  | (232,8) => idtac "[qc-selection-ast] leaves=232 depth=8"; exact I
  | _ => fail "unexpected emitted selection spine" stats
  end.
Qed.
End Derive.
Print Assumptions Correct_GenSizedSuchThatChoice232.
