From QuickChick Require Import QuickChick.

(* A shared relation dependency is used twice at every level. The
   automatic source proof must retain the dependency graph instead of
   duplicating an entire preceding proof at each premise occurrence. *)
Inductive Relay0 : nat -> nat -> Prop :=
| Relay0_step : forall start, Relay0 start (S start).

Inductive Relay1 : nat -> nat -> Prop :=
| Relay1_step : forall start middle finish,
    Relay0 start middle -> Relay0 middle finish -> Relay1 start finish.

Inductive Relay2 : nat -> nat -> Prop :=
| Relay2_step : forall start middle finish,
    Relay1 start middle -> Relay1 middle finish -> Relay2 start finish.

Inductive Relay3 : nat -> nat -> Prop :=
| Relay3_step : forall start middle finish,
    Relay2 start middle -> Relay2 middle finish -> Relay3 start finish.

Inductive Relay4 : nat -> nat -> Prop :=
| Relay4_step : forall start middle finish,
    Relay3 start middle -> Relay3 middle finish -> Relay4 start finish.

Inductive Relay5 : nat -> nat -> Prop :=
| Relay5_step : forall start middle finish,
    Relay4 start middle -> Relay4 middle finish -> Relay5 start finish.

Inductive Relay6 : nat -> nat -> Prop :=
| Relay6_step : forall start middle finish,
    Relay5 start middle -> Relay5 middle finish -> Relay6 start finish.

Inductive Relay7 : nat -> nat -> Prop :=
| Relay7_step : forall start middle finish,
    Relay6 start middle -> Relay6 middle finish -> Relay7 start finish.

Inductive Relay8 : nat -> nat -> Prop :=
| Relay8_step : forall start middle finish,
    Relay7 start middle -> Relay7 middle finish -> Relay8 start finish.

Inductive Relay9 : nat -> nat -> Prop :=
| Relay9_step : forall start middle finish,
    Relay8 start middle -> Relay8 middle finish -> Relay9 start finish.

Inductive Relay10 : nat -> nat -> Prop :=
| Relay10_step : forall start middle finish,
    Relay9 start middle -> Relay9 middle finish -> Relay10 start finish.

Inductive Relay11 : nat -> nat -> Prop :=
| Relay11_step : forall start middle finish,
    Relay10 start middle -> Relay10 middle finish -> Relay11 start finish.

Inductive Relay12 : nat -> nat -> Prop :=
| Relay12_step : forall start middle finish,
    Relay11 start middle -> Relay11 middle finish -> Relay12 start finish.

Inductive Relay13 : nat -> nat -> Prop :=
| Relay13_step : forall start middle finish,
    Relay12 start middle -> Relay12 middle finish -> Relay13 start finish.

Inductive Relay14 : nat -> nat -> Prop :=
| Relay14_step : forall start middle finish,
    Relay13 start middle -> Relay13 middle finish -> Relay14 start finish.

Inductive Relay15 : nat -> nat -> Prop :=
| Relay15_step : forall start middle finish,
    Relay14 start middle -> Relay14 middle finish -> Relay15 start finish.

Inductive Relay16 : nat -> nat -> Prop :=
| Relay16_step : forall start middle finish,
    Relay15 start middle -> Relay15 middle finish -> Relay16 start finish.

Inductive Relay17 : nat -> nat -> Prop :=
| Relay17_step : forall start middle finish,
    Relay16 start middle -> Relay16 middle finish -> Relay17 start finish.

Inductive Relay18 : nat -> nat -> Prop :=
| Relay18_step : forall start middle finish,
    Relay17 start middle -> Relay17 middle finish -> Relay18 start finish.

Section Input.
Variable start : nat.
QuickChick Derive Generator for (fun finish => Relay18 start finish).
End Input.
