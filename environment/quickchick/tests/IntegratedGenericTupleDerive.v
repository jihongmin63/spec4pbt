From QuickChick Require Import QuickChick.
From Followup Require Import IntegratedGenericInput.
Section Derive.
Variables (A B : Type) (r : FunctionRef A B) (x : A) (s : nat).
QuickChick Derive Generator for (fun '(o,t) => R_apply A B r x s o t).
End Derive.
