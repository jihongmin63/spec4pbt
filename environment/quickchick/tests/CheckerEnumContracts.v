From QuickChick Require Import QuickChick.
From Coq Require Import List.
(* A checker must distinguish an incomplete search from a completed negative search. *)
Inductive ExistsLarger : nat -> Prop := witness : forall n k, n < k -> ExistsLarger n.
QuickChick Derive Checker for (ExistsLarger n).
Goal @decOpt (ExistsLarger 0) _ 0 = None.
Proof. vm_compute. reflexivity. Qed.
Goal @decOpt (ExistsLarger 0) _ 4 = Some true.
Proof. vm_compute. reflexivity. Qed.
Print DecOptExistsLarger.
Print Assumptions DecOptExistsLarger.

(* A recursive enumerator carries its own class dictionaries exactly once. *)
Inductive Color := Red | Green.
Inductive HasList : nat -> Prop := hasList : forall n (xs : list Color), List.length xs = n -> HasList n.
QuickChick Derive Checker for (HasList n).
Goal @decOpt (HasList 2) _ 5 = Some true.
Proof. reflexivity. Qed.
Print Assumptions DecOptHasList.
Fail Definition leaked_color_enum : EnumSized Color := ltac:(typeclasses eauto).
