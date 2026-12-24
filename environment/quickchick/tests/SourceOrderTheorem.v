From QuickChick Require Import QuickChick.
From Followup Require Import SourceOrder.

(* The existing predicates stay fixed. The diagnostic must show only index 0
   and preserve Wide before Narrow, even though Narrow mentions fewer vars. *)
Goal forall x y, Width.Wide x y -> Width.Narrow x -> Width.Ordered x y.
  quickchick_schedules.
  Fail quickchick 5 1.
  quickchick 5 0.
  intros x y Hwide Hnarrow.
  exact (Width.width_ordered x y Hwide Hnarrow).
Qed.
