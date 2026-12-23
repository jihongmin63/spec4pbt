From QuickChick Require Import QuickChick.
From Coq Require Import List.
From Followup Require Import ComputedIndexedPayload.
Import ListNotations.
#[local] Instance show_bag : Show (Bag nat) := {| show value := match value with bag _ xs => show xs end |}.
QuickChickWith (updMaxSuccess stdArgs 100)
 (forAllMaybe (MkGen (fun n seed => run
   (@arbitrarySizeST (Bag nat) (fun value => Rel nat [1;2;3] value) _ 6) n seed))
  (fun value => match value with bag _ xs => Nat.eqb (length xs) 3 end)).
