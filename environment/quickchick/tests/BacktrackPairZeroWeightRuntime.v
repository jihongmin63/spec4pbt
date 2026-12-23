From QuickChick Require Import QuickChick.
From Followup Require Import BacktrackPairZeroWeight.
QuickChickWith (updMaxSuccess stdArgs 1000)
 (forAllMaybe (MkGen (fun n r => run zero_tree n r)) (fun k => Nat.eqb k 7)).
