From QuickChick Require Import QuickChick.
From Coq Require Import NArith.
From Followup Require Import EvenLarge MutualLarge.
QuickChickWith (updMaxSuccess stdArgs 5)
  (forAllMaybe (MkGen (fun n r => run
    (@arbitrarySizeST nat (fun k => EvenLarge.Even EvenLarge.large_input k) _
      (N.to_nat 10002%N)) n r))
    (fun k => Nat.eqb k (N.to_nat 10001%N))).
QuickChickWith (updMaxSuccess stdArgs 5)
  (forAllMaybe (MkGen (fun n r => run
    (@arbitrarySizeST nat (fun k => MutualLarge.Even MutualLarge.large_input k) _
      (N.to_nat 10003%N)) n r))
    (fun k => Nat.eqb k MutualLarge.large_input)).
