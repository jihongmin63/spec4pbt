From QuickChick Require Import QuickChick.
From Coq Require Import List.
Import ListNotations.
From Followup Require Import ParameterizedResultOutput.

(* Both calls are deterministic, so every sampling size must hit. Execution
   evidence only. *)
#[local] Instance show_result (A : Type) : Show (result A * nat) := {| show r := show (snd r) |}.
Definition scan_ok (r : result (bag (entry nat bool)) * nat) := match r with
  | (Done (Bag [Entry 9 true; Entry 9 true]), 4) => true | _ => false end.
Definition call_ok (r : result (list nat) * nat) := match r with
  | (Done [9; 9], 4) => true | _ => false end.
Definition hits {A : Type} (g : G (option A)) (ok : A -> bool) : G bool :=
  MkGen (fun n seed => match run g n seed with Some a => ok a | None => false end).
QuickChickWith (updMaxSuccess stdArgs 100)
  (forAll (MkGen (fun n seed => run (hits (MkGen (fun n seed => run (@arbitrarySizeST _
    (fun '(outcome, s) => scan nat bool [true] 9 true 3 outcome s) _ 8) n seed)) scan_ok) n seed)) (fun b : bool => b)).
QuickChickWith (updMaxSuccess stdArgs 100)
  (forAll (MkGen (fun n seed => run (hits (MkGen (fun n seed => run (@arbitrarySizeST _
    (fun '(outcome, s) => call 9 true outcome s) _ 8) n seed)) call_ok) n seed)) (fun b : bool => b)).
