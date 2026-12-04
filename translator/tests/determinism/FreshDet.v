From Coq Require Import NArith.
From Coq Require Import String List.
From ALCoq Require Import Execution Values.
From P4Spec Require Import Spec Automation.
Import ListNotations. Open Scope string_scope.
Open Scope N_scope.

Example saved_output_final_state :
 Paths_eval 0 (Paths_paths tt) None {| next_fresh := 0 |}
   (Success "FRESH__0") {| next_fresh := 2 |}.
Proof.
 replay.
Qed.
Print Assumptions saved_output_final_state.
