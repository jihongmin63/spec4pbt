From Coq Require Import NArith.
From Coq Require Import String List.
From ALCoq Require Import Execution Values.
From P4Spec Require Import Spec Automation.
Import ListNotations. Open Scope string_scope.
Open Scope N_scope.

Definition state n := {| next_fresh := n |}.
Example returned_continues : return_case_eval (return_case_paths tt) None (state 0) (Success 7) (state 2).
Proof. replay. Qed.
Example abort_stops : abort_case_eval (abort_case_paths tt) None (state 0) (Error (ExternalRaised (Abort "stub" "abort"))) (state 1).
Proof. replay. Qed.
Example thrown_miss_stops : thrown_case_eval (thrown_case_paths tt) None (state 0) (Error (ExternalRaised PublicUnmatch)) (state 1).
Proof. replay. Qed.
Example host_stops : host_case_eval (host_case_paths tt) None (state 0) (Error (HostRaised {| host_kind := HostInvalidArgument; host_location := "stub"; host_detail := "host" |})) (state 1).
Proof. replay. Qed.
Example callback_maps_inner_error : callback_case_eval (callback_case_paths tt) None (state 0) (Success 7) (state 2).
Proof. replay. Qed.
Print Assumptions returned_continues.
Print Assumptions abort_stops.
Print Assumptions thrown_miss_stops.
Print Assumptions host_stops.
Print Assumptions callback_maps_inner_error.
Example polymorphic_external : poly_case_eval 8 (poly_case_paths tt) None (state 5) (Success 8) (state 5).
Proof. replay. Qed.
Print Assumptions polymorphic_external.

Example callback_with_input_preserves_state input :
 callback_input_case_eval input (callback_input_case_paths tt) None
  (state 0) (Success 7) (state 2).
Proof. replay. Qed.
Print Assumptions callback_with_input_preserves_state.
