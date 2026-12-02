From Coq Require Import NArith.
From Coq Require Import String List.
From ALCoq Require Import Execution Values.
From P4Spec Require Import Spec Automation.
Import ListNotations. Open Scope string_scope.
Open Scope N_scope.

Definition state n := {| next_fresh := n |}.
Example returned_continues : g_p4_dec_return_x5f_case_execute (state 0) (Success 7) (state 2).
Proof. replay. Qed.
Example abort_stops : g_p4_dec_abort_x5f_case_execute (state 0) (Error (ExternalRaised (Abort "stub" "abort"))) (state 1).
Proof. replay. Qed.
Example thrown_miss_stops : g_p4_dec_thrown_x5f_case_execute (state 0) (Error (ExternalRaised PublicUnmatch)) (state 1).
Proof. replay. Qed.
Example host_stops : g_p4_dec_host_x5f_case_execute (state 0) (Error (HostRaised {| host_kind := HostInvalidArgument; host_location := "stub"; host_detail := "host" |})) (state 1).
Proof. replay. Qed.
Example callback_maps_inner_error : g_p4_dec_callback_x5f_case_execute (state 0) (Success 7) (state 2).
Proof. replay. Qed.
Print Assumptions returned_continues.
Print Assumptions abort_stops.
Print Assumptions thrown_miss_stops.
Print Assumptions host_stops.
Print Assumptions callback_maps_inner_error.
Example polymorphic_external : g_p4_dec_poly_x5f_case_execute 8 (state 5) (Success 8) (state 5).
Proof. replay. Qed.
Print Assumptions polymorphic_external.
