From Coq Require Import NArith.
From Coq Require Import String List.
From ALCoq Require Import Execution Values.
From P4Spec Require Import Spec Automation.
Import ListNotations. Open Scope string_scope.
Open Scope N_scope.

Definition state n := {| next_fresh := n |}.
Example later_failures_consume : g_p4_rel_Later_execute 0 (state 0) (Success "FRESH__1") (state 4).
Proof. replay. Qed.
Example same_second_success_stops : exists a b, g_p4_rel_Equal_execute 0 (state 0) (Error (InternalErr (Nondeterminism a b))) (state 2).
Proof. do 2 eexists. replay. Qed.
Example all_unmatch_fallback : g_p4_dec_fallback_execute (state 0) (Success "FRESH__1") (state 2).
Proof. replay. Qed.
Example success_skips_fallback : g_p4_dec_skip_x5f_fallback_execute (state 0) (Success "FRESH__0") (state 1).
Proof. replay. Qed.
Example builtin_error_is_unmatch : g_p4_dec_caught_execute (state 0) (Success 7) (state 0).
Proof. replay. Qed.
Example internal_stops : exists c, g_p4_dec_internal_execute (state 0) (Error (InternalErr c)) (state 0).
Proof. eexists. replay. Qed.
Example host_stops : exists c, g_p4_dec_host_execute (state 0) (Error (HostRaised c)) (state 0).
Proof. eexists. replay. Qed.
Example host_assertion_cause : exists loc detail,
 g_p4_dec_host_execute (state 0) (Error (HostRaised {| host_kind := HostAssertion; host_location := loc; host_detail := detail |})) (state 0).
Proof. do 2 eexists. replay. Qed.
Print Assumptions host_assertion_cause.
Example higher_checks : exists a b, g_p4_dec_higher_execute 1 (state 0) (Error (InternalErr (Nondeterminism a b))) (state 0).
Proof. do 2 eexists. replay. Qed.
Example mutual_calls : g_p4_dec_left_execute 3 (state 0) (Success 20) (state 0).
Proof. replay. Qed.
Example table_first : g_p4_dec_first_execute g_p4_case_tag_x3a_0 (state 0) (Success true) (state 1).
Proof. replay. Qed.
Example table_nested_checks : exists a b, g_p4_dec_nested_execute g_p4_case_tag_x3a_0 (state 0) (Error (InternalErr (Nondeterminism a b))) (state 0).
Proof. do 2 eexists. replay. Qed.
Print Assumptions later_failures_consume.
Print Assumptions same_second_success_stops.
Print Assumptions all_unmatch_fallback.
Print Assumptions success_skips_fallback.
Print Assumptions builtin_error_is_unmatch.
Print Assumptions internal_stops.
Print Assumptions host_stops.
Print Assumptions higher_checks.
Print Assumptions mutual_calls.
Print Assumptions table_first.
Print Assumptions table_nested_checks.
