From Coq Require Import NArith.
From Coq Require Import String List.
From ALCoq Require Import Execution Values.
From P4Spec Require Import Spec Automation.
Import ListNotations. Open Scope string_scope.
Open Scope N_scope.

Definition state n := {| next_fresh := n |}.
Example later_failures_consume : Later_eval 0 (Later_paths tt) None (state 0) (Success "FRESH__1") (state 4).
Proof. replay. Qed.
Example same_second_success_stops : exists a b, Equal_eval 0 (Equal_paths tt) None (state 0) (Error (InternalErr (Nondeterminism a b))) (state 2).
Proof. do 2 eexists. replay. Qed.
Example all_unmatch_fallback : fallback_eval (fallback_paths tt) None (state 0) (Success "FRESH__1") (state 2).
Proof. replay. Qed.
Example success_skips_fallback : skip_fallback_eval (skip_fallback_paths tt) None (state 0) (Success "FRESH__0") (state 1).
Proof. replay. Qed.
Example builtin_error_is_unmatch : caught_eval (caught_paths tt) None (state 0) (Success 7) (state 0).
Proof. replay. Qed.
Example internal_stops : exists c, internal_eval (internal_paths tt) None (state 0) (Error (InternalErr c)) (state 0).
Proof. eexists. replay. Qed.
Example host_stops : exists c, host_eval (host_paths tt) None (state 0) (Error (HostRaised c)) (state 0).
Proof. eexists. replay. Qed.
Example host_assertion_cause : exists loc detail,
 host_eval (host_paths tt) None (state 0) (Error (HostRaised {| host_kind := HostAssertion; host_location := loc; host_detail := detail |})) (state 0).
Proof. do 2 eexists. replay. Qed.
Print Assumptions host_assertion_cause.
Example higher_checks : exists a b, higher_eval 1 (higher_paths tt) None (state 0) (Error (InternalErr (Nondeterminism a b))) (state 0).
Proof. do 2 eexists. replay. Qed.
Example mutual_calls : left_eval 3 (left_paths tt) None (state 0) (Success 20) (state 0).
Proof. replay. Qed.
Example table_first : first_eval type_tag_TAG (first_paths tt) None (state 0) (Success true) (state 1).
Proof. replay. Qed.
Example table_nested_checks : exists a b, nested_eval type_tag_TAG (nested_paths tt) None (state 0) (Error (InternalErr (Nondeterminism a b))) (state 0).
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

Theorem same_second_success_excludes_success input initial value final :
 ~ Equal_eval input (Equal_paths tt) None initial (Success value) final.
Proof.
 intro H. repeat (invert_generated; cbn in *; try discriminate).
Qed.
Print Assumptions same_second_success_excludes_success.
