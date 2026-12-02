From Coq Require Import NArith.
From Coq Require Import String List.
From ALCoq Require Import Execution Values.
From FixtureSpec Require Import Spec.
From FixtureSpec.Generated Require Import InductiveRelations_0000.
Import ListNotations.
Open Scope string_scope.

Open Scope N_scope.

#[local] Hint Constructors
  g_fixture_dec_first_branch g_fixture_dec_first_scan g_fixture_dec_first_execute
  R_apply g_fixture_rel_S_branch g_fixture_rel_S_scan
  g_fixture_rel_S_execute g_fixture_rel_R_after_call_1_at_1 g_fixture_rel_R_branch
  g_fixture_rel_R_scan g_fixture_rel_R_execute g_fixture_dec_quotient_branch
  g_fixture_dec_quotient_scan g_fixture_dec_quotient_execute g_fixture_dec_error_after_call_1_at_1
  g_fixture_dec_error_branch g_fixture_dec_error_scan g_fixture_dec_error_execute
  g_fixture_dec_callback_after_call_1_at_1 g_fixture_dec_callback_branch g_fixture_dec_callback_scan
  g_fixture_dec_callback_execute g_fixture_dec_through_after_call_1_at_1 g_fixture_dec_through_branch
  g_fixture_dec_through_scan g_fixture_dec_through_execute g_fixture_rel_External_execute
  g_fixture_dec_extern_x5f_value_execute g_fixture_dec_sink_branch g_fixture_dec_sink_scan
  g_fixture_dec_sink_execute g_fixture_rel_Never_branch g_fixture_rel_Never_scan
  g_fixture_rel_Never_execute g_fixture_dec_argfail_after_call_1_at_1 g_fixture_dec_argfail_branch
  g_fixture_dec_argfail_scan g_fixture_dec_argfail_execute g_fixture_rel_NegArg_after_call_2_at_1
  g_fixture_rel_NegArg_after_call_1_at_1 g_fixture_rel_NegArg_branch g_fixture_rel_NegArg_scan
  g_fixture_rel_NegArg_execute g_fixture_rel_NegError_after_call_2_at_1 g_fixture_rel_NegError_after_call_1_at_1
  g_fixture_rel_NegError_branch g_fixture_rel_NegError_scan g_fixture_rel_NegError_execute
  g_fixture_dec_zipadd_traverse_1_at_1 g_fixture_dec_zipadd_branch g_fixture_dec_zipadd_scan
  g_fixture_dec_zipadd_execute g_fixture_dec_triple_traverse_1_at_1 g_fixture_dec_triple_branch
  g_fixture_dec_triple_scan g_fixture_dec_triple_execute g_fixture_dec_eager_x5f_error_after_call_1_at_1
  g_fixture_dec_eager_x5f_error_branch g_fixture_dec_eager_x5f_error_scan g_fixture_dec_eager_x5f_error_execute
  g_fixture_rel_M_after_call_1_at_1 g_fixture_rel_M_branch g_fixture_rel_M_scan
  g_fixture_rel_M_execute g_fixture_dec_otherwise_x5f_error_after_call_1_at_1 g_fixture_dec_otherwise_x5f_error_branch
  g_fixture_dec_otherwise_x5f_error_scan g_fixture_dec_otherwise_x5f_error_execute g_fixture_dec_shadow_traverse_1_at_1
  g_fixture_dec_shadow_traverse_2_at_1 g_fixture_dec_shadow_branch g_fixture_dec_shadow_scan
  g_fixture_dec_shadow_execute : fixture.
#[local] Hint Extern 0 (_ = _) => reflexivity : fixture.

Ltac execute := solve [eauto 16 with fixture nocore].


Definition S_overlap : ExecutionError := InternalErr (Nondeterminism
 {| branch_name := "S/zero/zero"; branch_location := "@FIXTURE_SOURCE@:5.7-5.12" |}
 {| branch_name := "S/default/default"; branch_location := "@FIXTURE_SOURCE@:6.7-6.15" |}).
Definition first_overlap : ExecutionError := InternalErr (Nondeterminism
 {| branch_name := "first:0"; branch_location := "@FIXTURE_SOURCE@:13.1-13.18" |}
 {| branch_name := "first:1"; branch_location := "@FIXTURE_SOURCE@:14.1-14.18" |}).
Definition division_failure : ExecutionError := HostRaised
 {| host_kind := HostAssertion; host_location := "@FIXTURE_SOURCE@:22.27-22.39";
    host_detail := "partial expression failed" |}.

Lemma S_zero_overlap state :
 g_fixture_rel_S_execute 0 state (Error S_overlap) state.
Proof. unfold S_overlap. execute.
Qed.
Lemma first_clauses_overlap input state :
 g_fixture_dec_first_execute input state (Error first_overlap) state.
Proof. unfold first_overlap. execute.
Qed.
#[local] Hint Resolve S_zero_overlap first_clauses_overlap : fixture.

Example R_zero_reports_overlap : g_fixture_rel_R_execute 0 {| next_fresh := 0 |} (Error S_overlap) {| next_fresh := 0 |}.
Proof. execute. Qed.
Example R_one : exists final, g_fixture_rel_R_execute 1 {| next_fresh := 0 |} (Success 9) final.
Proof. eexists. execute. Qed.
Example overlapping_clauses_error : exists final, g_fixture_dec_first_execute 22 {| next_fresh := 0 |} (Error first_overlap) final.
Proof. eexists. execute. Qed.
Example named_callback : exists final, g_fixture_dec_through_execute 22 {| next_fresh := 0 |} (Error first_overlap) final.
Proof. eexists. execute. Qed.
Example error_is_propagated :
  g_fixture_dec_error_execute {| next_fresh := 0 |}
    (Error division_failure)
    {| next_fresh := 0 |}.
Proof. execute. Qed.
Theorem unbound_external_has_no_execution input state outcome final :
 ~ g_fixture_rel_External_execute input state outcome final.
Proof.
 intro H. inversion H; subst;
 match goal with Hmodel : @UnboundExternal _ _ _ _ _ _ _ |- _ => inversion Hmodel end.
Qed.
Example sink_unmatch :
  g_fixture_dec_sink_execute N nat_ops {| next_fresh := 0 |}
    Unmatch {| next_fresh := 0 |}.
Proof. execute. Qed.
Example negated_argument_unmatch :
  g_fixture_rel_NegArg_execute 0 {| next_fresh := 0 |}
    Unmatch {| next_fresh := 0 |}.
Proof. execute. Qed.
Example negated_argument_error :
  g_fixture_rel_NegError_execute 0 {| next_fresh := 0 |}
    (Error division_failure)
    {| next_fresh := 0 |}.
Proof. execute. Qed.
Example eager_boolean_error :
  g_fixture_dec_eager_x5f_error_execute {| next_fresh := 0 |}
    (Error division_failure)
    {| next_fresh := 0 |}.
Proof. execute. Qed.
Example iteration_collects : exists final, g_fixture_dec_zipadd_execute [1;2] [10;20] {| next_fresh := 0 |} (Success [11;22]) final.
Proof.
 eexists. econstructor; try reflexivity. econstructor 5 with (scan_value := [11;22]); [|constructor].
 eapply direct_case_236 with (traverse_result_234 := [11;22]); try reflexivity.
 cbn [combine].
 eapply direct_case_230 with (v_2374656d703238 := 1) (v_2374656d703239 := 10)
   (traverse_rest_228 := [22]); [reflexivity |].
 eapply direct_case_230 with (v_2374656d703238 := 2) (v_2374656d703239 := 20)
   (traverse_rest_228 := []); [reflexivity | constructor].
Qed.
Example triple_iteration : exists final, g_fixture_dec_triple_execute [1;2] [3;4] [5;6] {| next_fresh := 0 |} (Success [(1,3,5);(2,4,6)]) final.
Proof.
 eexists. econstructor; try reflexivity. econstructor 5 with (scan_value := [(1,3,5);(2,4,6)]).
 - econstructor; try reflexivity. cbn [combine]. execute.
 - constructor.
Qed.
Example iteration_length_guard :
  g_fixture_dec_zipadd_execute [1;2] [3] {| next_fresh := 0 |}
    Unmatch {| next_fresh := 0 |}.
Proof. execute. Qed.
Example opaque_is_singleton (x : g_fixture_type_opaque) : x = g_fixture_extern_opaque.
Proof. destruct x; reflexivity. Qed.
Print Assumptions R_zero_reports_overlap.
Print Assumptions named_callback.
Print Assumptions error_is_propagated.

Example callee_overlap_blocks_fallback : exists final, g_fixture_rel_M_execute 0 {| next_fresh := 0 |} (Error S_overlap) final.
Proof. eexists. execute. Qed.
Example error_blocks_otherwise :
  g_fixture_dec_otherwise_x5f_error_execute {| next_fresh := 0 |}
    (Error division_failure)
    {| next_fresh := 0 |}.
Proof. execute. Qed.

Theorem unbound_external_has_no_public_result input output :
 ~ g_fixture_rel_External input output.
Proof.
 intros [final H]. eapply unbound_external_has_no_execution; exact H.
Qed.

Example reused_iteration_locals_do_not_escape :
 exists final, g_fixture_dec_shadow_execute [1;2] {| next_fresh := 0 |}
   (Success ([2;3],[3;4])) final.
Proof.
 eexists. econstructor; try reflexivity. econstructor 5 with (scan_value := ([2;3],[3;4])); [|constructor].
 eapply direct_case_357 with (traverse_result_344 := [2;3]) (traverse_result_355 := [3;4]); try reflexivity.
 - eapply direct_case_340 with (v_2374656d703732 := 1)
     (traverse_rest_338 := [3]); [reflexivity |].
   eapply direct_case_340 with (v_2374656d703732 := 2)
     (traverse_rest_338 := []); [reflexivity | constructor].
 - eapply direct_case_351 with (v_2374656d703736 := 1)
     (traverse_rest_349 := [4]); [reflexivity |].
   eapply direct_case_351 with (v_2374656d703736 := 2)
     (traverse_rest_349 := []); [reflexivity | constructor].
Qed.
Print Assumptions reused_iteration_locals_do_not_escape.

Print Assumptions R_one.
Print Assumptions overlapping_clauses_error.
Print Assumptions unbound_external_has_no_execution.
Print Assumptions sink_unmatch.
Print Assumptions negated_argument_unmatch.
Print Assumptions negated_argument_error.
Print Assumptions eager_boolean_error.
Print Assumptions iteration_collects.
Print Assumptions triple_iteration.
Print Assumptions iteration_length_guard.
Print Assumptions opaque_is_singleton.
Print Assumptions callee_overlap_blocks_fallback.
Print Assumptions error_blocks_otherwise.
Print Assumptions unbound_external_has_no_public_result.
