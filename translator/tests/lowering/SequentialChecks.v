From Coq Require Import NArith.
From Coq Require Import String List.
From ALCoq Require Import Execution Values.
From FixtureSpec Require Import Spec.
From FixtureSpec.Generated Require Import InductiveRelations_0000.
Import ListNotations.
Open Scope string_scope.

Open Scope N_scope.

#[local] Hint Constructors
  first_eval_path first_eval Apply S_eval_path
  S_eval R_path_1_after_call_1 R_eval_path R_eval
  quotient_eval_path quotient_eval error_path_1_after_call_1 error_eval_path
  error_eval callback_path_1_after_call_1 callback_eval_path callback_eval
  through_path_1_after_call_1 through_eval_path through_eval External_eval
  extern_value_eval sink_eval_path sink_eval Never_eval_path
  Never_eval argfail_path_1_after_call_1 argfail_eval_path argfail_eval
  NegArg_path_1_after_call_2 NegArg_path_1_after_call_1 NegArg_eval_path NegArg_eval
  NegError_path_1_after_call_2 NegError_path_1_after_call_1 NegError_eval_path NegError_eval
  zipadd_path_1_iteration_1 zipadd_eval_path zipadd_eval triple_path_1_iteration_1
  triple_eval_path triple_eval eager_error_path_1_after_call_1 eager_error_eval_path
  eager_error_eval M_path_1_after_call_1 M_eval_path M_eval
  otherwise_error_path_1_after_call_1 otherwise_error_eval_path otherwise_error_eval shadow_path_1_iteration_1
  shadow_path_1_iteration_2 shadow_eval_path shadow_eval : fixture.
#[local] Hint Extern 0 (_ = _) => reflexivity : fixture.

#[local] Hint Extern 1 => progress (unfold External_paths, M_paths, NegArg_paths, NegError_paths, Never_paths, R_paths, S_paths, argfail_paths, callback_paths, eager_error_paths, error_paths, extern_value_paths, first_paths, otherwise_error_paths, quotient_paths, shadow_paths, sink_paths, through_paths, triple_paths, zipadd_paths in *) : fixture.
Ltac execute := solve [eauto 24 with fixture nocore].


Definition S_overlap : ExecutionError := InternalErr (Nondeterminism
 {| path_name := "S/zero/zero"; path_location := "@FIXTURE_SOURCE@:5.7-5.12" |}
 {| path_name := "S/default/default"; path_location := "@FIXTURE_SOURCE@:6.7-6.15" |}).
Definition first_overlap : ExecutionError := InternalErr (Nondeterminism
 {| path_name := "first:0"; path_location := "@FIXTURE_SOURCE@:13.1-13.18" |}
 {| path_name := "first:1"; path_location := "@FIXTURE_SOURCE@:14.1-14.18" |}).
Definition division_failure : ExecutionError := HostRaised
 {| host_kind := HostAssertion; host_location := "@FIXTURE_SOURCE@:22.27-22.39";
    host_detail := "partial expression failed" |}.

Lemma S_zero_overlap state :
 S_eval 0 (S_paths tt) None state (Error S_overlap) state.
Proof. unfold S_overlap, S_paths. execute.
Qed.
Lemma first_clauses_overlap input state :
 first_eval input (first_paths tt) None state (Error first_overlap) state.
Proof. unfold first_overlap, first_paths. execute.
Qed.
#[local] Hint Resolve S_zero_overlap first_clauses_overlap : fixture.

Example R_zero_reports_overlap : R_eval 0 (R_paths tt) None {| next_fresh := 0 |} (Error S_overlap) {| next_fresh := 0 |}.
Proof. execute. Qed.
Example R_one : exists final, R_eval 1 (R_paths tt) None {| next_fresh := 0 |} (Success 9) final.
Proof. eexists. execute. Qed.
Example overlapping_clauses_error : exists final, first_eval 22 (first_paths tt) None {| next_fresh := 0 |} (Error first_overlap) final.
Proof. eexists. execute. Qed.
Example named_callback : exists final, through_eval 22 (through_paths tt) None {| next_fresh := 0 |} (Error first_overlap) final.
Proof. eexists. execute. Qed.
Example error_is_propagated :
  error_eval (error_paths tt) None {| next_fresh := 0 |}
    (Error division_failure)
    {| next_fresh := 0 |}.
Proof. execute. Qed.
Theorem unbound_external_has_no_execution input state outcome final :
 ~ External_eval input (External_paths tt) None state outcome final.
Proof.
 intro H. inversion H; subst;
 match goal with Hmodel : @UnboundExternal _ _ _ _ _ _ _ |- _ => inversion Hmodel end.
Qed.
Example sink_unmatch :
  sink_eval N nat_ops (sink_paths tt) None {| next_fresh := 0 |}
    Unmatch {| next_fresh := 0 |}.
Proof. execute. Qed.
Example negated_argument_unmatch :
  NegArg_eval 0 (NegArg_paths tt) None {| next_fresh := 0 |}
    Unmatch {| next_fresh := 0 |}.
Proof. execute. Qed.
Example negated_argument_error :
  NegError_eval 0 (NegError_paths tt) None {| next_fresh := 0 |}
    (Error division_failure)
    {| next_fresh := 0 |}.
Proof. execute. Qed.
Example eager_boolean_error :
  eager_error_eval (eager_error_paths tt) None {| next_fresh := 0 |}
    (Error division_failure)
    {| next_fresh := 0 |}.
Proof. execute. Qed.
Lemma zipadd_iteration xs state :
 zipadd_path_1_iteration_1 xs state
  (Success (map (fun p => N.add (fst p) (snd p)) xs)) state.
Proof.
 induction xs as [|[a b] xs IH]; cbn; [constructor|].
 econstructor 2; [reflexivity|exact IH].
Qed.
Lemma zipadd_path_result xs ys state result final path :
 zipadd_path_1_id tt = path ->
 equal_value nat_ops (N.of_nat (List.length xs)) (N.of_nat (List.length ys)) = true ->
 N.eqb (N.of_nat (List.length xs)) (N.of_nat (List.length ys)) = true ->
 zipadd_path_1_iteration_1 (combine xs ys) state (Success result) final ->
 zipadd_eval_path xs ys path state (Success (map (fun n => n) result)) final.
Proof. intros. econstructor; eassumption. Qed.
Example iteration_collects : exists final, zipadd_eval [1;2] [10;20] (zipadd_paths tt) None {| next_fresh := 0 |} (Success [11;22]) final.
Proof.
 assert (I := zipadd_iteration [(1,10);(2,20)] {| next_fresh := 0 |}).
 eexists. econstructor 5 with (eval_value := [11;22]); [|constructor].
 eapply zipadd_path_result with (result := [11;22]); try reflexivity. exact I.
Qed.
Example triple_iteration : exists final, triple_eval [1;2] [3;4] [5;6] (triple_paths tt) None {| next_fresh := 0 |} (Success [(1,3,5);(2,4,6)]) final.
Proof.
 eexists. econstructor 5 with (eval_value := [(1,3,5);(2,4,6)]).
 - econstructor; try reflexivity. cbn [combine]. execute.
 - constructor.
Qed.
Example iteration_length_guard :
  zipadd_eval [1;2] [3] (zipadd_paths tt) None {| next_fresh := 0 |}
    Unmatch {| next_fresh := 0 |}.
Proof. execute. Qed.
Example opaque_is_singleton (x : type_opaque) : x = type_opaque_external.
Proof. destruct x; reflexivity. Qed.
Print Assumptions R_zero_reports_overlap.
Print Assumptions named_callback.
Print Assumptions error_is_propagated.

Example callee_overlap_blocks_fallback : exists final, M_eval 0 (M_paths tt) None {| next_fresh := 0 |} (Error S_overlap) final.
Proof. eexists. execute. Qed.
Example error_blocks_otherwise :
  otherwise_error_eval (otherwise_error_paths tt) None {| next_fresh := 0 |}
    (Error division_failure)
    {| next_fresh := 0 |}.
Proof. execute. Qed.

Theorem unbound_external_has_no_public_result input output :
 ~ External input output.
Proof.
 intros [final H]. eapply unbound_external_has_no_execution; exact H.
Qed.

Lemma shadow_first xs state : shadow_path_1_iteration_1 xs state
 (Success (map N.succ xs)) state.
Proof. induction xs as [|x xs IH]; cbn; [constructor|].
 econstructor 2; [reflexivity|exact IH]. Qed.
Lemma shadow_second xs state : shadow_path_1_iteration_2 xs state
 (Success (map (fun n => N.add n 2) xs)) state.
Proof. induction xs as [|x xs IH]; cbn; [constructor|].
 econstructor 2; [reflexivity|exact IH]. Qed.
Example reused_iteration_locals_do_not_escape :
 exists final, shadow_eval [1;2] (shadow_paths tt) None {| next_fresh := 0 |}
   (Success ([2;3],[3;4])) final.
Proof.
 assert (I := shadow_first [1;2] {| next_fresh := 0 |}).
 assert (J := shadow_second [1;2] {| next_fresh := 0 |}).
 eexists. execute.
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
