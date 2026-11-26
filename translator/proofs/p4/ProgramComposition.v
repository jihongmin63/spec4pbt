From Coq Require Import List.
From ALCoq Require Import Execution Values.
From P4Spec Require Import Spec.
Import ListNotations.

Ltac compose := first [
  solve [reflexivity]
| solve [eassumption]
| solve [econstructor; compose]
].

Theorem program_ok_compose : forall
 (p : g_p4_type_p4program) (ds : list g_p4_type_declaration)
 (tc0 tc1 : g_p4_type_typingContext) (irs : list g_p4_type_declarationIR)
 (s0 s1 s2 s3 : State),
 g_p4_dec_flatten_x5f_p4program_execute p s0 (Success ds) s1 ->
 g_p4_dec_empty_x5f_typingContext_execute s1 (Success tc0) s2 ->
 g_p4_rel_Decls_x5f_ok_execute tc0 ds s2 (Success (tc1, irs)) s3 ->
 g_p4_rel_Program_x5f_ok_execute p s0
   (Success (g_p4_case_p4programIR_x3a_0 irs)) s3.
Proof. intros. compose. Qed.
Print Assumptions program_ok_compose.
