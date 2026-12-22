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
 (p : type_p4program) (ds : list type_declaration)
 (tc0 tc1 : type_typingContext) (irs : list type_declarationIR)
 (s0 s1 s2 s3 : FreshState),
 flatten_p4program_eval p (flatten_p4program_paths tt) None s0 (Success ds) s1 ->
 empty_typingContext_eval (empty_typingContext_paths tt) None s1 (Success tc0) s2 ->
 Decls_ok_eval tc0 ds (Decls_ok_paths tt) None s2 (Success (tc1, irs)) s3 ->
 Program_ok_eval p (Program_ok_paths tt) None s0
   (Success (type_p4programIR_variant_0 irs)) s3.
Proof. intros. cbn [Program_ok_paths]. compose. Qed.
Print Assumptions program_ok_compose.
