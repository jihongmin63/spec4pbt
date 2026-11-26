open Util.Source
open Lang
module Run = Runtime.Dynamic_Runner.Signature
module V = Runtime.Value
let inner_callback = ref (fun () -> failwith "callback not initialized")
module Adapter = Backend_sim.Extern.Make (struct
 let eval_extern_init _ = !inner_callback ()
 let eval_extern_func_lctk_call _ = failwith "unused"
 let eval_extern_func_call _ = failwith "unused"
 let eval_extern_method_call _ = failwith "unused"
 let init_arch_state = V.Make.nat Bigint.zero
end)
module External = struct
 module Cache = struct let cache_on ()=() let cache_off ()=() end
 let eval_extern_rel _ _ = failwith "unexpected external relation"
 let eval_extern_func name _ args =
  if name="echo" then Run.Pass(List.hd args) else
  if name="callback_extern" then Adapter.eval_extern_func "init_objectState" [] [] else (
   ignore(Interface.P4.call_builtin ignore ("fresh_typeId" $ no_region) [] []);
   match name with
   | "returned_miss" -> Run.Fail (Run.Unmatch [])
   | "returned_abort" -> Run.Fail (Run.abort ~source:"stub" no_region "abort")
   | "thrown_miss" -> raise(Run.ExternError(Run.Unmatch []))
   | "host_throw" -> invalid_arg "host"
   | _ -> failwith "unexpected external function")
 let checkpoint () = Interface.P4.checkpoint ()
 let seff a b = a<>b
 let clear () = ()
 let init_mode _ = Ok ()
end
module Engine = Interp.Interp_Al.Interp.Make (Interface.P4) (External) ()
let get = function Ok x->x | Error e-> failwith e.Diagnostic.message
let nat n=V.Make.nat(Bigint.of_int n)
let rec nondeterminism = function
 | [] -> false
 | Util.Attempt.Failtrace (_, message, children) :: rest ->
   String.starts_with ~prefix:"non-deterministic application" (message ()) ||
   nondeterminism children || nondeterminism rest
let observe f = try match f() with
 | Run.Pass v -> "Success:" ^ V.to_string v
 | Run.Fail (Run.Unmatch traces) -> if nondeterminism traces then "Nondeterminism" else "Unmatch"
 | Run.Fail (Run.Abort _) -> "Abort"
 with
 | Assert_failure _ -> "Host:Assert_failure"
 | Invalid_argument _ -> "Host:Invalid_argument"
let check label expected fresh f =
 Interface.P4.Builtin_P4.init(); Engine.clear();
 let actual = observe f and after = Interface.P4.checkpoint () in
 Printf.printf "%s: %s; fresh=%d\n%!" label actual after;
 assert (actual = expected && after = fresh)
let () =
 let source=get(Pass.parse [Sys.argv.(1)]) in
 let spec=get(Pass.algo [Sys.argv.(1)]) in
 (* AL table selection is independently observable: the source frontend rejects
    overlapping rows, so duplicate the one valid row in this test-only AST. *)
 let spec=List.map(fun (d:Al.def)->match d.it with
  | Al.TableDecD(id,ps,ty,[r],hs) when id.it="first" -> {d with it=Al.TableDecD(id,ps,ty,[r;r],hs)}
  | _->d)spec in
 get(Engine.init ~cache:false ~det:true ~guard:false spec);
 inner_callback := (fun () -> match Engine.eval_func "inner" [] [] with Run.Pass v->v|Run.Fail f->raise(Run.ExternError f));
 let call n xs ()=Engine.eval_func n [] xs in
 if Filename.basename Sys.argv.(1)="boundaries.watsup" then (
  check "polymorphic_external" "Success:8" 0 (call "poly_case" [nat 8]);
  check "external_returned_miss" "Success:7" 2 (call "return_case" []);
  check "external_abort" "Abort" 1 (call "abort_case" []);
  check "external_thrown_miss" "Unmatch" 1 (call "thrown_case" []);
  check "external_host" "Host:Invalid_argument" 1 (call "host_case" []);
  check "callback_internal_error" "Success:7" 2 (call "callback_case" []);
  exit 0);
 let call n xs ()=Engine.eval_func n [] xs in
 let rel n xs ()=match Engine.eval_rel n xs with Run.Pass [v]->Run.Pass v|Run.Fail f->Run.Fail f|_->failwith "arity" in
 check "saved_success_fresh" "Success:FRESH__1" 4 (rel "Later" [nat 0]);
 check "same_value_second_success" "Nondeterminism" 2 (rel "Equal" [nat 0]);
 check "fallback" "Success:FRESH__1" 2 (call "fallback" []);
 check "skip_fallback" "Success:FRESH__0" 1 (call "skip_fallback" []);
 check "builtin_caught" "Success:7" 0 (call "caught" []);
 check "internal_after_success" "Nondeterminism" 0 (call "internal" []);
 check "host_after_success" "Host:Assert_failure" 0 (call "host" []);
 check "higher_order" "Nondeterminism" 0 (call "higher" [nat 1]);
 check "mutual_recursion" "Success:20" 0 (call "left" [nat 3]);
 let tag=V.Make.case (Runtime.Type.Typ.Make.var ("tag" $ no_region) []) (Domain.Mixfix.Atom (Domain.Atom.Keyword "TAG" $ no_region)) in
 check "table_first" "Success:true" 1 (call "first" [tag]);
 check "table_nested" "Nondeterminism" 0 (call "nested" [tag]);
 let spec,_=Context.restore_empty_syntax source spec in
 let ctx=match Context.build ~profile:{Coq_ir.name="p4"} spec with Ok c->c|Error _->failwith "context" in
 let data=match Data.lower ctx with Ok c->c|Error _->failwith "data" in
 let bodies=match Lower_exec.lower ctx with Ok c->c|Error _->failwith "lower" in
 (match Emit.write ~out_dir:Sys.argv.(2) ctx ~data ~bodies with Ok()->()|Error _->failwith "emit")
