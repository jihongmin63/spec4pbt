open Util.Source
module R = Runtime.Dynamic_Runner.Signature
module V = Runtime.Value
module T = Interp.Interp_Al.Proof_trace
module External = struct
 module Cache = struct let cache_on ()=() let cache_off ()=() end
 let eval_extern_rel _ _ = failwith "unused external relation"
 let eval_extern_func name _ _ = match name with
 | "error_abort" -> raise(R.ExternError(R.abort ~source:"fixture" no_region "abort"))
 | "error_miss" -> raise(R.ExternError(R.Unmatch []))
 | _ -> failwith "unexpected external function"
 let checkpoint ()=0
 let seff _ _=false
 let clear ()=()
 let init_mode _=Ok ()
end
module Engine = Interp.Interp_Al.Interp.Make (Interface.P4) (External) ()
let get = function Ok value->value|Error _->failwith "frontend or emission"
let () =
 let root=Sys.argv.(1) and source_path=Sys.argv.(2) and label=Sys.argv.(3) and spec=Sys.argv.(4) in
 let source=get(Pass.parse [source_path]) in
 let raw=get(Pass.algo [source_path]) in
 (* The frontend guards zipped lengths. Remove only that inferred premise in
    this boundary fixture; the same transformed AL is interpreted and lowered. *)
 let raw=List.map(fun (d:Lang.Al.def)->match d.it with
 | Lang.Al.FuncDecD(id,ts,ps,ty,clauses,els,hints) when id.it="paired" ->
   {d with it=Lang.Al.FuncDecD(id,ts,ps,ty,List.map(fun clause ->
      let args,output,_=clause.it in {clause with it=args,output,[]})clauses,els,hints)}
 | _ -> d)raw in
 (* This exact AL is both interpreted and lowered below. *)
 let al,_=Context.restore_empty_syntax source raw in
 let ctx=match Context.build ~profile:{Coq_ir.name="p4"} al with Ok ctx->ctx|Error _->failwith "context" in
 Inductive_emit.external_bindings := ["error_abort","error_abort_model";"error_miss","error_miss_model"];
 Emit.external_model_file := Sys.argv.(5);
 if not(Sys.file_exists(Filename.concat spec "replay-metadata.json")) then (
   let data=get(Data.lower ctx) in
   let bodies=get(Lower_exec.lower ctx) in
   get(Emit.write ~out_dir:spec ctx ~data ~bodies));
 get(Engine.init ~cache:false ~det:true ~guard:false raw);
 Interface.P4.Builtin_P4.init(); Engine.clear(); V.Fresh_.refresh(); T.reset true;
 let int value=V.Make.int(Bigint.of_string value) in
 let nat value=V.Make.nat(Bigint.of_int value) in
 let list values=V.Make.list (Runtime.Type.Typ.Make.list Runtime.Type.Typ.Make.nat) (List.map nat values) in
 let tag name=V.Make.case (Runtime.Type.Typ.Make.var ("tag" $ no_region) [])
   (Domain.Mixfix.Atom(Domain.Atom.Keyword name $ no_region)) in
 let target,args=match label with
 | "structure" -> "paired",[list [1];list []]
 | "bitacc_invalid" -> "bitacc",[int "0";int "0";int "-1"]
 | "bitacc_overflow" -> "bitacc",[int "0";int "0";int "4611686018427387904"]
 | "replace_overflow" -> "bitacc_replace",[int "0";int "0";int "4611686018427387904";int "0"]
 | "replace_negative" -> "bitacc_replace",[int "0";int "0";int "-1";int "0"]
 | "text_bad" -> "text_to_int",[V.Make.text "not-an-integer"]
 | "external_abort" -> "error_abort",[]
 | "external_miss" -> "error_miss",[]
 | "table_success" -> "select",[tag "TAG"]
 | "table_unmatch" -> "unmatch_table",[tag "TAG"]
 | "table_error" -> "error_table",[tag "TAG"]
 | _ -> failwith "unknown case" in
 (try ignore(Engine.eval_func target [] args) with _->());
 ignore(T.dump(Filename.concat root "trace.jsonl"));
 Replay_data.run root ctx
