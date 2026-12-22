open Util.Source
open Lang
module V = Runtime.Value
module R = Runtime.Sim.Signature
module T = Interp.Interp_Al.Proof_trace
let get = function Ok x -> x | Error _ -> failwith "frontend failed"
let par s = "("^s^")"
let app f xs = par(String.concat " " (f::List.map par xs))
let quote s =
  if String.exists(fun c->Char.code c<32 || Char.code c>126)s then
    let chars=List.init(String.length s)(fun i->app "Ascii.ascii_of_nat" [string_of_int(Char.code s.[i])]) in
    List.fold_right(fun c tail->app "String.String" [c;tail])chars "String.EmptyString"
  else "\""^String.concat "\"\"" (String.split_on_char '"' s)^"\""
let tuple=function []->"tt"|[x]->x|xs->par(String.concat ", " xs)
let rec encode ctx typ (v:V.t) =
  let typ=Data.unfold_alias ctx typ in
  match v.it,typ.it with
  | Il.BoolV b,Il.BoolT->string_of_bool b
  | Il.TextV s,Il.TextT->quote s
  | Il.NumV (`Nat n),Il.NumT `NatT->par(Bigint.to_string n^"%N")
  | Il.NumV (`Int n),Il.NumT `IntT->par(Bigint.to_string n^"%Z")
  | Il.TupleV xs,Il.TupleT ts->tuple(List.map2(encode ctx)ts xs)
  | Il.ListV xs,Il.IterT(t,Il.List)->"["^String.concat "; " (List.map(encode ctx t)xs)^"]"
  | Il.OptV None,Il.IterT(_,Il.Opt)->"None"
  | Il.OptV(Some x),Il.IterT(t,Il.Opt)->app "Some" [encode ctx t x]
  | Il.CaseV c,Il.VarT(id,args)->
    let ps=match(Data.definition ctx id.it).it with Al.TypD(_,ps,_,_)->ps|_->failwith "not variant" in
    let sub=List.map2(fun p t->p.it,t)ps args in
    let mixop,xs=Domain.Mixfix.split c in
    let fields=List.map(Data.substitute sub)(Data.constructor_fields ctx id.it mixop) in
    app (Data.constructor_name ctx id.it mixop)(List.map2(encode ctx)fields xs)
  | Il.StructV xs,Il.VarT(id,args)->
    let ps=match(Data.definition ctx id.it).it with Al.TypD(_,ps,_,_)->ps|_->failwith "not struct" in
    let sub=List.map2(fun p t->p.it,t)ps args in
    let values=List.map(fun(a,t)->let _,x=List.find(fun(b,_)->Data.atom_key a=Data.atom_key b)xs in encode ctx (Data.substitute sub t)x)(Data.fields ctx id.it) in
    app (Data.record_constructor ctx id.it)values
  | _->failwith("unsupported encoding: "^Il.Print.string_of_typ typ^" value "^V.to_string v)
let typ name=Il.VarT(name $ no_region,[]) $ no_region
let write path data=let f=open_out path in output_string f data;close_out f
(* Digest.file streams the framing from disk: no recursive traversal and no
   whole-tree string is retained. The temporary file is private run evidence. *)
let failtrace_digest root traces =
  let path=Filename.temp_file ~temp_dir:root "failtrace-" ".digest-input" in
  let channel=open_out_bin path in
  Fun.protect ~finally:(fun () -> close_out_noerr channel; Sys.remove path) (fun () ->
    let field s=output_string channel (string_of_int(String.length s)); output_char channel ':'; output_string channel s in
    let pending=ref [traces] and nondeterminism=ref false in
    output_char channel '[';
    while !pending<>[] do
      match !pending with
      | [] -> ()
      | []::rest -> output_char channel ']'; pending:=rest
      | (Util.Attempt.Failtrace(at,msg,children)::siblings)::rest ->
          pending:=siblings::rest;
          if children=[] then (
            output_char channel 'L'; field(string_of_region at);
            let message=msg () in field message;
            if String.starts_with ~prefix:"non-deterministic application of " message then nondeterminism:=true)
          else (output_char channel '['; pending:=children::!pending)
    done;
    close_out channel;
    Digest.to_hex(Digest.file path), !nondeterminism)

let () =
  let root=Sys.argv.(1) and mode=Sys.argv.(2) in
  let open Yojson.Safe.Util in
  let inputs=Yojson.Safe.from_file Sys.argv.(5) |> to_list |> List.map(fun x -> x |> member "path" |> to_string) in
  let start=Unix.gettimeofday() in
  let source=get(Pass.parse inputs) and raw=get(Pass.algo inputs) in
  let al,_=Context.restore_empty_syntax source raw in
  let ctx=match Context.build ~profile:{Coq_ir.name="p4"} al with Ok x->x|Error _->failwith "context" in
  let sim=get(P4spectec.build_sim ~cache:(mode="cached" || (mode="trace-cached" || mode="replay")) ~det:(mode<>"sequential" && mode<>"trace-sequential") ~guard:false (R.AL raw)) in
  let(module Sim:R.SIM)=sim in
  let loaded=Unix.gettimeofday() in
  let includes=Yojson.Safe.from_file Sys.argv.(4) |> to_list |> List.map to_string in
  let path=Sys.argv.(3) in
  Interface.P4.Builtin_P4.init();Sim.Interp.clear();V.Fresh_.refresh();
  let input=try P4.Parse.parse_file_fresh includes path with P4.Error.ParseError(at,message) ->
    let report=`Assoc["mode",`String mode;"outcome",`String "ParseError";
      "parse_error",`Assoc["location",`String(string_of_region at);"message",`String message]] in
    write(Filename.concat root (mode^"-result.json"))(Yojson.Safe.pretty_to_string report);
    print_endline(Yojson.Safe.to_string report); exit 0 in
  let parsed=Unix.gettimeofday() in
  T.reset (mode="trace" || mode="trace-sequential" || mode="slice" || (mode="trace-cached" || mode="replay"));
  let initial=Interface.P4.checkpoint() in
  let result=try Ok(Sim.Interp.eval_rel "Program_ok" [input]) with exn -> Error exn in
  let evaluated=Unix.gettimeofday() in
  let final=Interface.P4.checkpoint() in
  let tag,output,details=match result with
   | Ok(R.Pass [v])->"Success",Some v,[] | Ok(R.Pass _)->"bad-arity",None,[]
   | Ok(R.Fail(R.Unmatch traces))->
       let digest,nondeterminism=failtrace_digest root traces in
       "Unmatch",None,["failtrace_digest",`String digest;"has_nondeterminism",`Bool nondeterminism]
   | Ok(R.Fail(R.Abort d))->"Abort",None,["abort",`Assoc[
       "location",`String(string_of_region d.Diagnostic.region);"message",`String d.message]]
   | Error exn ->
       let _,payload,location,message=T.exception_details exn in
       "HostException",None,["exception",`Assoc["payload",`String payload;"location",`String location;"message",`String message]] in
  let input_text=encode ctx (typ "p4program") input in
  let output_text=match output with None->""|Some v->encode ctx (typ "p4programIR")v in
  let data="From Coq Require Import String Ascii List ZArith NArith.\nFrom ALCoq Require Import Execution.\nFrom P4Spec.Generated Require Import Types_0000.\nImport ListNotations. Open Scope string_scope.\nDefinition case_input : "^Data.type_name ctx "p4program"^" := "^input_text^".\n"^
    (if output_text="" then "" else "Definition case_expected : "^Data.type_name ctx "p4programIR"^" := "^output_text^".\n")^
    "Definition case_final : FreshState := {| next_fresh := "^string_of_int final^" |}.\n" in
  write(Filename.concat root ("coq/CaseData-"^mode^".v"))data;
  let encoded=Unix.gettimeofday() in
  if mode="replay" then Replay_data.run root ctx;
  let value_count=if !(T.enabled) && mode<>"slice" && mode<>"replay" then T.dump(Filename.concat root (mode^".jsonl"))else 0 in
  let finished=Unix.gettimeofday() in
  let report=`Assoc(details @ ["mode",`String mode;"outcome",`String tag;"fresh",`Int final;"initial_fresh",`Int initial;
    "load_seconds",`Float(loaded-.start);"parse_seconds",`Float(parsed-.loaded);
    "eval_seconds",`Float(evaluated-.parsed);"encode_seconds",`Float(encoded-.evaluated);
    "dump_seconds",`Float(finished-.encoded);"events",`Int !(T.serial);"unique_values",`Int value_count;
    "input_coq_bytes",`Int(String.length input_text);"output_coq_bytes",`Int(String.length output_text);
    "input_digest",`String(Digest.to_hex(Digest.string input_text));"output_digest",`String(Digest.to_hex(Digest.string output_text))]) in
  write(Filename.concat root (mode^"-result.json"))(Yojson.Safe.pretty_to_string report);print_endline(Yojson.Safe.to_string report)
