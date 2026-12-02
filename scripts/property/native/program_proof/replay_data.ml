open Util.Source
open Lang
module T=Interp.Interp_Al.Proof_trace
let par s="("^s^")"
let app f xs=if xs=[] then f else par(String.concat " " (f::List.map par xs))
let tuple=function []->"tt"|[x]->x|xs->par(String.concat ", " xs)
let run root ctx =
 let b=Buffer.create 1000000 and memo=Hashtbl.create 100000 and intern=Hashtbl.create 100000 and serial=ref 0 in
 Buffer.add_string b "From Coq Require Import String Ascii List ZArith NArith.\nFrom ALCoq Require Import Execution Values.\nFrom P4Spec.Generated Require Import Types_0000 References.\nImport ListNotations. Open Scope string_scope.\n";
 let target_type t=Data.type_of_al ctx ~parameters:[] t in
 let typ t=Emit_data.render_type(target_type t) in
 let rec enc t (v:Il.value)=
  let t=Data.unfold_alias ctx t in
  let ty=typ t in
  let key=ty,v.note.vid in
  match Hashtbl.find_opt memo key with Some s->s|None->
  let body=match v.it,t.it with
  | Il.BoolV x,Il.BoolT->string_of_bool x | Il.TextV x,Il.TextT->Emit_data.quote x
  | Il.NumV (`Nat n | `Int n),Il.NumT kind ->par(Bigint.to_string n^(if kind=`NatT then "%N" else "%Z"))
  | Il.TupleV xs,Il.TupleT ts->tuple(List.map2 enc ts xs)
  | Il.ListV xs,Il.IterT(t,Il.List)->"["^String.concat "; " (List.map(enc t)xs)^"]"
  | Il.OptV x,Il.IterT(t,Il.Opt)->(match x with None->"None"|Some x->app "Some" [enc t x])
  | Il.CaseV c,Il.VarT(id,args)->
    let ps=match(Data.definition ctx id.it).it with Al.TypD(_,ps,_,_)->ps|_->assert false in
    let sub=List.map2(fun p t->p.it,t)ps args in
    let op,xs=Domain.Mixfix.split c in
    app("@" ^ Data.constructor_name ctx id.it op)(List.map typ args @ List.map2 enc (List.map(Data.substitute sub)(Data.constructor_fields ctx id.it op))xs)
  | Il.StructV xs,Il.VarT(id,args)->
    let ps=match(Data.definition ctx id.it).it with Al.TypD(_,ps,_,_)->ps|_->assert false in
    let sub=List.map2(fun p t->p.it,t)ps args in
    app("@" ^ Data.record_constructor ctx id.it)(List.map typ args @ List.map(fun(a,t)->
      let _,v=List.find(fun(c,_)->Data.atom_key a=Data.atom_key c)xs in enc(Data.substitute sub t)v)(Data.fields ctx id.it))
  | Il.FuncV id,Il.FuncT([],_,_)->
    let name=Option.value(Hashtbl.find_opt T.function_values v.note.vid)~default:id.it in
    let d=match Context.find ctx ~namespace:"dec" name with Some d->d|None->failwith("unresolved function reference: "^name)in
    if (Option.get d.signature).type_parameters<>[] then failwith("polymorphic function value: "^id.it);
    "Ref_" ^ d.generated_name
  | Il.ExternV _,_ -> failwith "external opaque value needs a concrete representation model"
  | _->failwith("unsupported replay value "^Il.Print.string_of_typ t^" / "^Il.Print.string_of_value v) in
  let name=match Hashtbl.find_opt intern(ty,body)with Some n->n|None->
    incr serial;let name="tv_"^string_of_int !serial in
    Buffer.add_string b ("Definition "^name^" : "^ty^" := "^body^".\n");
    Hashtbl.add intern(ty,body)name;name in
  Hashtbl.add memo key name;name in
 let events=T.snapshot() in
 let table=Hashtbl.create 600000 and owners=Hashtbl.create 600000 in
 let supported e=List.mem e.T.kind ["rel";"func";"rule";"clause";"cache-hit-func";"cache-hit-rel"] in
 List.iter(fun(e:T.event)->Hashtbl.add table e.id e;
   let owner=if e.parent=0 then 0 else let parent=Hashtbl.find table e.parent in
     if supported parent then parent.id else Hashtbl.find owners parent.id in
   Hashtbl.add owners e.id owner)events;
 let rec caller e=if e.T.kind="rel" || e.kind="func" then e else caller(Hashtbl.find table e.parent) in
 let rows=List.filter_map(fun(e:T.event)->if not(supported e)then None else
  let call=caller e in
  let d=Option.get(Context.find ctx ~namespace:(if call.kind="rel"then "rel"else "dec")call.name)in
  let sig_=Option.get d.signature in
  let sub=List.map2(fun p t->p.it,t)sig_.type_parameters call.types in
  let subst=Data.substitute sub in
  let input_types=List.map(fun i->subst(List.nth sig_.argument_types i))sig_.input_positions in
  let output_types=List.map subst sig_.output_types in
  let values=if e.kind="cache-hit-rel" || e.kind="cache-hit-func" then call.inputs else e.inputs in
  let inputs=List.map2 enc input_types values in
  let out=match e.result with
    | T.Success vs -> "Success " ^ par(tuple(List.map2 enc output_types vs))
    | T.Unmatch -> "Unmatch"
    | _ -> failwith("error replay needs structured cause certificate: " ^ e.name) in
  let type_args=List.map typ call.types @ List.map(fun t->Emit_data.ops_expr(target_type t))call.types in
  Some(`Assoc["complete",`Bool e.complete;"id",`Int e.id;"parent",`Int(Hashtbl.find owners e.id);"kind",`String e.kind;
   "source",`String e.name;"location",`String e.location;"target",`String d.generated_name;
   "args",`List(List.map(fun x->`String x)(type_args@inputs));"outcome",`String out;
   "before",`Int e.before;"after",`Int e.after]))events in
 let f=open_out(Filename.concat root "coq/TraceData.v")in output_string f(Buffer.contents b);close_out f;
 Yojson.Safe.to_file(Filename.concat root "replay-events.json")(`List rows);
 Printf.printf "replay data: %d events, %d interned definitions, %d bytes\n%!" (List.length rows) !serial (Buffer.length b)
