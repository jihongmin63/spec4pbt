(* Disposable observational recorder. Never evaluates source expressions. *)
open Lang
open Util.Source
type result = Success of Il.value list | Unmatch | Error | Exception of string
type event = { id:int; parent:int; kind:string; name:string; location:string; types:Il.typ list;
               inputs:Il.value list; before:int; mutable after:int;
               mutable result:result; mutable exception_info:(string * string * string * string) option; mutable complete:bool }
let function_values : (int, string) Hashtbl.t = Hashtbl.create 256
let enabled = ref false
let events : event list ref = ref []
let stack : event list ref = ref []
let serial = ref 0
let names = Hashtbl.create 4096
let intern name = match Hashtbl.find_opt names name with Some name->name | None->Hashtbl.add names name name;name
let enter ?(location="") kind name types inputs before =
  if not !enabled then None else (
    incr serial;
    let e={id= !serial;parent=(match !stack with []->0|e::_->e.id);kind;name=intern name;location;types;inputs;before;after=before;result=Unmatch;exception_info=None;complete=false} in
    events:=e::!events;stack:=e::!stack;Some e)
let note_exception token exn = match token with None -> () | Some e ->
 let module Run = Runtime.Dynamic_Runner.Signature in
 let info = match exn with
 | Run.ExternError (Run.Unmatch _) -> "ExternalRaised", "Unmatch", "", ""
 | Run.ExternError (Run.Abort d) -> "ExternalRaised", "Abort", string_of_region d.Diagnostic.region, d.message
 | Assert_failure (file,line,col) -> "HostRaised", "Assert_failure", Printf.sprintf "%s:%d:%d" file line col, "assertion failed"
 | Invalid_argument msg -> "HostRaised", "Invalid_argument", "", msg
 | _ -> "HostRaised", "Uncaught", "", Printexc.to_string exn in
 e.exception_info <- Some info
let leave token result after = match token with None -> () | Some e ->
  e.after<-after;e.result<-result;e.complete<-true;
  (match !stack with top::rest when top.id=e.id -> stack:=rest | _->failwith "trace stack corruption")
let reset flag = Hashtbl.clear function_values;enabled:=flag;events:=[];stack:=[];serial:=0
let binding name value =
  let token=enter "binding" name [] [value] (-1) in leave token (Success []) (-1)
let snapshot () = List.rev !events
let dump path =
  let channel=open_out path in
  let line json = output_string channel (Yojson.Safe.to_string json); output_char channel '\n' in
  let values=Hashtbl.create 65536 in
  let rec value (v:Il.value) =
    let id=v.note.vid in
    if not(Hashtbl.mem values id) then (
      Hashtbl.add values id ();
      let refs xs=`List(List.map(fun v->`Int(value v))xs) in
      let node=match v.it with
      | Il.BoolV b -> `List[`String "bool";`Bool b]
      | Il.NumV n -> `List[`String "number";Il.num_to_yojson n]
      | Il.TextV s -> `List[`String "text";`String s]
      | Il.TupleV xs -> `List[`String "tuple";refs xs]
      | Il.ListV xs -> `List[`String "list";refs xs]
      | Il.OptV x -> `List[`String "option";(match x with None->`Null|Some x->`Int(value x))]
      | Il.StructV fs -> `List[`String "struct";`List(List.map(fun(a,v)->`List[Il.atom_to_yojson a;`Int(value v)])fs)]
      | Il.CaseV c -> let op,xs=Domain.Mixfix.split c in `List[`String "case";Domain.Mixfix.mixop_to_yojson op;refs xs]
      | Il.FuncV id -> `List[`String "function";`String id.it]
      | Il.ExternV j -> `List[`String "extern";j] in
      line(`Assoc["record",`String "value";"id",`Int id;"type",Il.typ_to_yojson(v.note.typ $ no_region);"node",node]));id in
  List.iter(fun e->
    let inputs=List.map(fun v->`Int(value v))e.inputs in
    let tag,outputs,detail=match e.result with
    | Success vs->"Success",List.map(fun v->`Int(value v))vs,""
    | Unmatch->"Unmatch",[],"" | Error->"Err",[],"" | Exception s->"Exception",[],s in
    line(`Assoc["record",`String "event";"id",`Int e.id;"parent",`Int e.parent;
      "kind",`String e.kind;"name",`String e.name;"location",`String e.location;"types",`List(List.map Il.typ_to_yojson e.types);
      "inputs",`List inputs;"outputs",`List outputs;"outcome",`String tag;"detail",`String detail;
      "exception",(match e.exception_info with None -> `Null | Some(origin,payload,location,message)->`Assoc["origin",`String origin;"payload",`String payload;"location",`String location;"message",`String message]);
      "before",`Int e.before;"after",`Int e.after;"complete",`Bool e.complete])) (snapshot());
  close_out channel;Hashtbl.length values
