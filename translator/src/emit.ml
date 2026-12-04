open Coq_ir
include Render
let external_model_file = ref ""

let namespace ctx =
  match ctx.Context.profile.name with
  | "p4" -> "P4Spec"
  | "wasm" -> "WasmSpec"
  | "candidate" -> "CandidateSpec"
  | name when String.starts_with ~prefix:"candidate_v" name ->
      "CandidateV" ^ String.sub name 11 (String.length name - 11) ^ "Spec"
  | _ -> "FixtureSpec"
let type_parameters ctx (signature:Context.signature) = List.map(fun p->Data.parameter_name ctx p.Util.Source.it)signature.type_parameters
let param_binders ps = String.concat " " (List.map(fun p->par(p^" : Type"))ps @ List.map(fun p->par(p ^ "_ops"^" : ValueOps "^p))ps)
let parameter_values ps = ps @ List.map(fun p->p ^ "_ops")ps
let result_type ctx (signature:Context.signature) =
  match List.map(Lower_expr.typ ctx)signature.output_types with []->Unit|[t]->t|ts->Product ts
let signature_inputs ctx (signature:Context.signature) = List.map(fun p->Lower_expr.typ ctx(List.nth signature.argument_types p))signature.input_positions
let declarations ctx = List.filter(fun(d:Context.declaration)->Option.is_some d.signature)ctx.Context.declarations
let references ctx =
  let json=Context.to_json ctx in
  let names=match json with `Assoc fields -> (match List.assoc_opt "function_references" fields with
      | Some(`List refs)->List.filter_map(function `Assoc fields ->
          (match List.assoc_opt "global_declaration" fields,List.assoc_opt "reference" fields with Some(`String _),Some(`String name)->Some name|_->None)|_->None)refs
      | _->[])|_->[] in
  List.filter(fun(d:Context.declaration)->d.namespace="dec" && List.mem d.source_name names)ctx.Context.declarations
let header ctx imports =
  "From Coq Require Import String Ascii List Bool ZArith Arith.\nFrom ALCoq Require Import Execution Values.\n" ^
  (if imports=[] then "" else "From " ^ namespace ctx ^ ".Generated Require Import " ^ String.concat " " imports ^ ".\n") ^
  "Import ListNotations.\nOpen Scope string_scope.\nSet Universe Polymorphism.\nUnset Implicit Arguments.\n"
let render_references ctx =
  let b=Buffer.create 10000 in let line s=Buffer.add_string b(s^"\n") in
  line(header ctx ["Types_0000"]);
  line "Unset Universe Polymorphism.";line "Unset Elimination Schemes.";
  line "Inductive FunctionRef : Type -> Type -> Type :=";
  List.iter(fun(d:Context.declaration)->let s=Option.get d.signature in let ps=type_parameters ctx s in
    line("| " ^ reference_constructor d.generated_name ^ " : " ^
      (if ps=[]then ""else "forall " ^ param_binders ps ^ ", ") ^
      "FunctionRef " ^ Emit_data.render_type(Product(signature_inputs ctx s)) ^ " " ^ Emit_data.render_type(result_type ctx s))) (references ctx);
  line ".";
  line "Definition function_ref_name {A B} (r : FunctionRef A B) : string :=";
  line "match r with";
  List.iter(fun(d:Context.declaration)->let ps=type_parameters ctx(Option.get d.signature) in
    line("| " ^ String.concat " " (reference_constructor d.generated_name::List.map(fun _->"_")(parameter_values ps)) ^ " => " ^ Emit_data.quote("$"^d.source_name)))(references ctx);
  line "end.";
  line "Definition function_ref_ops {A B} : ValueOps (FunctionRef A B) := {| equal_value := fun a b => String.eqb (function_ref_name a) (function_ref_name b); compare_value := fun _ _ => Eq; print_value := fun _ a => function_ref_name a; unparse_value := fun _ => None |}.";
  Buffer.contents b
let render_calls ctx =
  let b=Buffer.create 30000 in let line s=Buffer.add_string b(s^"\n") in
  line(header ctx ["Types_0000";"References"]);line "Unset Universe Polymorphism.";line "Unset Elimination Schemes.";line "Inductive Call : Type -> Type :=";
  List.iter(fun(d:Context.declaration)->let s=Option.get d.signature in let ps=type_parameters ctx s in
    let arrow=List.map Emit_data.render_type(signature_inputs ctx s) @ ["Call " ^ Emit_data.render_type(result_type ctx s)] in
    line("| " ^ call_constructor d.generated_name ^ " : " ^ (if ps=[]then""else"forall "^param_binders ps^", ") ^ String.concat " -> " arrow))(declarations ctx);
  line "| ApplyReference : forall A B, FunctionRef A B -> A -> Call B.";
  line "Arguments ApplyReference {A B} _ _.";
  Buffer.contents b
let render_relations ctx =
  (* A public callable may share a spelling with a type in Types_0000. *)
  let binding (b : binding) = par (identifier b.name ^ " : " ^
    Emit_data.render_type_with (fun name -> "Types_0000." ^ name) b.typ) in
  header ctx ["Types_0000";"References";"Calls";"InductiveRelations"] ^ String.concat "\n"(List.map(fun(d:Context.declaration)->
    let s=Option.get d.signature in let ps=type_parameters ctx s in
    let arguments=List.mapi(fun i typ->{name="#public"^string_of_int i;typ=Lower_expr.typ ctx typ})s.argument_types in
    let outputs=if d.namespace="rel" then List.map(List.nth arguments)s.output_positions else [{name="#result";typ=result_type ctx s}] in
    let inputs=List.map(List.nth arguments)s.input_positions in
    let out=tuple(List.map(fun(b:binding)->identifier b.name)outputs) in
    let args=if d.namespace="rel"then arguments else arguments@outputs in
    let values=parameter_values ps@List.map(fun(b:binding)->identifier b.name)args in
    let public=apply d.generated_name values in
    let execution = Execution_api.start_call d.generated_name (parameter_values ps)
      (List.map(fun(b:binding)->identifier b.name)inputs)
      "{| next_fresh := 0 |}" ("Success " ^ par out) "final" in
    let definition="Definition " ^ d.generated_name ^ " " ^ param_binders ps ^ " " ^ String.concat " " (List.map binding args) ^ " : Prop :=\n" ^
      "exists final, " ^ execution ^ ".\n" in
    if d.kind="ExternRelD" || d.kind="ExternDecD" then
      let external_name="External_"^d.generated_name in
      definition ^ "Definition " ^ external_name ^ " " ^ param_binders ps ^ " " ^ String.concat " " (List.map binding args) ^
      " : Prop := " ^ public ^ ".\n" ^
      "Lemma " ^ external_name ^ "_realized " ^ param_binders ps ^ " " ^ String.concat " " (List.map binding args) ^
      " : " ^ apply external_name values ^ " -> " ^ public ^ ".\nProof. exact (fun evidence => evidence). Qed.\n"
    else definition)(declarations ctx))
let rec mkdir path = if not(Sys.file_exists path)then(mkdir(Filename.dirname path);Unix.mkdir path 0o755)
let write_file path text = let file=open_out path in Fun.protect ~finally:(fun()->close_out file)(fun()->output_string file (Naming.finish_parameters text))
exception Direct_unsupported of Coq_ir.diagnostic list
let write ?(normalize_computations = false) ~out_dir ctx ~data ~bodies = try
  let direct = match Inductive_emit.render ~normalize_computations ctx bodies with
    | Ok source -> source
    | Error diagnostics -> raise (Direct_unsupported diagnostics) in
  let generated=Filename.concat out_dir "Generated" in mkdir generated;
  write_file(Filename.concat generated "Types_0000.v")(Emit_data.render ctx data);
  write_file(Filename.concat generated "Casts.v")(header ctx ["Types_0000"] ^ Casts.render ctx data);
  write_file(Filename.concat generated "References.v")(render_references ctx);
  write_file(Filename.concat generated "Calls.v")(render_calls ctx);
  (fun chunks ->
    let external_code=if !external_model_file="" then "" else
      let channel=open_in !external_model_file in Fun.protect ~finally:(fun()->close_in channel)
        (fun()->really_input_string channel(in_channel_length channel)) in
    write_file(Filename.concat generated "ExternalModels.v")
      (header ctx ["Types_0000";"Casts";"References";"Calls"] ^ external_code);
    let previous = ref ["ExternalModels"] in
    List.iteri (fun index source ->
      let name = Printf.sprintf "InductiveRelations_%04d" index in
      write_file (Filename.concat generated (name ^ ".v"))
        (header ctx (["Types_0000";"Casts";"References";"Calls"] @ !previous) ^
         (match ctx.Context.profile.name with
          | "p4" -> "From ALCoq.Builtins Require Import Common P4.\n"
          | "wasm" -> "From ALCoq.Builtins Require Import Common P4 WasmScalar WasmFloat WasmVector WasmExecution.\n"
          | _ -> "") ^ source);
      previous := !previous @ [name]) chunks;
    write_file (Filename.concat generated "InductiveRelations.v")
      (header ctx [] ^ "From " ^ namespace ctx ^ ".Generated Require Export " ^
       String.concat " " !previous ^ ".\n")) direct;
  write_file(Filename.concat out_dir "replay-metadata.json") (Yojson.Safe.pretty_to_string !Inductive_emit.replay_metadata);
  write_file(Filename.concat generated "Relations_0000.v")(Render.finish (render_relations ctx));
  write_file(Filename.concat out_dir "Spec.v")("From " ^ namespace ctx ^ ".Generated Require Export Types_0000 References Calls Relations_0000 InductiveRelations.\n");
  Ok()
with Data.Unsupported d->Error[d]
   | Direct_unsupported diagnostics -> Error diagnostics
   | exn->Error[{stage="emission";location=Util.Source.no_region;construct="Coq";reason=Printexc.to_string exn}]
