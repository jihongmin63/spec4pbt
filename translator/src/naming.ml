(* Deterministic Coq identifiers. Supported inputs have no global name
   collisions; this module escapes syntax, not declaration namespaces. *)
let reserved = [
  "as"; "at"; "cofix"; "else"; "end"; "exists"; "exists2"; "fix";
  "for"; "forall"; "fun"; "if"; "in"; "let"; "match"; "mod";
  "Prop"; "return"; "Set"; "then"; "Type"; "using"; "where"; "with";
  "Definition"; "Inductive"; "CoInductive"; "Record"; "Structure";
  "Fixpoint"; "CoFixpoint"; "Theorem"; "Lemma"; "Proof"; "Qed";
  "Module"; "Section"; "End"; "Variable"; "Variables"; "Parameter";
  "Parameters"; "Axiom"; "Axioms"; "Hypothesis"; "Hypotheses";
]
let initial = function 'a'..'z' | 'A'..'Z' | '_' -> true | _ -> false
let character = function 'a'..'z' | 'A'..'Z' | '0'..'9' | '_' | '\'' -> true | _ -> false
let fragment source =
  let result = Buffer.create (String.length source) in
  String.iter (fun c ->
    if character c then Buffer.add_char result c
    else Buffer.add_string result (Printf.sprintf "_x%02x_" (Char.code c))) source;
  Buffer.contents result
let identifier source =
  let name = fragment source in
  if name = "" || name = "_" || not (initial name.[0]) || List.mem name reserved
  then "coq_" ^ name else name

let type_name source = identifier ("type_" ^ fragment source)
let record_constructor base = base ^ "_make"
let field_name base field = base ^ "_load_" ^ fragment field
let extern_constructor base = base ^ "_external"
let simple_prefix mixop =
  let atom a = match a.Util.Source.it with
    | Domain.Atom.Keyword name -> Some name
    | Domain.Atom.Tag name -> Some ("_" ^ name)
    | _ -> None in
  match mixop with
  | Domain.Mixfix.Atom a -> atom a
  | Domain.Mixfix.Seq (Domain.Mixfix.Atom a :: args)
    when List.for_all (function Domain.Mixfix.Arg () -> true | _ -> false) args -> atom a
  | _ -> None
let variant_name base mixops ordinal =
  let mixop = List.nth mixops ordinal in
  match simple_prefix mixop with
  | Some spelling when spelling <> "" && String.for_all character spelling &&
      List.length (List.filter (fun other -> simple_prefix other = Some spelling) mixops) = 1 ->
      base ^ "_" ^ spelling
  | _ -> base ^ "_variant_" ^ string_of_int ordinal

(* Delimiters retain nesting and every application argument. The existing
   registry still deduplicates source/target pairs; there is no suffix allocator. *)
let rec type_token = function
  | Coq_ir.Unit -> "unit" | Bool -> "bool" | Nat -> "N" | Int -> "Z" | Text -> "string"
  | Type_parameter name -> name
  | Named (name, []) -> name
  | Named (name, args) -> name ^ "_of_" ^ tokens args ^ "_end"
  | List t -> "list_" ^ type_token t ^ "_end"
  | Option t -> "option_" ^ type_token t ^ "_end"
  | Product ts -> "product_" ^ tokens ts ^ "_end"
  | Function_ref {parameters; inputs; output} ->
      "function_" ^ String.concat "_" parameters ^ "_from_" ^ tokens inputs ^
      "_to_" ^ type_token output ^ "_end"
and tokens ts = String.concat "_and_" (List.map type_token ts)

(* Only binders in one scope are allocated. Global declaration names retain
   their deterministic source-derived spelling. *)
let scoped_names ~reserved bindings =
  let used = Hashtbl.create 64 in
  List.iter (fun name -> Hashtbl.replace used name ()) reserved;
  List.map (fun (identity, base) ->
    let rec available index =
      let name = if index = 0 then base else base ^ "_" ^ string_of_int index in
      if Hashtbl.mem used name then available (index + 1) else name in
    let name = available 0 in
    Hashtbl.add used name ();
    identity, name) bindings
