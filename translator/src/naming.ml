(* Deterministic Coq identifiers. Supported inputs have no global name
   collisions; this module escapes syntax, not declaration namespaces. *)
let reserved = [
  "as"; "at"; "cofix"; "else"; "end"; "exists"; "exists2"; "fix";
  "for"; "forall"; "fun"; "if"; "in"; "let"; "match"; "mod";
  "Prop"; "SProp"; "return"; "Set"; "then"; "Type"; "using"; "where"; "with";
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

(* Coq strings double quotes and do not use backslash escapes. Qualified
   constants and comments are opaque to local-reference substitution. *)
let map_identifiers replace source =
  let b = Buffer.create (String.length source) in
  let length = String.length source in
  let rec visit i quoted comment =
    if i < length then (
      let c = source.[i] in
      let pair a d = i + 1 < length && c = a && source.[i+1] = d in
      if not quoted && pair '(' '*' then (
        Buffer.add_string b "(*"; visit (i+2) false (comment+1))
      else if comment > 0 && pair '*' ')' then (
        Buffer.add_string b "*)"; visit (i+2) false (comment-1))
      else if comment > 0 then (Buffer.add_char b c; visit (i+1) false comment)
      else if quoted && pair '"' '"' then (
        Buffer.add_string b "\"\""; visit (i+2) true 0)
      else if c = '"' then (Buffer.add_char b c; visit (i+1) (not quoted) 0)
      else if not quoted && character c then (
        let stop = ref (i+1) in
        while !stop < length && character source.[!stop] do incr stop done;
        let token = String.sub source i (!stop-i) in
        let qualified = (i > 0 && source.[i-1] = '.') ||
          (!stop+1 < length && source.[!stop] = '.' && initial source.[!stop+1]) in
        Buffer.add_string b (if qualified then token else replace token);
        visit !stop false 0)
      else (Buffer.add_char b c; visit (i+1) quoted 0)) in
  visit 0 false 0; Buffer.contents b
let identifiers source =
  let result = ref [] in
  ignore (map_identifiers (fun token -> result := token :: !result; token) source);
  List.rev !result
(* Type parameters have their own identity space. They must not be mistaken
   for value captures by Render, nor captured by generated x/eval_start/etc. *)
let parameter_tokens = Hashtbl.create 32
let parameter_sources = Hashtbl.create 32
let parameter name =
  match Hashtbl.find_opt parameter_tokens name with
  | Some token -> token
  | None ->
      let token = "__al_type_parameter_" ^ string_of_int (Hashtbl.length parameter_tokens) in
      Hashtbl.add parameter_tokens name token;
      Hashtbl.add parameter_sources token name;
      token
let parameter_spelling token =
  match Hashtbl.find_opt parameter_sources token with
  | Some name -> identifier name
  | None -> token
let parameter_reference token =
  if Hashtbl.mem parameter_sources token then Some (token, false)
  else if String.ends_with ~suffix:"_ops" token then
    let base = String.sub token 0 (String.length token - 4) in
    if Hashtbl.mem parameter_sources base then Some (base, true) else None
  else None
let finish_parameter_scope source =
  let tokens = identifiers source in
  let used = Hashtbl.create 64 and names = Hashtbl.create 32 and ops = Hashtbl.create 32 in
  List.iter (fun token -> match parameter_reference token with
    | None -> Hashtbl.replace used token ()
    | Some (base, true) -> Hashtbl.replace ops base ()
    | Some (_, false) -> ()) tokens;
  let name base = match Hashtbl.find_opt names base with
    | Some name -> name
    | None ->
        let original = parameter_spelling base in
        let rec available index =
          let candidate = if index = 0 then original else original ^ "_" ^ string_of_int index in
          if Hashtbl.mem used candidate ||
             (Hashtbl.mem ops base && Hashtbl.mem used (candidate ^ "_ops"))
          then available (index + 1) else candidate in
        let result = available 0 in
        Hashtbl.replace used result ();
        if Hashtbl.mem ops base then Hashtbl.replace used (result ^ "_ops") ();
        Hashtbl.add names base result;
        result in
  map_identifiers (fun token -> match parameter_reference token with
    | None -> token
    | Some (base, is_ops) -> name base ^ if is_ops then "_ops" else "") source
let finish_parameters source =
  (* Generated declarations terminate with a period at the end of a line.
     Keep mutual definitions together, but don't reserve names from unrelated
     declarations. The lexer still keeps quoted strings and comments opaque. *)
  let pending = Buffer.create 1024 and output = Buffer.create (String.length source) in
  let flush () = Buffer.add_string output (finish_parameter_scope (Buffer.contents pending));
    Buffer.clear pending in
  let lines = String.split_on_char '\n' source in
  let line_count = List.length lines in
  List.iteri (fun index line ->
    Buffer.add_string pending line;
    if index + 1 < line_count then Buffer.add_char pending '\n';
    if String.ends_with ~suffix:"." (String.trim line) then flush ()) lines;
  flush (); Buffer.contents output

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
  | Type_parameter name -> parameter_spelling name
  | Named (name, []) -> name
  | Named (name, args) -> name ^ "_of_" ^ tokens args ^ "_end"
  | List t -> "list_" ^ type_token t ^ "_end"
  | Option t -> "option_" ^ type_token t ^ "_end"
  | Product ts -> "product_" ^ tokens ts ^ "_end"
  | Function_ref {parameters; inputs; output} ->
      "function_" ^ String.concat "_" (List.map parameter_spelling parameters) ^ "_from_" ^ tokens inputs ^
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
