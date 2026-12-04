open Coq_ir
let par x = "(" ^ x ^ ")"
let apply f xs = if xs=[] then f else par (String.concat " " (f::List.map par xs))
(* Internal references are opaque tokens until a complete binder scope is
   rendered. Raw Coq primitives/lambdas/globals never contain these tokens. *)
let local_tokens = Hashtbl.create 128
let local_sources = Hashtbl.create 128
let identifier source =
  match Hashtbl.find_opt local_tokens source with
  | Some token -> token
  | None ->
      let token = "__al_local_" ^ string_of_int (Hashtbl.length local_tokens) in
      Hashtbl.add local_tokens source token; Hashtbl.add local_sources token source;
      token
let source_identifier token = Hashtbl.find_opt local_sources token
let is_local token = Hashtbl.mem local_sources token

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
      else if not quoted && Naming.character c then (
        let stop = ref (i+1) in
        while !stop < length && Naming.character source.[!stop] do incr stop done;
        let token = String.sub source i (!stop-i) in
        let qualified = (i > 0 && source.[i-1] = '.') ||
          (!stop+1 < length && source.[!stop] = '.' && Naming.initial source.[!stop+1]) in
        Buffer.add_string b (if qualified then token else replace token);
        visit !stop false 0)
      else (Buffer.add_char b c; visit (i+1) quoted 0)) in
  visit 0 false 0; Buffer.contents b
let identifiers source =
  let result = ref [] in
  ignore (map_identifiers (fun token -> result := token :: !result; token) source);
  List.rev !result
let local_name source =
  let prefixes = ["#arg", "input_"; "#public", "input_";
    "#temp", "result_"; "#property_return", "result_";
    "#iteration-capture-", "captured_"; "#iteration-tail-", "iteration_tail_"] in
  match List.find_opt (fun (prefix, _) -> String.starts_with ~prefix source) prefixes with
  | Some (prefix, role) -> Naming.identifier (role ^
      String.sub source (String.length prefix) (String.length source - String.length prefix))
  | None ->
      if source = "#result" then "result"
      else if String.starts_with ~prefix:"$" source then
        Naming.identifier (String.sub source 1 (String.length source-1))
      else Naming.identifier source
let finish source =
  let tokens = identifiers source in
  let reserved = Hashtbl.create 64 and names = Hashtbl.create 32 in
  List.iter (fun token -> if not (is_local token) then Hashtbl.replace reserved token ()) tokens;
  List.iter (fun token -> match source_identifier token with
    | None -> ()
    | Some original when not (Hashtbl.mem names token) ->
        let base = local_name original in
        let rec available n =
          let name = if n=0 then base else base ^ "_" ^ string_of_int n in
          if Hashtbl.mem reserved name then available (n+1) else name in
        let name = available 0 in
        Hashtbl.add names token name; Hashtbl.replace reserved name ()
    | Some _ -> ()) tokens;
  map_identifiers (fun token -> Option.value ~default:token (Hashtbl.find_opt names token)) source
let tuple xs = match xs with []->"tt" | [x]->x | _->par(String.concat ", " xs)
let call_constructor name = "Call_" ^ name
let reference_constructor name = "Ref_" ^ name
let rec expression e =
  match e.term with
  | Variable name -> identifier name
  | Literal code -> code
  | Constructor (name,args) | Primitive (name,args) -> apply name (List.map expression args)
  | Tuple xs -> tuple (List.map expression xs)
  | Projection (e,name) -> apply name [expression e]
  | Lambda (bindings,e) -> par("fun " ^ String.concat " " (List.map binding bindings) ^ " => " ^ expression e)
  | Apply (f,args) -> apply (expression f) (List.map expression args)
  | Match_term (scrutinee,arms) -> par("match " ^ expression scrutinee ^ " with " ^
      String.concat " " (List.map (fun (pattern,e)->"| " ^ pattern ^ " => " ^ expression e) arms) ^ " end")
  | Function name -> reference_constructor name
and binding (b:binding) = par(identifier b.name ^ " : " ^ Emit_data.render_type b.typ)
