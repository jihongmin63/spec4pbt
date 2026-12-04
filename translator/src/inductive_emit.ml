open Coq_ir

exception Unsupported of string
let external_bindings : (string * string) list ref = ref []
let replay_metadata : Yojson.Safe.t ref = ref (`List [])

type relation = {
  name : string;
  parameters : string list;
  extra_quantifiers : (string * string) list;
  arguments : string list;
  output : typ;
  mutable constructors : string list;
}

type environment = (binding * string) list

type path = {
  relation : relation;
  indices : string list;
  state : string;
  variables : (string * string) list;
  premises : string list;
  environment : environment;
}

let parenthesize s = "(" ^ s ^ ")"
let applied name values = String.concat " " (name :: List.map parenthesize values)
let variable (binding : binding) = Render.identifier binding.name

(* Each listed P4 helper reduces to Return, Unmatched, or Raise after its
   arguments are supplied. A new helper needs an explicit review here; Fresh
   is handled separately below because it changes FreshState. *)
let terminal_p4_helpers = [
  "sum_nat"; "max_nat"; "min_nat"; "sum_int"; "max_int"; "min_int";
  "text_to_int"; "int_to_text"; "split_text"; "strip_prefix";
  "strip_suffix"; "strip_all_whitespace"; "rev_"; "concat_";
  "partition_"; "assoc_"; "sort_"; "distinct_";
  "intersect_set"; "union_set"; "unions_set"; "diff_set";
  "sub_set"; "eq_set"; "find_map"; "find_maps"; "add_map";
  "adds_map"; "update_map"; "print_"; "bitstr_to_int";
  "int_to_bitstr"; "bits_to_int_unsigned"; "bits_to_int_signed";
  "int_to_bits_unsigned"; "int_to_bits_signed"; "pow2"; "shl";
  "shr"; "shr_arith"; "bneg"; "band"; "bxor"; "bor";
  "bitacc"; "bitacc_replace";
]

let terminal_primitive profile helper =
  (profile = "p4" || profile = "wasm") &&
  (List.exists (fun name ->
     String.starts_with ~prefix:("(@P4." ^ name ^ " Call") helper)
     terminal_p4_helpers ||
   (profile = "wasm" && String.starts_with ~prefix:"(WasmScalar.lift " helper))

let string_of_path path outcome final =
  applied path.relation.name (path.indices @ [outcome; final])

let counter = ref 0
let fresh prefix = incr counter; prefix ^ string_of_int !counter

let add_variable path name typ =
  {path with variables = path.variables @ [name, typ]}

let add_premise path premise =
  {path with premises = path.premises @ [premise]}

let add_environment path (binding : binding) value =
  {path with environment = (binding, value) ::
      List.filter (fun ((old : binding), _) -> old.name <> binding.name) path.environment}

let emit path outcome final =
  let binders = String.concat " " (List.map (fun (name, typ) ->
      "(" ^ name ^ " : " ^ typ ^ ")") path.variables) in
  let premises = String.concat "" (List.map (fun p -> p ^ " -> ") path.premises) in
  incr counter;
  let constructor = "| " ^ Execution_api.case_name path.relation.name !counter ^ " : forall " ^ binders ^ ", " ^
      premises ^ string_of_path path outcome final in
  path.relation.constructors <- path.relation.constructors @ [Render.finish constructor]

let is_word = function
  | 'a'..'z' | 'A'..'Z' | '0'..'9' | '_' | '\'' -> true
  | _ -> false

let identifiers ?(generated_only = true) source =
  Render.identifiers source |> List.filter (fun token -> not generated_only || Render.is_local token)

let substitute (environment : environment) source =
  let table = List.map (fun ((binding : binding), value) -> variable binding, parenthesize value) environment in
  Render.map_identifiers (fun token ->
    if Render.is_local token then Option.value ~default:token (List.assoc_opt token table)
    else token) source

let without_names names environment =
  List.filter (fun ((binding : binding), _) ->
    not (List.mem (variable binding) names)) environment

let rec render_expression environment value =
  match value.term with
  | Variable name ->
      (match List.find_opt (fun ((binding : binding), _) -> binding.name = name) environment with
       | Some (_, replacement) -> parenthesize replacement
       | None -> Render.identifier name)
  | Literal code -> substitute environment code
  | Constructor (name, arguments) ->
      Render.apply name (List.map (render_expression environment) arguments)
  | Primitive (name, arguments) ->
      Render.apply (substitute environment name)
        (List.map (render_expression environment) arguments)
  | Tuple values -> Render.tuple (List.map (render_expression environment) values)
  | Projection (record, name) -> Render.apply name [render_expression environment record]
  | Lambda (bindings, body) ->
      let bound = List.map variable bindings in
      let scoped = without_names bound environment in
      Render.par ("fun " ^ String.concat " " (List.map Render.binding bindings) ^
                  " => " ^ render_expression scoped body)
  | Apply (fn, arguments) ->
      Render.apply (render_expression environment fn)
        (List.map (render_expression environment) arguments)
  | Match_term (scrutinee, arms) ->
      Render.par ("match " ^ render_expression environment scrutinee ^ " with " ^
        String.concat " " (List.map (fun (pattern, arm) ->
          let scoped = without_names (identifiers pattern) environment in
          "| " ^ pattern ^ " => " ^ render_expression scoped arm) arms) ^ " end")
  | Function name -> Render.reference_constructor name

let expression path value = render_expression path.environment value
let error path err = emit path ("Error " ^ parenthesize err) path.state

let source_identifier token =
  match Render.source_identifier token with Some source -> source
  | None -> raise (Unsupported ("unknown internal pattern reference " ^ token))

let rec pattern_literal_types action =
  let rec from_expression value =
    let direct = match value.term with
      | Literal code when Render.is_local code &&
          identifiers code = [code] -> [code, value.typ]
      | _ -> [] in
    direct @ (match value.term with
      | Constructor (_, xs) | Primitive (_, xs) | Tuple xs ->
          List.concat_map from_expression xs
      | Projection (x, _) -> from_expression x
      | Lambda (_, x) -> from_expression x
      | Apply (f, xs) -> from_expression f @ List.concat_map from_expression xs
      | Match_term (x, arms) -> from_expression x @
          List.concat_map (fun (_, arm) -> from_expression arm) arms
      | Variable _ | Literal _ | Function _ -> []) in
  let children = match action.node with
    | Return value | Guard value -> from_expression value
    | Invoke call -> List.concat_map from_expression call.arguments
    | Bind (_, left, right) -> pattern_literal_types left @ pattern_literal_types right
    | Alternatives actions -> List.concat_map pattern_literal_types actions
    | Negate inner -> pattern_literal_types inner
    | Match (value, arms) -> from_expression value @
        List.concat_map (fun (_, arm) -> pattern_literal_types arm) arms
    | Local (_, value, right) -> from_expression value @ pattern_literal_types right
    | Iteration (_, values, right) -> from_expression values @ pattern_literal_types right
    | Primitive_action (_, args) -> List.concat_map from_expression args
    | Unmatch | Error _ | Fresh | Choose _ -> [] in
  children

let pattern_binders scrutinee pattern arm =
  let names = List.sort_uniq String.compare (identifiers pattern) in
  let inferred = pattern_literal_types arm in
  List.map (fun raw ->
    let typ = match List.assoc_opt raw inferred with
      | Some typ -> typ
      | None when names = [raw] ->
          (match scrutinee.typ with Option typ when String.starts_with ~prefix:"Some " pattern -> typ
           | typ -> typ)
      | None -> raise (Unsupported ("cannot infer pattern binder type: " ^ raw ^ " in " ^ pattern)) in
    {name = source_identifier raw; typ}, raw) names

let rec expression_identifiers value =
  match value.term with
  | Variable name -> [Render.identifier name]
  | Literal code -> identifiers code
  | Constructor (_, arguments) | Tuple arguments ->
      List.concat_map expression_identifiers arguments
  | Primitive (name, arguments) ->
      identifiers name @ List.concat_map expression_identifiers arguments
  | Projection (record, _) -> expression_identifiers record
  | Lambda (bindings, body) ->
      let bound = List.map variable bindings in
      List.filter (fun name -> not (List.mem name bound)) (expression_identifiers body)
  | Apply (fn, arguments) ->
      expression_identifiers fn @ List.concat_map expression_identifiers arguments
  | Match_term (scrutinee, arms) ->
      expression_identifiers scrutinee @
      List.concat_map (fun (pattern, arm) ->
        let bound = identifiers pattern in
        List.filter (fun name -> not (List.mem name bound))
          (expression_identifiers arm)) arms
  | Function _ -> []
let without_binding binding names =
  List.filter ((<>) (variable binding)) names

let rec free_action action =
  match action.node with
  | Return value | Guard value -> expression_identifiers value
  | Invoke call -> List.concat_map expression_identifiers call.arguments
  | Bind (binding, left, right) ->
      free_action left @ without_binding binding (free_action right)
  | Alternatives actions -> List.concat_map free_action actions
  | Unmatch | Error _ | Fresh | Choose _ -> []
  | Negate inner -> free_action inner
  | Match (value, arms) ->
      expression_identifiers value @
      List.concat_map (fun (pattern, arm) ->
        let bound = List.map (fun (binding, _) -> variable binding)
            (pattern_binders value pattern arm) in
        List.filter (fun name -> not (List.mem name bound)) (free_action arm)) arms
  | Local (binding, value, right) ->
      expression_identifiers value @ without_binding binding (free_action right)
  | Iteration (binding, values, right) ->
      expression_identifiers values @ without_binding binding (free_action right)
  | Primitive_action (helper, arguments) ->
      identifiers helper @ List.concat_map expression_identifiers arguments

let relation name parameters arguments output =
  {name; parameters; extra_quantifiers = []; arguments; output; constructors = []}

let parameter_binders parameters =
  List.map (fun name -> name, "Type") parameters @
  List.map (fun name -> name ^ "_ops", "ValueOps " ^ name) parameters

let parameter_values parameters = parameters @ List.map (fun name -> name ^ "_ops") parameters

let render ?(normalize_computations = false) ctx bodies =
  (* Transparent source aliases are definitionally equal to their expansion.
     The tactic reads binder types syntactically, so keep the declarations but
     render relation indices and witnesses with their concrete type heads. *)
  let rec concrete_type typ =
    match Lower_expr.unfold_type ctx typ with
    | Named (name, arguments) -> Named (name, List.map concrete_type arguments)
    | Product fields -> Product (List.map concrete_type fields)
    | List item -> List (concrete_type item)
    | Option item -> Option (concrete_type item)
    | Function_ref {parameters; inputs; output} ->
        Function_ref {parameters; inputs = List.map concrete_type inputs;
                      output = concrete_type output}
    | typ -> typ in
  let type_string typ = Emit_data.render_type (concrete_type typ) in
  let current_location = ref Util.Source.no_region in
  try
    counter := 0;
    let known = List.map (fun (body : body) -> body.call_name) bodies in
    let all = ref [] in
    let computations = ref [] in
    let path_keys = ref [] in
    (* Keep metadata out of constructor patterns: the pinned generator tactic
       expands string literals during coverage analysis. Bind exact transparent
       computations only at emission, so clause lowering and fresh-state
       normalization retain their original premises and constructor numbering. *)
    let emit path outcome final =
      let used = identifiers ~generated_only:false
        (String.concat " " (path.indices @ path.premises @ [outcome; final])) in
      let keys = List.filter (fun (name, _) -> List.mem name used) !path_keys in
      let path = {path with
        variables = path.variables @ List.map (fun (name, _) -> name, "PathId") keys;
        premises = List.map (fun (name, helper) -> helper ^ " tt = " ^ name) keys @ path.premises} in
      emit path outcome final in
    let error path err = emit path ("Error " ^ parenthesize err) path.state in
    let normalization_counter = ref 0 in
    let normalized_name prefix =
      incr normalization_counter; prefix ^ string_of_int !normalization_counter in
    let fresh_counter path =
      let count = normalized_name "fresh_count_" in
      let state = "{| next_fresh := " ^ count ^ " |}" in
      let path = if path.premises = [] &&
          List.assoc_opt path.state path.variables = Some "FreshState" &&
          List.mem path.state path.indices then
        {path with state;
          indices = List.map (fun value -> if value = path.state then state else value) path.indices;
          variables = List.filter (fun (name, _) -> name <> path.state) path.variables @
                      [count, "nat"]}
      else add_premise (add_variable path count "nat")
          (path.state ^ " = " ^ state) in
      path, count in
    let register value = all := !all @ [value]; value in
    (* Register every callable and path helper before constructing any call.
       This also covers forward references and mutually recursive groups. *)
    let registered = List.map (fun (body : body) ->
      let declaration = Context.String_map.find body.call_name ctx.Context.by_generated_name in
      let signature = Option.get declaration.signature in
      let parameters = List.map (fun p -> Data.parameter_name ctx p.Util.Source.it)
        signature.type_parameters in
      let inputs = List.map (fun (b : binding) -> type_string b.typ) body.parameters in
      let source_paths = match body.selection with
        | Some selection -> selection.paths @ Option.to_list selection.otherwise
        | None -> [] in
      let keys = List.mapi (fun index path ->
        let name = "path_id_" ^ string_of_int index in
        let helper = Execution_api.path_id_name body.call_name (index + 1) in
        let value = "{| path_name := " ^ Emit_data.quote path.path_id ^
          "; path_location := " ^ Emit_data.quote(Util.Source.string_of_region path.path_location) ^ " |}" in
        computations := !computations @ [helper,
          "Definition " ^ helper ^ " (_ : unit) : PathId := " ^ value ^ "."];
        (path.path_id, path.path_location), (name, helper)) source_paths in
      let initial_paths = match body.selection with
        | None -> []
        | Some selection -> List.map (fun path ->
            let _, helper = List.assoc (path.path_id, path.path_location) keys in
            "(" ^ helper ^ " tt)") selection.paths in
      let helper = Execution_api.paths_name body.call_name in
      computations := !computations @ [helper,
        "Definition " ^ helper ^ " (_ : unit) : list PathId := [" ^
          String.concat "; " initial_paths ^ "]."];
      let saved_type = "option (PathId * " ^ parenthesize(type_string body.result) ^ ")" in
      let entry = register (relation (Execution_api.eval_name body.call_name) parameters
        (inputs @ ["list PathId"; saved_type; "FreshState"]) body.result) in
      let path_relation = match body.selection with
        | None -> entry
        | Some _ -> register (relation (Execution_api.path_name body.call_name) parameters
            (inputs @ ["PathId"; "FreshState"]) body.result) in
      body.call_name, (keys, entry, path_relation)) bodies in
    let apply_relation = register
      { (relation "Apply" []
           ["FunctionRef apply_input apply_output"; "apply_input"; "FreshState"]
           (Type_parameter "apply_output")) with
        extra_quantifiers = ["apply_input", "Type"; "apply_output", "Type"] } in
    let reference_names = List.filter_map (function
      | `Assoc fields -> (match List.assoc_opt "global_declaration" fields with
          | Some (`String name) -> Some name | _ -> None)
      | _ -> None) (Context.function_reference_inventory ctx) |> List.sort_uniq String.compare in
    List.iter (fun target_name ->
      match List.find_opt (fun (body : body) -> body.call_name = target_name) bodies with
      | None -> ()
      | Some target ->
          let declaration = Context.String_map.find target_name ctx.Context.by_generated_name in
          let signature = Option.get declaration.signature in
          let parameters = List.map (fun p ->
            Data.parameter_name ctx p.Util.Source.it) signature.type_parameters in
          let parameter_values = parameter_values parameters in
          let inputs = List.map (fun (b : binding) -> type_string b.typ) target.parameters in
          let input_type = type_string (Product (List.map (fun (b : binding) -> b.typ) target.parameters)) in
          let result_type = type_string target.result in
          let args = List.map variable target.parameters in
          let start = fresh "apply_start_" in
          let outcome = fresh "apply_outcome_" in
          let final = fresh "apply_final_" in
          let reference = applied (Render.reference_constructor target_name) parameter_values in
          let path = {relation = apply_relation;
            indices = [input_type; result_type; reference; Render.tuple args; start];
            state = start;
            variables = parameter_binders parameters @
              List.map2 (fun name typ -> name, typ) args inputs @
              [start, "FreshState"; outcome, "EvalResult " ^ parenthesize result_type; final, "FreshState"];
            premises = [Execution_api.start_call target_name parameter_values args start outcome final];
            environment = []} in
          emit path outcome final) reference_names;
    let compiler_body (body : body) =
      let declaration = Context.String_map.find body.call_name ctx.Context.by_generated_name in
      current_location := declaration.location;
      let signature = Option.get declaration.signature in
      let parameters = List.map (fun p ->
        Data.parameter_name ctx p.Util.Source.it) signature.type_parameters in
      let parameter_values = parameter_values parameters in
      let parameter_binders = parameter_binders parameters in
      let source_paths = match body.selection with
        | Some selection -> selection.paths @ Option.to_list selection.otherwise
        | None -> [] in
      let clauses = match body.selection with
        | Some _ -> List.map(fun b->b.path_action)source_paths
        | None -> [body.action] in
      let count = List.length clauses in
      let inputs = body.parameters in
      let keys, entry, path_relation = List.assoc body.call_name registered in
      path_keys := List.map snd keys;
      let path_key path = fst (List.assoc (path.path_id, path.path_location) keys) in
      let clause_relations = Array.make count path_relation in
      (match body.selection with None -> () | Some selection ->
        let result_type=type_string body.result in
        let saved_type="option (PathId * " ^ parenthesize result_type ^ ")" in
        let args=parameter_values @ List.map variable inputs in
        let base_variables=parameter_binders @ List.map(fun(b:binding)->variable b,type_string b.typ)inputs in
        let env=List.map(fun b->b,variable b)inputs in
        let start="eval_start" and middle="eval_middle" and final="eval_final" in
        let value="eval_value" and outcome="eval_outcome" and saved="saved_success" in
        let current_path="current_path" and rest="remaining_paths" and first="first_path" and previous="previous_value" in
        let path_call b state out last=applied path_relation.name(args @ [b;state;out;last]) in
        let continue_call xs saved state out last=applied entry.name(args @ [xs;saved;state;out;last]) in
        let path rel extra indices premises={relation=rel;indices=args @ indices;state=start;
          variables=base_variables @ extra;premises;environment=env} in
        let out_vars=[outcome,"EvalResult " ^ parenthesize result_type;final,"FreshState"] in
        emit (path entry [start,"FreshState";first,"PathId";value,result_type]
          ["[]";"Some (" ^ first ^ ", " ^ value ^ ")";start] []) ("Success " ^ value) start;
        (match selection.otherwise with
         | None -> emit(path entry [start,"FreshState"] ["[]";"None";start][])"Unmatch" start
         | Some fallback -> emit(path entry ([start,"FreshState"] @ out_vars) ["[]";"None";start]
             [path_call(path_key fallback)start outcome final])outcome final);
        let prefix=[start,"FreshState";current_path,"PathId";rest,"list PathId";middle,"FreshState"] in
        let cons=current_path ^ " :: " ^ rest in
        emit(path entry (prefix @ [saved,saved_type] @ out_vars) [cons;saved;start]
          [path_call current_path start "Unmatch" middle;continue_call rest saved middle outcome final])outcome final;
        let err="eval_error" in
        emit(path entry (prefix @ [saved,saved_type;err,"ExecutionError"]) [cons;saved;start]
          [path_call current_path start ("Error " ^ err)middle])("Error " ^ err)middle;
        (match selection.policy with
         | First_success ->
            emit(path entry(prefix @ [value,result_type]) [cons;"None";start]
              [path_call current_path start ("Success " ^ value) middle])("Success " ^ value)middle
         | Deterministic ->
            emit(path entry(prefix @ [value,result_type] @ out_vars) [cons;"None";start]
              [path_call current_path start ("Success " ^ value) middle;
               continue_call rest ("Some (" ^ current_path ^ ", " ^ value ^ ")")middle outcome final])outcome final;
            emit(path entry(prefix @ [first,"PathId";previous,result_type;value,result_type])
              [cons;"Some (" ^ first ^ ", " ^ previous ^ ")";start]
              [path_call current_path start ("Success " ^ value) middle])
              ("Error (InternalErr (Nondeterminism " ^ first ^ " " ^ current_path ^ "))")middle));
      let call_index = ref 0 in
      let iteration_index = ref 0 in
      (* Lambda-close each computation over exactly the typed binders that it
         uses. The transparent definition hides polymorphic implementation
         constants from the tactic without changing its value. *)
      let computation path value =
        let code = expression path value in
        let result_type = type_string value.typ in
        let rec dependencies names =
          let expanded = List.sort_uniq String.compare (names @
            List.concat_map (fun (name, typ) ->
              if List.mem name names then identifiers ~generated_only:false typ else [])
              path.variables) in
          if expanded = List.sort_uniq String.compare names then expanded
          else dependencies expanded in
        let needed = dependencies (identifiers ~generated_only:false code @
                                   identifiers ~generated_only:false result_type) in
        let captured = List.filter (fun (name, _) -> List.mem name needed) path.variables in
        let helper = normalized_name (body.call_name ^ "_expression_") in
        (* A closed term still needs a function application: the pinned tactic
           otherwise mistakes a nullary transparent constant for a variable. *)
        let binders = if captured = [] then "(computation_unit : unit)" else
          String.concat " " (List.map (fun (name, typ) ->
            "(" ^ name ^ " : " ^ typ ^ ")") captured) in
        computations := !computations @ [helper,
          "Definition " ^ helper ^ " " ^ binders ^ " : " ^ result_type ^
          " := " ^ code ^ "."];
        applied helper (if captured = [] then ["tt"] else List.map fst captured) in
      let rec computed value = match value.term with
        | Variable _ | Function _ -> false
        | Constructor (_, values) | Tuple values -> List.exists computed values
        | Literal code ->
            String.contains code '(' && not (String.starts_with ~prefix:"\"" code)
        | Primitive _ | Projection _ | Lambda _ | Apply _ | Match_term _ -> true in
      let normalize path value =
        if normalize_computations && computed value then
          let term = computation path value in
          let witness = normalized_name "computed_value_" in
          let path = add_premise (add_variable path witness (type_string value.typ))
            (term ^ " = " ^ witness) in
          path, witness
        else path, expression path value in
      let rec compile index live action path success miss fail =
        match action.node with
        | Return value ->
            let path, value = normalize path value in success path value
        | Unmatch -> miss path
        | Error err -> fail path err
        | Fresh ->
            let path, count = fresh_counter path in
            let next = "{| next_fresh := S " ^ count ^ " |}" in
            success {path with state = next} count
        | Guard condition ->
            let value = if normalize_computations then computation path condition
              else expression path condition in
            success (add_premise path (value ^ " = true")) "tt";
            miss (add_premise path (value ^ " = false"))
        | Local (binding, value, right) ->
            let path, value = normalize path value in
            compile index live right (add_environment path binding value) success miss fail
        | Bind (binding, left, right) ->
            let needed_after_left = without_binding binding (free_action right) @ live in
            compile index needed_after_left left path
              (fun path value -> compile index live right (add_environment path binding value) success miss fail)
              miss fail
        | Alternatives actions ->
            let alternatives = function
              | [] -> miss path
              | head :: tail ->
                  compile index (live @ List.concat_map free_action tail) head path success
                    (fun path -> if tail = [] then miss path else
                       let rec next path = function
                         | [] -> miss path
                         | x :: xs -> compile index
                             (live @ List.concat_map free_action xs)
                             x path success
                             (fun path -> next path xs) fail in
                       next path tail)
                    fail in
            alternatives actions
        | Choose chosen_type ->
            let event=fresh "external_event_" and final=fresh "external_state_" in
            let args=List.map(fun (b:binding)->expression path {typ=b.typ;term=Variable b.name})body.parameters in
            let evidence = match List.assoc_opt body.call_name !external_bindings with
              | Some model -> applied model (parameter_values @ args @ [path.state;event;final])
              | None -> applied "@UnboundExternal"
                  [type_string(Product(List.map(fun(b:binding)->b.typ)body.parameters));
                   type_string chosen_type;Emit_data.quote declaration.source_name;
                   Render.tuple args;path.state;event;final] in
            let base=add_premise (add_variable(add_variable path event
              ("ExternalEvent " ^ parenthesize(type_string chosen_type)))final "FreshState")evidence in
            let base={base with state=final} in
            let value=fresh "external_value_" in
            success (add_premise(add_variable base value(type_string chosen_type))
              ("import_external " ^ event ^ " = Success " ^ value))value;
            miss(add_premise base("import_external " ^ event ^ " = Unmatch"));
            let err=fresh "external_error_" in
            fail(add_premise(add_variable base err "ExecutionError")
              ("import_external " ^ event ^ " = Error " ^ err))err
        | Negate inner ->
            compile index live inner path
              (fun path _ -> miss path)
              (fun path -> success path "tt") fail
        | Invoke call ->
            if call.target <> "#apply" && not (List.mem call.target known) then
              raise (Unsupported (body.call_name ^ ": unknown call target " ^ call.target));
            incr call_index;
            let after_name = Execution_api.after_call_name body.call_name index !call_index in
            let captured = List.rev (List.filter (fun ((binding : binding), _) ->
              List.mem (variable binding) live ||
              (index < count && List.exists (fun (input : binding) -> input.name = binding.name) inputs))
                path.environment) in
            let after = register (relation after_name parameters
                (List.map (fun ((b : binding), _) -> type_string b.typ) captured @
                 ["EvalResult " ^ parenthesize (type_string call.result); "FreshState"])
                path.relation.output) in
            let captured_values = List.map snd captured in
            let formal = List.map (fun (b, _) -> (b, variable b)) captured in
            let formal_values = List.map snd formal in
            let call_result = fresh "call_outcome_" in
            let call_state = fresh "call_state_" in
            let outcome = fresh "outcome_" in
            let final = fresh "final_" in
            let args = List.map (expression path) call.arguments in
            let call_parameters = List.map type_string call.type_arguments @
              List.map Emit_data.ops_expr call.type_arguments in
            let target = if call.target = "#apply" then
              match call.arguments with
              | [_reference; input] -> applied apply_relation.name
                  ([type_string input.typ; type_string call.result] @ args @
                   [path.state; call_result; call_state])
              | _ -> raise (Unsupported (body.call_name ^ ": malformed higher-order call"))
              else Execution_api.start_call call.target call_parameters args
                path.state call_result call_state in
            let after_call = applied after.name
                (parameter_values @ captured_values @ [call_result; call_state; outcome; final]) in
            let parent = path |> fun p -> add_variable p call_result
                  ("EvalResult " ^ parenthesize (type_string call.result)) in
            let parent = add_variable parent call_state "FreshState" in
            let parent = add_variable parent outcome
                ("EvalResult " ^ parenthesize (type_string path.relation.output)) in
            let parent = add_variable parent final "FreshState" in
            emit (parent |> fun p -> add_premise (add_premise p target) after_call) outcome final;
            let make_after call_outcome state extra =
              {relation = after; indices = parameter_values @ formal_values @ [call_outcome; state];
               state; variables = parameter_binders @
                 List.map (fun ((b : binding), _) -> variable b, type_string b.typ) formal @ extra;
               premises = []; environment = formal} in
            let result_name = fresh "value_" in
            let success_path = make_after ("Success " ^ result_name) call_state
                [result_name, type_string call.result; call_state, "FreshState"] in
            success success_path result_name;
            let miss_path = make_after "Unmatch" call_state [call_state, "FreshState"] in
            miss miss_path;
            let err_name = fresh "error_" in
            let error_path = make_after ("Error " ^ err_name) call_state
                [err_name, "ExecutionError"; call_state, "FreshState"] in
            fail error_path err_name
        | Match (scrutinee, arms) ->
            let value = expression path scrutinee in
            let previous = ref [] in
            List.iter (fun (pattern, arm) ->
              let arm_path = List.fold_left (fun path prior ->
                add_premise path ("(match " ^ value ^ " with | " ^ prior ^
                  " => false | _ => true end) = true")) path !previous in
              let binders = pattern_binders scrutinee pattern arm in
              let arm_path = List.fold_left (fun path ((binding : binding), raw) ->
                add_environment (add_variable path raw (type_string binding.typ)) binding raw)
                  arm_path binders in
              let arm_path = if pattern = "_" then arm_path else
                add_premise arm_path (value ^ " = " ^ parenthesize pattern) in
              compile index live arm arm_path success miss fail;
              previous := !previous @ [pattern]) arms
        | Iteration (binding, values, inner) ->
            let element_type = match Lower_expr.unfold_type ctx values.typ with
              | List item -> item
              | _ -> raise (Unsupported (body.call_name ^ ": Iteration expects a list")) in
            incr iteration_index;
            let iteration_name = Execution_api.iteration_name body.call_name index !iteration_index in
            let captured = List.rev (List.filter (fun ((b : binding), _) ->
              List.mem (variable b) (free_action inner)) path.environment) in
            let captured_types = List.map (fun ((b : binding), _) -> type_string b.typ) captured in
            let captured_values = List.map snd captured in
            let aliases = List.mapi (fun ordinal ((b : binding), _) ->
              {name = Printf.sprintf "#iteration-capture-%d-%d-%d"
                  index !iteration_index ordinal; typ = b.typ}) captured in
            let formal = List.map (fun b -> b, variable b) aliases in
            let formal_values = List.map snd formal in
            let inherited = List.map2 (fun ((source : binding), _) alias ->
              source, variable alias) captured aliases in
            let iteration = register (relation iteration_name parameters
              (captured_types @ [type_string values.typ; "FreshState"]) (List inner.result)) in
            let start = fresh "iteration_start_" in
            let base_variables = parameter_binders @
              List.map (fun ((b : binding), _) -> variable b, type_string b.typ) formal @
              [start, "FreshState"] in
            let base_path = {relation = iteration;
              indices = parameter_values @ formal_values @ ["[]"; start];
              state = start; variables = base_variables; premises = [];
              environment = inherited @ formal} in
            emit base_path "Success []" start;
            let head = fresh "iteration_head_" in
            let tail_binding = {name = Printf.sprintf "#iteration-tail-%d_%d" index !iteration_index;
              typ = values.typ} in
            let tail = variable tail_binding in
            let cons_path = {base_path with
              indices = parameter_values @ formal_values @
                [head ^ " :: " ^ tail; start];
              variables = base_variables @ [head, type_string element_type;
                tail, type_string values.typ]} in
            let cons_path = add_environment
              (add_environment cons_path tail_binding tail) binding head in
            let inner_success path value =
              let rest = fresh "iteration_rest_" in
              let final = fresh "iteration_final_" in
              let rec_call outcome = applied iteration.name
                (parameter_values @ formal_values @ [tail; path.state; outcome; final]) in
              let success_path = path |> fun p ->
                add_variable (add_variable p rest (type_string (List inner.result))) final "FreshState" in
              emit (add_premise success_path (rec_call ("Success " ^ rest)))
                ("Success (" ^ value ^ " :: " ^ rest ^ ")") final;
              let miss_path = add_variable path final "FreshState" in
              emit (add_premise miss_path (rec_call "Unmatch")) "Unmatch" final;
              let err = fresh "iteration_error_" in
              let error_path = add_variable (add_variable path err "ExecutionError") final "FreshState" in
              emit (add_premise error_path (rec_call ("Error " ^ err)))
                ("Error " ^ err) final in
            compile index (tail :: formal_values) inner cons_path inner_success
              (fun path -> emit path "Unmatch" path.state)
              (fun path err -> emit path ("Error " ^ parenthesize err) path.state);
            let result = fresh "iteration_result_" in
            let final = fresh "iteration_state_" in
            let call outcome = applied iteration.name
              (parameter_values @ captured_values @
                [expression path values; path.state; outcome; final]) in
            let success_path = add_variable (add_variable path result
              (type_string (List inner.result))) final "FreshState" in
            success (add_premise {success_path with state = final}
              (call ("Success " ^ result))) result;
            let miss_path = add_variable path final "FreshState" in
            miss (add_premise {miss_path with state = final} (call "Unmatch"));
            let err = fresh "iteration_error_" in
            let error_path = add_variable (add_variable path err "ExecutionError") final "FreshState" in
            fail (add_premise {error_path with state = final}
              (call ("Error " ^ err))) err
        | Primitive_action ("(@P4.fresh_typeId Call)", []) when ctx.Context.profile.name = "p4" ->
            let helper = body.call_name ^ "_fresh_text" in
            if not (List.mem_assoc helper !computations) then
              computations := !computations @ [helper,
                "Definition " ^ helper ^ " (n : nat) : string := " ^
                "String.append \"FRESH__\" (print_nat n)."];
            let path, count = fresh_counter path in
            let value = normalized_name "fresh_text_" in
            let path = add_premise (add_variable path value "string")
                (helper ^ " " ^ count ^ " = " ^ value) in
            let next = "{| next_fresh := S " ^ count ^ " |}" in
            success {path with state = next} value
        | Primitive_action (helper, arguments) ->
            if not (terminal_primitive ctx.Context.profile.name helper) then
              raise (Unsupported (body.call_name ^
                ": primitive helper has no terminal Action contract: " ^ helper));
            let primitive = Render.apply (substitute path.environment helper)
              (List.map (expression path) arguments) in
            let result_type = type_string action.result in
            let value = fresh "primitive_value_" in
            let success_path = add_variable path value result_type in
            success (add_premise success_path
              (primitive ^ " = (@Return Call " ^ result_type ^ " " ^ value ^ ")")) value;
            miss (add_premise path
              (primitive ^ " = (@Unmatched Call " ^ result_type ^ ")"));
            let err = fresh "primitive_error_" in
            let fail_path = add_variable path err "ExecutionError" in
            fail (add_premise fail_path
              (primitive ^ " = (@Raise Call " ^ result_type ^ " " ^ err ^ ")"))
              ("error_at " ^ Emit_data.quote(Util.Source.string_of_region declaration.location) ^ " " ^ err) in
      Array.iteri (fun i clause ->
        let index = i + 1 in
        call_index := 0;
        iteration_index := 0;
        let relation = clause_relations.(i) in
        let initial_state = fresh "start_" in
        let indices = parameter_values @ List.map variable inputs @
          (match body.selection with None -> ["[]"; "None"] | Some _ -> [path_key(List.nth source_paths i)]) @ [initial_state] in
        let variables = parameter_binders @
            List.map (fun (b : binding) -> variable b, type_string b.typ) inputs @
            [initial_state, "FreshState"] in
        let environment = List.map (fun b -> b, variable b) inputs in
        let path = {relation; indices; state = initial_state; variables;
                    premises = []; environment} in
        let success path value = emit path ("Success " ^ parenthesize value) path.state in
        let miss path = emit path "Unmatch" path.state in
        compile index [] clause path success miss error)
        (Array.of_list clauses);
      () in
    List.iter compiler_body bodies;
    replay_metadata := `Assoc [
      "relations", `List(List.map(fun rel->`Assoc[
        "name",`String rel.name; "parameters",`List(List.map(fun s->`String(Naming.parameter_spelling s))rel.parameters);
        "constructors",`List(List.map(fun s->`String(Naming.finish_parameters s))rel.constructors)]) !all);
      "branches", `List(List.concat_map(fun(body:body)->match body.selection with None->[]|Some selection->
        List.mapi(fun index b->`Assoc["call",`String body.call_name;"id",`String b.path_id;
          "helper",`String(Execution_api.path_id_name body.call_name (index + 1));
          "location",`String(Util.Source.string_of_region b.path_location);
          "otherwise",`Bool((match selection.otherwise with Some f->f.path_id=b.path_id|None->false))])
          (selection.paths @ Option.to_list selection.otherwise))bodies)];
    let render_relation first item =
      (* EvalResult, FunctionRef and Call have fixed universe contexts. Keep their
         execution predicates monomorphic too: hidden Action universe instances
         otherwise multiply at every dependent predicate, despite unchanged
         Type-valued inputs. Type parameters themselves remain quantified. *)
      (if first then "Monomorphic Inductive " else "with ") ^ item.name ^ " : " ^
      (if item.parameters = [] && item.extra_quantifiers = [] then "" else
         "forall " ^ String.concat " " (List.map (fun (name, typ) ->
           "(" ^ name ^ " : " ^ typ ^ ")")
             (item.extra_quantifiers @ parameter_binders item.parameters)) ^ ", ") ^
      String.concat " -> " (item.arguments @
        ["EvalResult " ^ parenthesize (type_string item.output); "FreshState"; "Prop"]) ^
      " :=\n" ^ String.concat "\n" item.constructors in
    let relations = Array.of_list !all in
    let count = Array.length relations in
    let by_name = Hashtbl.create count in
    Array.iteri (fun index item -> Hashtbl.add by_name item.name index) relations;
    let dependencies = Array.init count (fun index ->
      let found = Hashtbl.create 8 in
      let scan source =
        let length = String.length source in
        let rec loop start =
          if start < length then
            if is_word source.[start] then (
              let stop = ref (start + 1) in
              while !stop < length && is_word source.[!stop] do incr stop done;
              let token = String.sub source start (!stop - start) in
              (match Hashtbl.find_opt by_name token with
               | Some dependency when dependency <> index ->
                   Hashtbl.replace found dependency ()
               | _ -> ());
              loop !stop)
            else loop (start + 1) in
        loop 0 in
      List.iter scan relations.(index).constructors;
      Hashtbl.fold (fun dependency () result -> dependency :: result) found []
      |> List.sort compare) in
    let visit_number = ref 0 in
    let visit = Array.make count (-1) in
    let lowlink = Array.make count (-1) in
    let in_stack = Array.make count false in
    let stack = ref [] in
    let components = ref [] in
    let rec strong index =
      visit.(index) <- !visit_number;
      lowlink.(index) <- !visit_number;
      incr visit_number;
      stack := index :: !stack;
      in_stack.(index) <- true;
      List.iter (fun dependency ->
        if visit.(dependency) = -1 then (
          strong dependency;
          lowlink.(index) <- min lowlink.(index) lowlink.(dependency))
        else if in_stack.(dependency) then
          lowlink.(index) <- min lowlink.(index) visit.(dependency))
        dependencies.(index);
      if lowlink.(index) = visit.(index) then (
        let rec pop members =
          match !stack with
          | [] -> assert false
          | head :: rest ->
              stack := rest;
              in_stack.(head) <- false;
              let members = head :: members in
              if head = index then members else pop members in
        components := pop [] :: !components) in
    for index = 0 to count - 1 do
      if visit.(index) = -1 then strong index
    done;
    let blocks = List.rev !components |> List.map (fun members ->
      let members = List.sort compare members in
      String.concat "\n" (List.mapi (fun ordinal index ->
        render_relation (ordinal = 0) relations.(index)) members) ^ ".") in
    let rec chunk current size result = function
      | [] -> List.rev (if current = [] then result else
          (String.concat "\n\n" (List.rev current) ^ "\n") :: result)
      | block :: rest when size + String.length block > 750_000 && current <> [] ->
          chunk [block] (String.length block) ((String.concat "\n\n" (List.rev current) ^ "\n") :: result) rest
      | block :: rest -> chunk (block :: current) (size + String.length block) result rest in
    let blocks = List.map (fun (_, code) -> Render.finish code) !computations @ blocks in
    Ok (chunk [] 0 [] blocks)
  with Unsupported reason ->
    Error [{stage = "inductive"; location = !current_location;
            construct = "Action"; reason}]
