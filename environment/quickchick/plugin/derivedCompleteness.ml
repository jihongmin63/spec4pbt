(* SCC-local Level 2 certificates. Executable dictionaries are read only from
   elaborated terms; no proof data is added to scheduling or generation. *)
open Names
open EConstr
module S = DerivedSoundness
open S
type entry = Id.t * Id.t * GenericLib.derive_sort * bool * string option list * string option list
let completeness_component : (entry list -> unit) ref = ref (fun _ -> ())
let eventual_prover = ref (fun _env _sigma _goal -> None)
let provider_eventual_hook = ref (fun _env _sigma _goal _a _family _x -> None)
type proof_reference = LocalProof of EConstr.t * int | GlobalProof of GlobRef.t
let completion_certificates : (Constant.t * proof_reference) list ref = ref []
let branch_scope : int option ref = ref None
let branch_calls : EConstr.t list ref = ref []
let recursive_evidence : (EConstr.t * int) list ref = ref []
let branch_path : bool list option ref = ref None
let data_branch_index : int option ref = ref None
let spine_lemmas : (Constant.t * bool list,GlobRef.t) Hashtbl.t = Hashtbl.create 97
let checker_certificates : (Constant.t * string * string) list ref = ref []
let check_prover = ref (fun _env _sigma _goal -> None)
let completions_index = S.constant_index fst
let completions_of constant = completions_index !completion_certificates constant
let missing_contracts : string list ref = ref []
let plain_families : Constant.t list ref = ref []
let active = ref false
let profiling_only () = !active && Sys.getenv_opt "QC_CORRECTNESS_PROFILE_ONLY" = Some "1"
let induction_certificates : (Constant.t * EConstr.t * EConstr.t * int) list ref = ref []
let certificates : (Names.Constant.t * string) list ref = ref []
let certificates_index = S.constant_index fst
let certificates_of constant = certificates_index !certificates constant
let zero_certificates : (Names.Constant.t * string) list ref = ref []
let zero_hits = ref 0
let zero_positive_skips = ref 0
let zero_base_hits = ref 0
let induction_fuel_skips = ref 0
let base_injections = ref 0
let monotonicity_depth = ref 0
let zero_root : (Constant.t * EConstr.t * EConstr.t list * EConstr.t * EConstr.t list * int) option ref = ref None
let fail message =
  let message = match !missing_contracts with contract::_ -> "missing exact dictionary contract: " ^ contract | [] -> message in
  CErrors.user_err (Pp.str ("QuickChick Correctness: " ^ message))
let recursive_provider_boundary () = if !active then
  CErrors.user_err (Pp.str
    "QuickChick Correctness: recursive-provider family boundary: a recursive dictionary indexed by fuel needs an explicit family support contract; global GenSizedSupport at fixed fuel cannot establish arbitrary-depth completeness.")
(* Acceptance here is computational only. Support is discharged by the
   ordinary family proof pipeline before any public certificate is published. *)
let recursive_provider_family () = if !active then
  Feedback.msg_notice (Pp.str "[qc-recursive-family] synthesize nested family support")
let refresh_environment env =
  let current = Global.env () in
  let global_names = List.fold_left (fun names declaration ->
    Id.Set.add (Context.Named.Declaration.get_id declaration) names) Id.Set.empty (EConstr.named_context current) in
  let local = List.filter (fun declaration -> not (Id.Set.mem (Context.Named.Declaration.get_id declaration) global_names))
    (EConstr.named_context env) in
  EConstr.push_rel_context (EConstr.rel_context env) (EConstr.push_named_context local current)
let includes env sigma some a g g' n n' =
  app (dp env sigma (if some then "IncludesSome" else "Includes")) [a;g;g';n;n']
let apply_proof env sigma proof goal =
  let value,arguments = instantiate env sigma proof [] in
  unify env sigma (S.known_type env sigma value) goal;
  List.iter (fun argument -> if Evarutil.has_undefined_evars !sigma argument then
    S.assign env sigma argument (S.prove env sigma (S.known_type env sigma argument)))
    (premise_order env sigma arguments);
  closed env sigma value
let apply_lemma env sigma name goal = apply_proof env sigma (dp env sigma name) goal
let try_proofs env sigma proofs goal =
  let rec select = function [] -> None | proof::rest ->
    match attempt sigma (fun () -> apply_proof env sigma proof goal) with
    | Some p -> Some p | None -> select rest in
  select proofs
let exact_contract ?target env sigma name args =
  let target = match target with Some target -> target | None -> app (global env sigma name) args in
  let reindex = if name = "QuickChick.DerivedProofs.GenSizedSupport" then Some "genSized_support_reindex"
    else if name = "QuickChick.DerivedProofs.GenSupport" then Some "gen_support_reindex"
    else None in
  let accept value =
      let value = match reindex with None -> value | Some lemma ->
        proof_app env sigma (dp env sigma lemma) (args @ [value]) in
      unify env sigma (typ env sigma value) target;
      closed env sigma value in
  let local = List.find_map (fun evidence -> attempt sigma (fun () ->
    accept evidence)) (local_terms env) in
  match local with Some value -> value | None ->
  let derived = List.filter_map (fun (_,class_name,theorem) ->
    if name = "QuickChick.CheckerProofs." ^ class_name then Some (global env sigma theorem) else None) !checker_certificates in
  match try_proofs env sigma derived target with Some proof -> proof | None ->
  match attempt sigma (fun () ->
    let lookup = match reindex with None -> target | Some _ -> app (global env sigma name) args in
    let state,value = Typeclasses.resolve_one_typeclass env !sigma lookup in
    sigma := state; accept (closed env sigma value)) with
  | Some value -> value
  | None ->
    let description = name ^ " (" ^ String.concat "; " (List.map (show env sigma) args) ^ ")" in
    missing_contracts := description :: !missing_contracts;
    fail ("missing contract about the exact elaborated dictionary: " ^ description)
let local_contract env sigma goal =
  List.find_map (fun evidence -> attempt sigma (fun () ->
    unify env sigma (typ env sigma evidence) goal; evidence)) (local_terms env)
let support_requirement sigma domain = List.exists (fun name -> is_global sigma
  ("QuickChick.DerivedProofs." ^ name) domain)
  ["GenSizedSupport";"GenSupport";"GenSizedRelation";"GenRelation"]
(* Eta wrappers may bridge G's invariant universes. Rebuild only polymorphic
   combinators at the wrapper's type, and accept the result by kernel conversion. *)
let rec rehome_generator env sigma expected generator =
  match attempt sigma (fun () -> unify env sigma (typ env sigma generator) expected;generator) with
  | Some value -> value
  | None ->
    let h,args = head sigma (bz sigma generator) in
    let build name arguments =
      let value = proof_app env sigma (global env sigma name) arguments in
      unify env sigma (typ env sigma value) expected;value in
    if is_global sigma "QuickChick.Generators.returnGen" h then
      build "QuickChick.Generators.returnGen" args
    else if is_global sigma "QuickChick.Generators.MkGen" h then
      build "QuickChick.Generators.MkGen" args
    else if is_global sigma "QuickChick.Generators.bindGen" h || is_global sigma "QuickChick.Generators.bindGenOpt" h then
      (match args with [a;b;source;k] ->
        let next = lambda env sigma anonymous a (fun inner ->
          rehome_generator inner sigma (lift 1 expected) (bz sigma (app (lift 1 k) [mkRel 1]))) in
        build (if is_global sigma "QuickChick.Generators.bindGen" h then "QuickChick.Generators.bindGen" else "QuickChick.Generators.bindGenOpt")
          [a;b;source;next]
      | _ -> raise Not_found)
    else if is_global sigma "QuickChick.DerivedProofs.backtrack_pair" h then
      (match args with [a;wl;wr;left;right] ->
        let branch k = lambda env sigma anonymous (global env sigma "Coq.Init.Datatypes.unit") (fun inner ->
          rehome_generator inner sigma (lift 1 expected)
            (bz sigma (app (lift 1 k) [global inner sigma "Coq.Init.Datatypes.tt"]))) in
        build "QuickChick.DerivedProofs.backtrack_pair" [a;wl;wr;branch left;branch right]
      | _ -> raise Not_found)
    else if is_global sigma "QuickChick.Generators.thunkGen" h then
      (match args with [a;k] ->
        let next = lambda env sigma anonymous (global env sigma "Coq.Init.Datatypes.unit") (fun inner ->
          rehome_generator inner sigma (lift 1 expected)
            (bz sigma (app (lift 1 k) [global inner sigma "Coq.Init.Datatypes.tt"]))) in
        build "QuickChick.Generators.thunkGen" [a;next]
      | _ -> raise Not_found)
    else raise Not_found

let rec normalize_sampler sigma term =
  match EConstr.kind !sigma term with Constr.Fix _ | Constr.CoFix _ -> term | _ ->
  let term = EConstr.map !sigma (normalize_sampler sigma) term in
  let h,args = head sigma term in
  if is_global sigma "QuickChick.Generators.run" h then match args with [_;g;n;r] ->
    let gh,gs = head sigma g in
    if is_global sigma "QuickChick.Generators.returnGen" gh then (match gs with [_;v] -> v | _ -> term)
    else if is_global sigma "QuickChick.Generators.MkGen" gh then
      (match gs with [_;sample] -> normalize_sampler sigma (bz sigma (app sample [n;r])) | _ -> term)
    else term
  | _ -> term else term
let rec canonical_generator env sigma generator = measure "canonical_generator" (fun () ->
  let generator = bz sigma (trace_normalize sigma generator) in
  let h,args = head sigma generator in
  let sized = match EConstr.kind !sigma h with
    | Constr.Const (c,_) -> S.find_sized c
    | _ -> None in
  match sized,args with
  | Some (_,raw),size::inputs ->
    let state,value = Evd.fresh_global env !sigma (GlobRef.ConstRef raw) in sigma := state;
    app value (app (global env sigma "Coq.Init.Datatypes.S") [size] :: size :: size :: inputs)
  | _ ->
  if not (is_global sigma "QuickChick.Generators.MkGen" h) then generator else
  match args with [domain;sampler] ->
    (match EConstr.kind !sigma sampler with
    | Constr.Lambda (na,ty,body) ->
      let inner = push env na ty in
      (match EConstr.kind !sigma body with
      | Constr.Lambda (nb,seed,body) ->
        let inner = push inner nb seed in
        let body = normalize_sampler sigma body in
        (* Preserve run/source identity before any evaluator can expand a
           shared executable DAG. Only normalize a small nat weight scrutinee. *)
        let body = match EConstr.kind !sigma (bz sigma body) with
          | Constr.Case (ci,u,parameters,predicate,iv,scrutinee,branches) ->
            if is_global sigma "Coq.Init.Datatypes.nat" (typ inner sigma scrutinee) then
              bz sigma (mkCase (ci,u,parameters,predicate,iv,whd inner sigma scrutinee,branches))
            else body
          | _ -> bz sigma body in
        let rh,rs = head sigma body in
        if is_global sigma "QuickChick.Generators.run" rh then
          (match rs with [_;source;n;r] when EConstr.eq_constr !sigma n (mkRel 2) && EConstr.eq_constr !sigma r (mkRel 1) &&
            Vars.noccurn !sigma 1 source && Vars.noccurn !sigma 2 source ->
              let source = canonical_generator env sigma (Vars.substl [mkProp;mkProp] source) in
              (match attempt sigma (fun () ->
                let value = rehome_generator env sigma (typ env sigma generator) source in
                unify env sigma value generator;value) with
              | Some value when not (EConstr.eq_constr !sigma value generator) -> value
              | _ -> generator)
          | _ -> generator)
        else if Vars.noccurn !sigma 1 body && Vars.noccurn !sigma 2 body then
          (match attempt sigma (fun () ->
            let value = proof_app env sigma (global env sigma "QuickChick.Generators.returnGen") [domain;Vars.substl [mkProp;mkProp] body] in
            unify env sigma (typ env sigma value) (typ env sigma generator);
            unify env sigma value generator;value) with Some value -> value | None -> generator)
        else generator
      | _ -> generator)
    | _ -> generator)
  | _ -> generator)
let apply_mono_certificate env sigma check local proof left right ambient ambient' goal =
  match left,right with f::i::s::inputs,f'::i'::s'::inputs' ->
    if List.length inputs <> List.length inputs' then raise Not_found;
    let proof = app proof (if local then [f'] else [f;f']) in
    let rec arguments proof left right = match left,right with
      | [],[] -> proof
      | actual::rest,actual'::rest' ->
        (match EConstr.kind !sigma (bz sigma (typ env sigma proof)) with
        | Constr.Prod (_,domain,_) when support_requirement sigma domain ->
          arguments (app proof [S.prove env sigma domain]) left right
        | Constr.Prod _ ->
          let proof = app proof [actual] in
          let h,_ = head sigma (typ env sigma actual) in
          let producer = is_global sigma "QuickChick.Classes.GenSized" h || is_global sigma "QuickChick.Classes.Gen" h in
          let paired = producer && (match EConstr.kind !sigma (bz sigma (typ env sigma proof)) with
            | Constr.Prod (_,domain,_) -> let h',_ = head sigma domain in
              is_global sigma (if is_global sigma "QuickChick.Classes.GenSized" h then
                "QuickChick.Classes.GenSized" else "QuickChick.Classes.Gen") h'
            | _ -> false) in
          let proof = if paired then app proof [actual'] else
            (unify env sigma actual actual'; proof) in
          arguments proof rest rest'
        | _ -> raise Not_found)
      | _ -> raise Not_found in
    let proof = arguments proof inputs inputs' in
    let rec requirements proof = match EConstr.kind !sigma (bz sigma (typ env sigma proof)) with
      | Constr.Prod (_,domain,_) when support_requirement sigma domain ->
        requirements (app proof [S.prove env sigma domain])
      | _ -> proof in
    let proof = app (requirements proof) (if check then [i;i';s;s'] else [i;i';s;s';ambient;ambient']) in
    let rec bounds proof = match EConstr.kind !sigma (bz sigma (typ env sigma proof)) with
      | Constr.Prod (_,domain,_) -> bounds (app proof [S.prove env sigma domain])
      | _ -> proof in
    let proof = bounds proof in
    unify env sigma (typ env sigma proof) goal;
    closed env sigma proof
  | _ -> raise Not_found
(* Cache only a successful identity search, scoped to the exact family list.
   Refolding still instantiates and checks the actual kernel conversion. *)
let native_raw_key env sigma h = measure "native_raw_key" (fun () ->
  match EConstr.kind !sigma h with
  | Constr.Const (c,_) -> Some c
  | Constr.Fix ((_,selected),(names,_,_)) ->
    S.update_raw_fix_table env;
    Hashtbl.find_opt S.raw_fix_constants (S.raw_fix_key selected names)
  | _ -> None)
(* Only native provider dictionaries may replace fixed support by the
   relational family proof. Ordinary exact dictionaries retain their required
   support obligation even if their method happens to be monotone. *)
let dictionary_uses_native_family env sigma dictionary =
  let found = ref false in
  let rec inspect term = if not !found then begin
    let h,_ = head sigma term in
    (match native_raw_key env sigma h with
    | Some c when S.is_raw_family c || Stdlib.Option.is_some (S.find_sized c) -> found := true
    | _ -> ());
    if not !found then EConstr.iter !sigma inspect term
  end in
  inspect dictionary; !found
let refold_generator env sigma generator =
  let rec visit term = match EConstr.kind !sigma term with
    | Constr.Fix _ ->
      (match native_raw_key env sigma term with
      | Some constant ->
        (* A kernel-identical monomorphic body needs no conversion search. *)
        let exact = attempt sigma (fun () ->
          let declaration = Environ.lookup_constant constant env in
          match declaration.Declarations.const_universes with
          | Declarations.Polymorphic _ -> raise Not_found
          | Declarations.Monomorphic ->
            let body = of_constr (Environ.constant_value_in env (constant,UVars.Instance.empty)) in
            if not (EConstr.eq_constr !sigma term body) then raise Not_found;
            measure "refold_exact" (fun () -> of_constr (Constr.mkConst constant))) in
        (match exact with Some value -> value | None ->
        match attempt sigma (fun () -> measure "refold_conversion" (fun () ->
          let state,value = Evd.fresh_global env !sigma (GlobRef.ConstRef constant) in sigma := state;
          unify env sigma term value;value)) with Some value -> value | None -> term)
      | None -> term)
    | Constr.CoFix _ -> term
    | _ -> EConstr.map !sigma visit term in
  measure "refold_generator" (fun () -> visit generator)

let generator_guard env sigma generator =
  let h,args = head sigma generator in
  match EConstr.kind !sigma h with
  | Constr.Case (ci,u,parameters,predicate,iv,check,branches) ->
    let check_type = whd env sigma (typ env sigma check) in
    let th,ts = head sigma check_type in
    if not (is_global sigma "Coq.Init.Datatypes.option" th &&
      match ts with [b] -> is_global sigma "Coq.Init.Datatypes.bool" b | _ -> false) then raise Not_found;
    let truth = app (global env sigma "Coq.Init.Datatypes.Some")
      [global env sigma "Coq.Init.Datatypes.bool";global env sigma "Coq.Init.Datatypes.true"] in
    let success = bz sigma (app (mkCase (ci,u,parameters,predicate,iv,truth,branches)) args) in
    check,success
  | _ -> raise Not_found
let frequency_list env sigma list =
  let h,args = head sigma (bz sigma list) in
  if is_global sigma "Coq.Init.Datatypes.nil" h then None else
  if is_global sigma "Coq.Init.Datatypes.cons" h then match args with [_;pair;tail] ->
    let _,fields = head sigma (bz sigma pair) in
    (match fields with [_;_;w;g] -> Some (w,g,tail) | _ -> raise Not_found)
  | _ -> raise Not_found else raise Not_found
let rec frequency_prefix env sigma a l l' n n' =
  match frequency_list env sigma l with
  | None -> proof_app env sigma (dp env sigma "frequency_prefix_nil") [a;n;n';l']
  | Some (w,g,tail) ->
    (match frequency_list env sigma l' with
    | None -> fail "plain-G frequency alternatives are not a source-order extension"
    | Some (w',g',tail') ->
      let bound = S.prove env sigma (app (global env sigma "Coq.Init.Peano.le") [w;w']) in
      let branch = S.prove env sigma (includes env sigma false a g g' n n') in
      let rest = frequency_prefix env sigma a tail tail' n n' in
      proof_app env sigma (dp env sigma "frequency_prefix_cons") [a;n;n';w;w';g;g';tail;tail';bound;branch;rest])
let frequency_member env sigma position list =
  let rec member position list = match frequency_list env sigma list with
    | None -> raise Not_found
    | Some (w,g,tail) ->
      let pair_type = typ env sigma (let _,parts = head sigma (bz sigma list) in match parts with [_;pair;_] -> pair | _ -> raise Not_found) in
      let pair = app (global env sigma "Coq.Init.Datatypes.pair") [global env sigma "Coq.Init.Datatypes.nat";typ env sigma g;w;g] in
      if position = 0 then pair,proof_app env sigma (global env sigma "Coq.Lists.List.in_eq") [pair_type;pair;tail]
      else let found,rest = member (position-1) tail in
        found,proof_app env sigma (global env sigma "Coq.Lists.List.in_cons") [pair_type;pair;found;tail;rest] in
  snd (member position list)
(* Universe instances can be convertible without being syntactically equal.
   Match only the same global computational head, lowering binder-independent
   occurrences before conversion. The transported predicate is still typed.
   A constant defined as another bare constant is the head it stands for: the
   relation parser reads such aliases through, so the executable source names
   the definition while the rule's evidence may still name the alias. *)
let rec alias_root env constant =
  let declaration = Environ.lookup_constant constant env in
  match declaration.Declarations.const_body with
  | Declarations.Def body ->
    (match Constr.kind body with Constr.Const (next,_) -> alias_root env next | _ -> constant)
  | _ -> constant
let replace_computed env sigma left right target =
  let exact = Termops.replace_term !sigma left right target in
  if not (EConstr.eq_constr !sigma exact target) then exact else
  let lh,_ = head sigma left in
  let same_head h = match EConstr.kind !sigma lh,EConstr.kind !sigma h with
    | Constr.Const (left,_),Constr.Const (right,_) ->
      Constant.CanOrd.equal left right ||
      Constant.CanOrd.equal (alias_root env left) (alias_root env right)
    | Constr.Proj (left,_,_),Constr.Proj (right,_,_) ->
      Constant.CanOrd.equal (Projection.constant left) (Projection.constant right)
    (* Two copies of one match can name its parameter types differently. *)
    | Constr.Case (left,_,_,_,_,_,_),Constr.Case (right,_,_,_,_,_,_) ->
      Ind.CanOrd.equal left.Constr.ci_ind right.Constr.ci_ind
    | _ -> false in
  match EConstr.kind !sigma lh with
  | Constr.Const _ | Constr.Proj _ | Constr.Case _ ->
    let rec visit depth term =
      match EConstr.kind !sigma term with
      | Constr.Fix _ | Constr.CoFix _ -> term
      | _ ->
      let candidate = same_head (fst (head sigma term)) in
      if candidate && List.for_all (fun i -> Vars.noccurn !sigma (i+1) term) (List.init depth Fun.id) &&
         (match attempt sigma (fun () ->
            let lowered = Vars.substl (List.init depth (fun _ -> mkProp)) term in
            if Evarutil.has_undefined_evars !sigma lowered || Evarutil.has_undefined_evars !sigma left then raise Not_found;
            unify env sigma lowered left) with Some () -> true | None -> false)
      then lift depth right
      else EConstr.map_with_binders !sigma succ visit depth term in
    visit 0 target
  | _ -> exact
let rewrite_known env sigma goal choices =
  let local_value value = match EConstr.kind !sigma value with
    | Constr.Rel i -> (match Environ.lookup_rel i env with
        | Context.Rel.Declaration.LocalDef _ -> whd env sigma value | _ -> value)
    | _ -> value in
  let rec select = function [] -> raise Not_found | evidence::rest ->
    let ty = bz sigma (typ env sigma evidence) in
    if not (is_global sigma "Coq.Init.Logic.eq" ty) then select rest else
    let _,args = head sigma ty in
    match args with [a;x;y] ->
      let x = local_value x and y = local_value y in
      let identity = match EConstr.kind !sigma evidence with
        | Constr.Rel index -> "rel:" ^ string_of_int (Environ.nb_rel env - index)
        | Constr.Var id -> "var:" ^ Id.to_string id | _ -> show env sigma evidence in
      if List.mem identity !S.used_equations then select rest else
      (match attempt ~label:"level2-context-transport" sigma (fun () ->
        let rewritten = replace_computed env sigma x y goal in
        if EConstr.eq_constr !sigma goal rewritten then raise Not_found;
        let occurs value term = match EConstr.kind !sigma value with
          | Constr.Rel i -> not (Vars.noccurn !sigma i term)
          | _ -> Termops.count_occurrences !sigma value term > 0 in
        (match EConstr.kind !sigma x with
        | Constr.Rel _ | Constr.Var _ ->
          if List.exists (fun value -> occurs value goal && occurs x (typ env sigma value)) choices then raise Not_found
        | _ -> ignore (typ env sigma rewritten));
        let predicate = mkLambda (anonymous,a,
          replace_computed (push env anonymous a) sigma (lift 1 x) (mkRel 1) (lift 1 goal)) in
        (match EConstr.kind !sigma x with Constr.Rel _ | Constr.Var _ -> () | _ -> ignore (typ env sigma predicate));
        let saved = !S.used_equations in S.used_equations := identity :: saved;
        let proof = Fun.protect ~finally:(fun () -> S.used_equations := saved)
          (fun () -> S.prove env sigma rewritten) in
        let symmetry = proof_app env sigma (dp env sigma "eq_sym_poly") [a;x;y;evidence] in
        proof_app env sigma (dp env sigma "eq_transport_poly") [a;predicate;y;x;symmetry;proof]) with
       | Some proof -> proof | None -> select rest)
    | _ -> select rest in
  select choices

let split_fuel_variable env sigma goal scrutinee =
  (match EConstr.kind !sigma scrutinee with Constr.Rel _ | Constr.Var _ -> () | _ -> raise Not_found);
  let domain = typ env sigma scrutinee in
  if not (is_global sigma "Coq.Init.Datatypes.nat" domain) then raise Not_found;
  let depends ty values = List.exists (fun v -> Termops.count_occurrences !sigma v ty > 0) values in
  let dependent = List.fold_left (fun selected v ->
    if EConstr.eq_constr !sigma v scrutinee then selected else
    if depends (typ env sigma v) (scrutinee::selected) then selected @ [v] else selected)
      [] (List.rev (local_terms env)) in
  let abstract v body = Termops.replace_term !sigma (lift 1 v) (mkRel 1) (lift 1 body) in
  let generalized = List.fold_right (fun v body -> mkProd (anonymous,typ env sigma v,abstract v body)) dependent goal in
  let predicate = mkLambda (anonymous,domain,abstract scrutinee generalized) in
  ignore (typ env sigma predicate);
  let indt = Inductiveops.find_rectype env !sigma domain in
  let family,_ = Inductiveops.dest_ind_type indt in
  let (ind,_),_ = Inductiveops.dest_ind_family family in
  let branches = Array.map (fun cs ->
    let rec fields inner depth values ty = match EConstr.kind !sigma ty with
      | Constr.Prod (na,dom,body) -> lambda inner sigma na dom (fun inner ->
        fields inner (depth+1) (List.map (lift 1) values @ [mkRel 1]) body)
      | _ -> let constructor = app (mkConstructU cs.Inductiveops.cs_cstr)
          (List.map (lift depth) cs.Inductiveops.cs_params @ values) in
        S.prove inner sigma (app (lift depth predicate) [constructor]) in
    fields env 0 [] (EConstr.it_mkProd_or_LetIn mkProp cs.Inductiveops.cs_args))
      (Inductiveops.get_constructors env family) in
  let ci = Inductiveops.make_case_info env ind Constr.RegularStyle in
  app (Inductiveops.make_case_or_project env !sigma indt ci (predicate,ERelevance.relevant) scrutinee branches) dependent

let eta_source env sigma generator =
  let h,args = head sigma generator in
  if not (is_global sigma "QuickChick.Generators.MkGen" h) then raise Not_found;
  match args with [_;sample] ->
    (match EConstr.kind !sigma sample with Constr.Lambda (_,_,body) ->
      (match EConstr.kind !sigma body with Constr.Lambda (_,_,body) ->
        let h,args = head sigma (normalize_sampler sigma (bz sigma body)) in
        if not (is_global sigma "QuickChick.Generators.run" h) then raise Not_found;
        (match args with [_;source;n;r] when EConstr.eq_constr !sigma n (mkRel 2) && EConstr.eq_constr !sigma r (mkRel 1) &&
          Vars.noccurn !sigma 1 source && Vars.noccurn !sigma 2 source -> Vars.substl [mkProp;mkProp] source | _ -> raise Not_found)
      | _ -> raise Not_found)
    | _ -> raise Not_found)
  | _ -> raise Not_found

let rec frequency_cover env sigma a list target n n' =
  match frequency_list env sigma list with
  | None -> proof_app env sigma (dp env sigma "frequency_cover_nil") [a;target;n;n']
  | Some (w,g,tail) ->
    let branch = S.prove env sigma (includes env sigma false a g target n n') in
    let rest = frequency_cover env sigma a tail target n n' in
    proof_app env sigma (dp env sigma "frequency_cover_cons") [a;target;n;n';w;g;tail;branch;rest]

let local_mono_candidates env sigma matches arguments =
  List.filter_map (fun (constant,proof,fuel,scope) ->
    if not (matches constant) then None else
    let depth = Environ.nb_rel env - scope in
    match arguments with
    | actual::_ when EConstr.eq_constr !sigma (bz sigma actual) (bz sigma (lift depth fuel)) ->
      Some (true,lift depth proof)
    | _ -> incr induction_fuel_skips; None) !induction_certificates

(* Compare indexed views at an abstract index and scrutinee first. Their
   handlers need only pointwise inclusion; no equality of type indices or
   uniqueness of equality proofs is assumed. *)
let cps_mono_active = ref false
let cps_monotone env sigma some a left right n n' goal =
  if !cps_mono_active then raise Not_found;
  let selected,left_args = head sigma left and selected',right_args = head sigma right in
  if List.length left_args <> 1 || List.length right_args <> 1 then raise Not_found;
  let case = match EConstr.kind !sigma selected with
    | Constr.Case (ci,u,params,predicate,iv,scrutinee,branches) -> ci,u,params,predicate,iv,scrutinee,branches
    | _ -> raise Not_found in
  unify env sigma selected selected';
  let _,_,params,_,_,scrutinee,_ = EConstr.annotate_case env !sigma case in
  let _,(expanded,_),_,_,_ = EConstr.expand_case env !sigma case in
  let index_name,index_domain,self_name,self_domain = match EConstr.kind !sigma expanded with
    | Constr.Lambda (iname,idomain,body) ->
      (match EConstr.kind !sigma body with Constr.Lambda (sname,sdomain,_) -> iname,idomain,sname,sdomain
       | _ -> raise Not_found)
    | _ -> raise Not_found in
  let statement = lambda env sigma index_name index_domain (fun index_env ->
    lambda index_env sigma self_name self_domain (fun self_env ->
      let abstract_case = match EConstr.kind !sigma (lift 2 selected) with
        | Constr.Case (ci,u,parameters,predicate,iv,_,branches) ->
            mkCase (ci,u,parameters,predicate,iv,mkRel 1,branches)
        | _ -> assert false in
      let handler_name,handler_type = match EConstr.kind !sigma (whd self_env sigma (typ self_env sigma abstract_case)) with
        | Constr.Prod (name,domain,_) -> name,domain | _ -> raise Not_found in
      lambda self_env sigma handler_name handler_type (fun left_env ->
        lambda left_env sigma anonymous (lift 1 handler_type) (fun right_env ->
          let rec obligation inner count payloads ty = match EConstr.kind !sigma (bz sigma ty) with
            | Constr.Prod (name,domain,body) ->
              mkProd (name,domain,obligation (push inner name domain) (count+1)
                (List.map (lift 1) payloads @ [mkRel 1]) body)
            | _ -> includes inner sigma some (lift (count+4) a)
                (app (mkRel (count+2)) payloads) (app (mkRel (count+1)) payloads)
                (lift (count+4) n) (lift (count+4) n') in
          let premise = obligation right_env 0 [] (lift 2 handler_type) in
          lambda right_env sigma anonymous premise (fun proof_env ->
            let target = includes proof_env sigma some (lift 5 a)
              (app (lift 3 abstract_case) [mkRel 3]) (app (lift 3 abstract_case) [mkRel 2])
              (lift 5 n) (lift 5 n') in
            let saved = !cps_mono_active in cps_mono_active := true;
            Fun.protect ~finally:(fun () -> cps_mono_active := saved)
              (fun () -> S.split_case ~depth:0 proof_env sigma target)))))) in
  let _,actual_arguments = head sigma (whd env sigma (typ env sigma scrutinee)) in
  let actual_index = List.nth actual_arguments (Array.length params) in
  let partial = app statement [actual_index;scrutinee;List.hd left_args;List.hd right_args] in
  let premise = match EConstr.kind !sigma (whd env sigma (typ env sigma partial)) with
    | Constr.Prod (_,domain,_) -> domain | _ -> raise Not_found in
  let proof = app partial [S.prove env sigma premise] in
  unify env sigma (typ env sigma proof) goal;
  proof

let mono_inner env sigma some a g g' n n' =
  let call name args = proof_app env sigma (dp env sigma name) args in
  let g = canonical_generator env sigma g and g' = canonical_generator env sigma g' in
  let g,_ = refold_raw_fixes env sigma g and g',_ = refold_raw_fixes env sigma g' in
  let goal = includes env sigma some a g g' n n' in
  let h,args = head sigma g and h',args' = head sigma g' in
  let contextual = if !cps_mono_active then
    try_proofs env sigma (local_terms env) goal else None in
  match contextual with Some proof -> proof | None ->
  let pair name = is_global sigma name h && is_global sigma name h' in
  let recurse some a g g' n n' = S.prove env sigma (includes env sigma some a g g' n n') in
  let backtrack_left () = match args' with
    | [_;wl;wr;gl;gr] when is_global sigma "QuickChick.DerivedProofs.backtrack_pair" h' ->
      let one = app (global env sigma "Coq.Init.Datatypes.S") [global env sigma "Coq.Init.Datatypes.O"] in
      let positive = S.prove env sigma (app (global env sigma "Coq.Init.Peano.le") [one;wl]) in
      let evidence = recurse true a g (app gl [global env sigma "Coq.Init.Datatypes.tt"]) n n' in
      call "includes_backtrack_left" [a;g;wl;wr;gl;gr;n;n';positive;evidence]
    | _ -> raise Not_found in
  let key = match native_raw_key env sigma h,native_raw_key env sigma h' with
    | Some c,Some c' when Constant.CanOrd.equal c c' -> Some c | _ -> None in
  let matches c = match key with Some key -> Constant.CanOrd.equal key c | None -> false in
  let known = local_mono_candidates env sigma matches args @
    List.map (fun (_,name) -> false,global env sigma name) (match key with Some c -> certificates_of c | None -> []) in
  let known = List.find_map (fun (local,proof) -> attempt ~label:"level2-raw-mono" sigma (fun () ->
    apply_mono_certificate env sigma false local proof args args' n n' goal)) known in
  match known with Some proof -> proof | None ->
  let base_step = if some then attempt ~label:"level2-base-injection" sigma (fun () ->
    let constant = match key with Some c -> c | None -> raise Not_found in
    let _,base,all = S.rules_of constant in
    if base = [] || List.length base = List.length all then raise Not_found;
    (match args,args' with f::_,f'::_ ->
      if not (is_global sigma "Coq.Init.Datatypes.O" (bz sigma f) &&
              is_global sigma "Coq.Init.Datatypes.S" (bz sigma f')) then raise Not_found
    | _ -> raise Not_found);
    let proof = apply_lemma env sigma "includes_backtrack_left" goal in
    incr base_injections;proof) else None in
  match base_step with Some proof -> proof | None ->
  let zero_candidates = if not some || !monotonicity_depth > 5 then [] else
    match !zero_root with Some (c,left_head,fuel::left_tail,right_head,right,scope) ->
      let candidates = List.filter (fun (owner,_) -> Constant.CanOrd.equal c owner) !zero_certificates in
      let eligible = is_global sigma "Coq.Init.Datatypes.O" (bz sigma fuel) ||
        candidates <> [] && pair "QuickChick.DerivedProofs.backtrack_pair" &&
        Stdlib.Option.is_some (attempt sigma (fun () ->
          let depth = Environ.nb_rel env - scope in
          if depth < 0 then raise Not_found;
          let zero = global env sigma "Coq.Init.Datatypes.O" in
          let base head tail =
            let call = app (lift depth head) (zero :: List.map (lift depth) tail) in
            let program = canonical_generator env sigma (delta env sigma call) in
            fst (refold_raw_fixes env sigma program) in
          let left_base = base left_head left_tail in
          let right_base = match right with _::tail -> base right_head tail | _ -> raise Not_found in
          (* Shape comparison never unfolds a mismatching program. The actual
             certificate application below still solves universe constraints
             and is checked against the complete goal and by the kernel. *)
          if not (EConstr.eq_constr_nounivs !sigma g left_base &&
                  EConstr.eq_constr_nounivs !sigma g' right_base) then raise Not_found)) in
      if eligible then candidates
      else (if candidates <> [] then incr zero_positive_skips; [])
    | _ -> [] in
  let zero = List.find_map (fun (_,name) -> attempt ~label:"level2-zero-cache" sigma (fun () ->
    let _,_,left,_,right,scope = Option.get !zero_root in
    let depth = Environ.nb_rel env - scope in
    if depth < 0 then raise Not_found;
    let left = List.map (lift depth) left and right = List.map (lift depth) right in
    let proof = apply_mono_certificate env sigma false false (global env sigma name) left right n n' goal in
    incr zero_hits;
    (match left with fuel::_ when not (is_global sigma "Coq.Init.Datatypes.O" (bz sigma fuel)) -> incr zero_base_hits | _ -> ());
    proof)) zero_candidates in
  match zero with Some proof -> proof | None ->
  let eta = attempt sigma (fun () ->
    let source = eta_source env sigma g and target = eta_source env sigma g' in
    let evidence = recurse some a source target n n' in
    let proof = call (if some then "includes_some_lift_generator" else "includes_lift_generator") [a;source;target;n;n';evidence] in
    unify env sigma (typ env sigma proof) goal;proof) in
  match eta with Some proof -> proof | None ->
  let rewritten = attempt sigma (fun () -> rewrite_known env sigma goal (local_terms env)) in
  match rewritten with Some proof -> proof | None ->
  let cps = attempt ~label:"level2-cps-monotonicity" sigma (fun () ->
    cps_monotone env sigma some a g g' n n' goal) in
  match cps with Some proof -> proof | None ->
  let direct_guard = if some then attempt ~label:"level2-direct-guard" sigma (fun () ->
    let check,body = generator_guard env sigma g and check',body' = generator_guard env sigma g' in
    let prefix = S.prove env sigma (app (dp env sigma "CheckIncludes") [check;check']) in
    let continuation = S.prove env sigma (includes env sigma true a body body' n n') in
    let proof = proof_app env sigma (dp env sigma "includes_check_guard") [a;check;check';body;body';n;n';prefix;continuation] in
    unify env sigma (typ env sigma proof) goal;proof) else None in
  match direct_guard with Some proof -> proof | None ->
  let guarded_left = if some then attempt ~label:"level2-guard-left" sigma (fun () ->
    let check,body = generator_guard env sigma g in
    let option_bool = app (global env sigma "Coq.Init.Datatypes.option") [global env sigma "Coq.Init.Datatypes.bool"] in
    let truth = app (global env sigma "Coq.Init.Datatypes.Some") [global env sigma "Coq.Init.Datatypes.bool";global env sigma "Coq.Init.Datatypes.true"] in
    let prefix = eq env sigma option_bool check truth in
    let evidence = lambda env sigma anonymous prefix (fun inner ->
      S.prove inner sigma (includes inner sigma true (lift 1 a) (lift 1 body) (lift 1 g') (lift 1 n) (lift 1 n'))) in
    let proof = proof_app env sigma (dp env sigma "includes_check_left") [a;check;body;g';n;n';evidence] in
    unify env sigma (typ env sigma proof) goal;proof) else None in
  match guarded_left with Some proof -> proof | None ->
  let guarded_right = if some then attempt ~label:"level2-guard-right" sigma (fun () ->
    let check,body = generator_guard env sigma g' in
    let option_bool = app (global env sigma "Coq.Init.Datatypes.option") [global env sigma "Coq.Init.Datatypes.bool"] in
    let truth = app (global env sigma "Coq.Init.Datatypes.Some") [global env sigma "Coq.Init.Datatypes.bool";global env sigma "Coq.Init.Datatypes.true"] in
    let prefix = S.prove env sigma (eq env sigma option_bool check truth) in
    let continuation = S.prove env sigma (includes env sigma true a g body n n') in
    let proof = proof_app env sigma (dp env sigma "includes_check_right") [a;check;g;body;n;n';prefix;continuation] in
    unify env sigma (typ env sigma proof) goal;proof) else None in
  match guarded_right with Some proof -> proof | None ->
  let guard = if some then match attempt sigma (fun () ->
    ignore (generator_guard env sigma g);ignore (generator_guard env sigma g')) with
    | Some () -> try_proofs env sigma
      [dp env sigma "includes_check_guard";dp env sigma "includes_decOpt_pos";dp env sigma "includes_decOpt_neg"] goal
    | None -> None else None in
  match guard with Some proof -> proof | None ->
  if some && is_global sigma "QuickChick.Generators.returnGen" h &&
    (match args with [_;x] -> is_global sigma "Coq.Init.Datatypes.None" x | _ -> false)
  then call "includes_some_fail" [a;g';n;n']
  else if pair "QuickChick.Generators.returnGen" then
    apply_lemma env sigma (if some then "includes_ret_some" else "includes_ret") goal
  else if pair "QuickChick.Generators.thunkGen" then
    (match args,args' with [_;k],[_;k'] ->
      let unit = global env sigma "Coq.Init.Datatypes.tt" in
      call (if some then "includes_thunkGen" else "includes_thunk_data") [a;k;k';n;n';recurse some a (app k [unit]) (app k' [unit]) n n']
    | _ -> raise Not_found)
  else if pair "QuickChick.Generators.bindGenOpt" then
    (match args,args' with [b;_;source;k],[b';_;source';k'] ->
      unify env sigma b b';
      let first = recurse true b source source' n n' in
      let next = lambda env sigma anonymous b (fun inner ->
        S.prove inner sigma (includes inner sigma true (lift 1 a)
          (app (lift 1 k) [mkRel 1]) (app (lift 1 k') [mkRel 1]) (lift 1 n) (lift 1 n'))) in
      call "includes_bindGenOpt" [b;a;source;source';k;k';n;n';first;next]
    | _ -> raise Not_found)
  else if pair "QuickChick.Generators.bindGen" then
    (match args,args' with [b;_;source;k],[b';_;source';k'] ->
      unify env sigma b b';
      let first = recurse false b source source' n n' in
      let next = lambda env sigma anonymous b (fun inner ->
        S.prove inner sigma (includes inner sigma some (lift 1 a)
          (app (lift 1 k) [mkRel 1]) (app (lift 1 k') [mkRel 1]) (lift 1 n) (lift 1 n'))) in
      call (if some then "includes_bindGen_some" else "includes_bindGen")
        [b;a;source;source';k;k';n;n';first;next]
    | _ -> raise Not_found)
  else if not some && is_global sigma "QuickChick.Generators.freq_" h &&
    (match args with [_;_;l] -> frequency_list env sigma l = None | _ -> false) then
    (match args with [_;d;_] -> call "includes_frequency_empty_left" [a;d;g';n;n';recurse false a d g' n n'] | _ -> raise Not_found)
  else if not some && is_global sigma "QuickChick.Generators.freq_" h' &&
    (match args' with [_;_;l] -> frequency_list env sigma l = None | _ -> false) then
    (match args' with [_;d;_] -> call "includes_frequency_empty_right" [a;g;d;n;n';recurse false a g d n n'] | _ -> raise Not_found)
  else if not some && pair "QuickChick.Generators.freq_" then
    (match args,args' with [_;d;l],[_;d';l'] ->
      let positive = attempt sigma (fun () -> S.prove env sigma (app (global env sigma "Coq.Init.Peano.le")
        [app (global env sigma "Coq.Init.Datatypes.S") [global env sigma "Coq.Init.Datatypes.O"];
         app (dp env sigma "frequency_sum") [typ env sigma d;l]])) in
      let prefix = attempt sigma (fun () -> frequency_prefix env sigma a l l' n n') in
      (match prefix,positive with
      | Some prefix,Some positive -> call "includes_frequency" [a;d;d';l;l';n;n';positive;prefix]
      | Some prefix,None -> let default = recurse false a d g' n n' in
        call "includes_frequency_fallback" [a;d;d';l;l';n;n';default;prefix]
      | None,_ -> let default = recurse false a d g' n n' in
        let branches = frequency_cover env sigma a l g' n n' in
        call "includes_frequency_cover" [a;d;d';l;l';n;n';default;branches])
    | _ -> raise Not_found)
  else if not some && is_global sigma "QuickChick.Generators.freq_" h' then
    (match args' with [_;d;l] ->
      let rec choices i list = match frequency_list env sigma list with None -> []
        | Some (w,k,tail) -> (i,w,k) :: choices (i+1) tail in
      let branches = choices 0 l in
      let direct = List.find_map (fun (i,w,k) -> attempt sigma (fun () ->
        let positive = S.prove env sigma (app (global env sigma "Coq.Init.Peano.le")
          [app (global env sigma "Coq.Init.Datatypes.S") [global env sigma "Coq.Init.Datatypes.O"];w]) in
        let branch = recurse false a g k n n' in
        call "includes_frequency_member" [a;g;d;l;w;k;n;n';frequency_member env sigma i l;positive;branch])) branches in
      (match direct,branches with Some proof,_ -> proof
      | None,[(0,w,k)] -> call "includes_frequency_singleton" [a;g;d;k;w;n;n';recurse false a g d n n';recurse false a g k n n']
      | _ -> raise Not_found)
    | _ -> raise Not_found)
  else if some && pair "QuickChick.DerivedProofs.backtrack_pair" then
    let direct = attempt ~label:"level2-mono-pair-arguments" sigma (fun () -> S.measure "mono_pair" (fun () ->
      match args,args' with [_;wl;wr;gl;gr],[_;wl';wr';gl';gr'] ->
        let order x y = S.prove env sigma (app (global env sigma "Coq.Init.Peano.le") [x;y]) in
        let left_weight = order wl wl' and right_weight = order wr wr' in
        let unit = global env sigma "Coq.Init.Datatypes.tt" in
        let left = recurse true a (app gl [unit]) (app gl' [unit]) n n' in
        let right = recurse true a (app gr [unit]) (app gr' [unit]) n n' in
        call "includes_backtrack_pair" [a;wl;wr;wl';wr';gl;gr;gl';gr';n;n';left_weight;right_weight;left;right]
      | _ -> raise Not_found)) in
    (match direct with Some proof -> proof | None ->
      match attempt ~label:"level2-mono-left-arguments" sigma backtrack_left with
      | Some proof -> proof | None ->
        match attempt ~label:"level2-mono-pair" sigma (fun () -> apply_lemma env sigma "includes_backtrack_pair" goal) with
        | Some proof -> proof | None -> apply_lemma env sigma "includes_backtrack_left" goal)
  else if not some && pair "QuickChick.Producer.listOf" then
    (match args,args' with [_;_;b;source],[_;_;b';source'] ->
      unify env sigma b b';
      call "includes_list_data" [b;source;source';n;n';
        S.prove env sigma (app (global env sigma "Coq.Init.Peano.le") [n;n']);
        recurse false b source source' n n']
    | _ -> raise Not_found)
  else
    let sized = if pair "QuickChick.Classes.arbitrarySized" then begin
      let saved = !missing_contracts in
      let result = attempt sigma (fun () ->
        match args,args' with [b;dictionary;s],[b';dictionary';s'] ->
          unify env sigma b b';
          let order x y = S.prove env sigma (app (global env sigma "Coq.Init.Peano.le") [x;y]) in
          let relation = app (dp env sigma "GenSizedRelation") [b;dictionary;dictionary'] in
          (match local_contract env sigma relation with
          | Some evidence -> call "includes_genSized_relation" [b;dictionary;dictionary';s;s';n;n';evidence;order s s';order n n']
          | None ->
            unify env sigma dictionary dictionary';
            let proof = exact_contract env sigma "QuickChick.DerivedProofs.GenSizedSupport" [b;dictionary] in
            call "includes_genSized" [b;dictionary;proof;s;s';n;n';order s s';order n n'])
        | _ -> raise Not_found) in
      (match result,args with
      | None,[_;dictionary;_] when dictionary_uses_native_family env sigma dictionary ->
          missing_contracts := saved
      | _ -> ()); result
    end else None in
    match sized with Some proof -> proof | None ->
    let cover = if some && is_global sigma "QuickChick.DerivedProofs.backtrack_pair" h' then
      (match attempt sigma backtrack_left with Some proof -> Some proof
       | None -> attempt sigma (fun () -> apply_lemma env sigma "includes_backtrack_left" goal)) else None in
    match cover with Some proof -> proof | None ->
    let peel = attempt ~label:"level2-mono-peel" sigma (fun () ->
      let expose generator =
        let h,_ = head sigma generator in
        if List.exists (fun name -> is_global sigma name h)
          ["QuickChick.Generators.returnGen";"QuickChick.Generators.bindGen";
           "QuickChick.Generators.bindGenOpt";
           "QuickChick.Generators.MkGen";"QuickChick.Generators.freq_";"QuickChick.DerivedProofs.backtrack_pair"]
        then generator else canonical_generator env sigma (delta env sigma generator) in
      let reduced = expose g and reduced' = expose g' in
      if EConstr.eq_constr !sigma g reduced && EConstr.eq_constr !sigma g' reduced' then raise Not_found;
      recurse some a reduced reduced' n n') in
    match peel with Some proof -> proof | None ->
    let data_fuel = if some then None else List.find_map (fun generator ->
      let h,args = head sigma generator in
      match native_raw_key env sigma h,args with
      | Some c,fuel::_ when List.exists (Constant.CanOrd.equal c) !plain_families ->
        attempt sigma (fun () -> split_fuel_variable env sigma goal fuel)
      | _ -> None) [g';g] in
    match data_fuel with Some proof -> proof | None ->
    if some then (match attempt sigma (fun () -> apply_lemma env sigma "includes_backtrack_left" goal) with
      | Some proof -> proof | None -> S.split_case ~depth:0 env sigma goal)
    else S.split_case ~depth:0 env sigma goal
let active_mono_goals = ref []
let mono_profile_last = ref 0.
let mono_progress = S.fresh_progress ()
let mono env sigma some a g g' n n' =
  let context = Environ.rel_context env in
  let ground_context = List.for_all (function
    | Context.Rel.Declaration.LocalAssum (_,ty) -> not (Evarutil.has_undefined_evars !sigma (of_constr ty))
    | Context.Rel.Declaration.LocalDef (_,value,ty) -> not (Evarutil.has_undefined_evars !sigma (of_constr value) || Evarutil.has_undefined_evars !sigma (of_constr ty))) context in
  let ground = ground_context && not (List.exists (Evarutil.has_undefined_evars !sigma) [a;g;g';n;n']) in
  let declaration_equal left right = match left,right with
    | Context.Rel.Declaration.LocalAssum (na,ty),Context.Rel.Declaration.LocalAssum (nb,ty') ->
      na.Context.binder_relevance = nb.Context.binder_relevance && EConstr.eq_constr !sigma (of_constr ty) (of_constr ty')
    | Context.Rel.Declaration.LocalDef (na,value,ty),Context.Rel.Declaration.LocalDef (nb,value',ty') ->
      na.Context.binder_relevance = nb.Context.binder_relevance && EConstr.eq_constr !sigma (of_constr value) (of_constr value') && EConstr.eq_constr !sigma (of_constr ty) (of_constr ty')
    | _ -> false in
  let same (old_context,old_some,old_g,old_g',old_n,old_n') =
    (context == old_context || List.length context = List.length old_context && List.for_all2 declaration_equal context old_context) && old_some = some &&
    List.for_all2 (EConstr.eq_constr !sigma) [g;g';n;n'] [old_g;old_g';old_n;old_n'] in
  if ground && List.exists same !active_mono_goals then
    fail ("cyclic structural monotonicity obligation: " ^ show env sigma (includes env sigma some a g g' n n'));
  let root_profile = if !monotonicity_depth <> 0 || not (S.profile_phases ()) then None else
    let h,left = head sigma g and h',right = head sigma g' in
    match native_raw_key env sigma h,native_raw_key env sigma h',left,right with
    | Some c,Some c',fuel::_,fuel'::_ when Constant.CanOrd.equal c c' &&
        S.find_rules c <> [] ->
      let rec fuel_tag budget value =
        if budget = 0 then "..." else
        let h,args = head sigma value in
        if is_global sigma "Coq.Init.Datatypes.O" h then "0"
        else if is_global sigma "Coq.Init.Datatypes.S" h then
          (match args with [n] -> "S(" ^ fuel_tag (budget-1) n ^ ")" | _ -> "S")
        else match EConstr.kind !sigma value with
          | Constr.Rel n -> "rel" ^ string_of_int n
          | Constr.Var id -> Id.to_string id
          | _ -> "term" in
      let label = Constant.to_string c in
      Feedback.msg_notice (Pp.str (Printf.sprintf "[qc-mono-root] raw=%s left_fuel=%s right_fuel=%s context=%d"
        label (fuel_tag 8 fuel) (fuel_tag 8 fuel') (Environ.nb_rel env)));
      Some (label,Sys.time ())
    | _ -> None in
  let now = Sys.time () in
  if Sys.getenv_opt "QC_SOUNDNESS_PROFILE" = Some "1" && now -. !mono_profile_last > 5. then begin
    mono_profile_last := now;
    let excerpt term = let s = show env sigma term in if String.length s > 1200 then String.sub s 0 1200 else s in
    let equations = List.filter_map (fun evidence -> let ty = typ env sigma evidence in
      if is_global sigma "Coq.Init.Logic.eq" ty then Some (excerpt ty) else None) (local_terms env) in
    Feedback.msg_notice (Pp.str (Printf.sprintf "[qc-mono-progress] depth=%d context=%d left=%s right=%s equations=%s"
      !monotonicity_depth (Environ.nb_rel env) (excerpt g) (excerpt g') (String.concat "; " equations)))
  end;
  let saved = !active_mono_goals in
  let saved_root = !zero_root in
  if !monotonicity_depth = 0 then
    zero_root := (match attempt sigma (fun () ->
      let h,left = head sigma g and h',right = head sigma g' in
      match native_raw_key env sigma h,native_raw_key env sigma h' with
      | Some c,Some c' when Constant.CanOrd.equal c c' -> c,h,left,h',right,Environ.nb_rel env
      | _ -> raise Not_found) with Some root -> Some root | None -> None);
  if ground then active_mono_goals := (context,some,g,g',n,n') :: saved;
  incr monotonicity_depth;
  let proof = Fun.protect ~finally:(fun () -> decr monotonicity_depth;active_mono_goals := saved;zero_root := saved_root)
    (fun () -> S.guard_progress mono_progress ~limit:128 ~depth:(!monotonicity_depth-1) sigma (fun () -> [g;g'])
      (fun () -> "non-progressing monotonicity obligation: " ^ show env sigma (includes env sigma some a g g' n n'))
      (fun () -> mono_inner env sigma some a g g' n n')) in
  Option.iter (fun (label,started) -> Feedback.msg_notice (Pp.str (Printf.sprintf
    "[qc-mono-root-done] raw=%s cpu_seconds=%.6f" label (Sys.time () -. started)))) root_profile;
  proof
let arithmetic env sigma goal =
  let _,bounds = head sigma (bz sigma goal) in
  let positive_frequency = match bounds with [one;total] -> attempt sigma (fun () ->
    let h,args = head sigma total in
    if not (is_global sigma "QuickChick.DerivedProofs.frequency_sum" h) then raise Not_found;
    match args with [_;l] ->
      let expected = app (global env sigma "Coq.Init.Datatypes.S") [global env sigma "Coq.Init.Datatypes.O"] in
      unify env sigma one expected;
      (match frequency_list env sigma l with None -> raise Not_found | Some _ ->
        match try_proofs env sigma [dp env sigma "frequency_positive_head";dp env sigma "frequency_positive_tail"] goal with
        | Some proof -> proof | None -> raise Not_found)
    | _ -> raise Not_found) | _ -> None in
  match positive_frequency with Some proof -> Some proof | None ->
  let direct = List.find_map (fun proof ->
    let target = typ env sigma proof in
    if not (is_global sigma "Coq.Init.Peano.le" target) then None else
    attempt sigma (fun () -> unify env sigma target goal;proof)) (local_terms env) in
  match direct with Some proof -> Some proof | None ->
  let lemmas = ["Stdlib.Arith.PeanoNat.Nat.le_refl";"Stdlib.Arith.PeanoNat.Nat.le_0_l"] in
  let simple = try_proofs env sigma (List.map (global env sigma) lemmas) goal in
  match simple with Some p -> Some p | None ->
  let predecessor = List.find_map (fun evidence -> attempt sigma (fun () ->
    let target = bz sigma (typ env sigma evidence) in
    let _,parts = head sigma target in
    if not (is_global sigma "Coq.Init.Peano.le" target) then raise Not_found;
    match parts with [x;y] ->
      let _,xs = head sigma x and _,ys = head sigma y in
      if not (is_global sigma "Coq.Init.Datatypes.S" x && is_global sigma "Coq.Init.Datatypes.S" y) then raise Not_found;
      (match xs,ys with [x],[y] ->
        let proof = app (global env sigma "Coq.Init.Peano.le_S_n") [x;y;evidence] in
        unify env sigma (typ env sigma proof) goal;proof
      | _ -> raise Not_found)
    | _ -> raise Not_found)) (local_terms env) in
  match predecessor with Some proof -> Some proof | None ->
  let weakened = List.find_map (fun evidence -> attempt sigma (fun () ->
    let target = bz sigma (typ env sigma evidence) in
    let _,parts = head sigma target in
    if not (is_global sigma "Coq.Init.Peano.le" target) then raise Not_found;
    match parts with [x;y] ->
      let candidates = [proof_app env sigma (dp env sigma "le_raise_upper") [x;y;evidence]] @
        (let h,args = head sigma x in if is_global sigma "Coq.Init.Datatypes.S" h then
          match args with [n] -> [proof_app env sigma (dp env sigma "le_drop_lower") [n;y;evidence]] | _ -> [] else []) in
      (match List.find_map (fun proof -> attempt sigma (fun () -> unify env sigma (typ env sigma proof) goal;proof)) candidates with
      | Some proof -> proof | None -> raise Not_found)
    | _ -> raise Not_found)) (local_terms env) in
  match weakened with Some proof -> Some proof | None ->
  let structured = try_proofs env sigma [dp env sigma "le_sub_one";dp env sigma "le_sum"] goal in
  match structured with Some proof -> Some proof | None ->
  let target = bz sigma goal in
  let _,parts = head sigma target in
  match parts with [x;y] when is_global sigma "Coq.Init.Peano.le" target ->
    let sx = is_global sigma "Coq.Init.Datatypes.S" x and sy = is_global sigma "Coq.Init.Datatypes.S" y in
    let lemma = if sx && sy then Some "Stdlib.Arith.PeanoNat.Nat.succ_le_mono" else None in
    (match lemma with Some _ ->
      (* le_n_S is structurally decreasing on both bounds. *)
      try_proofs env sigma [global env sigma "Coq.Init.Peano.le_n_S"] goal
    | None -> None)
  | _ -> None
let extension env sigma goal =
  (* Most branch leaves are pure returns or impossible generation. Prove
     those before scanning equality contexts or expanding inversion facts. *)
  let h,args = head sigma (Reductionops.whd_betaiotazeta env !sigma goal) in
  if is_global sigma "Coq.Init.Peano.lt" h then
    Some (S.prove env sigma (whd env sigma goal))
  else
  let quick = attempt sigma (fun () ->
    if is_global sigma "Coq.Init.Peano.le" h then
      let constructor_bound = attempt sigma (fun () ->
        let zero_le = global env sigma "Stdlib.Arith.PeanoNat.Nat.le_0_l" in
        let successor_le = global env sigma "Coq.Init.Peano.le_n_S" in
        let reflexive = global env sigma "Stdlib.Arith.PeanoNat.Nat.le_refl" in
        (* Reduce only each bound's head.  Peeling both successors closes
           k <= S^k n at 0 <= n, without searching through the upper sum.
           The budget bounds this fast path; neutral/long bounds retain
           the existing structural arithmetic rules. *)
        let rec descend budget lower upper =
          if EConstr.eq_constr !sigma lower upper then app reflexive [lower]
          else if budget = 0 then raise Not_found
          else
            let lower = whd env sigma lower in
            let constructor,parts = head sigma lower in
            if is_global sigma "Coq.Init.Datatypes.O" constructor then app zero_le [upper]
            else if is_global sigma "Coq.Init.Datatypes.S" constructor then
              match parts with [n] ->
                let upper = whd env sigma upper in
                let constructor,parts = head sigma upper in
                if not (is_global sigma "Coq.Init.Datatypes.S" constructor) then raise Not_found;
                (match parts with [m] -> app successor_le [n;m;descend (budget-1) n m]
                | _ -> raise Not_found)
              | _ -> raise Not_found
            else raise Not_found in
        match args with [lower;upper] ->
          let proof = descend 4096 lower upper in
          unify env sigma (typ env sigma proof) goal;proof
        | _ -> raise Not_found) in
      (match constructor_bound with Some proof -> proof | None ->
        match try_proofs env sigma [global env sigma "Stdlib.Arith.PeanoNat.Nat.le_refl";
          global env sigma "Stdlib.Arith.PeanoNat.Nat.le_0_l"] goal with Some p -> p | None -> raise Not_found)
    else if is_global sigma "QuickChick.DerivedProofs.IncludesSome" h ||
      is_global sigma "QuickChick.DerivedProofs.Includes" h then
      match args with [a;g;g';n;n'] ->
        let lh,ls = head sigma g and rh,rs = head sigma g' in
        let some = is_global sigma "QuickChick.DerivedProofs.IncludesSome" h in
        if not (is_global sigma "QuickChick.Generators.returnGen" lh) then raise Not_found;
        (match ls with [_;value] ->
          if some && is_global sigma "Coq.Init.Datatypes.None" value then
            proof_app env sigma (dp env sigma "includes_some_fail") [a;g';n;n']
          else if is_global sigma "QuickChick.Generators.returnGen" rh then
            (match rs with [_;other] when EConstr.eq_constr !sigma value other ->
              proof_app env sigma (dp env sigma (if some then "includes_ret_some" else "includes_ret")) [a;value;n;n']
            | _ -> raise Not_found)
          else raise Not_found
        | _ -> raise Not_found)
      | _ -> raise Not_found
    else raise Not_found) in
  match quick with Some p -> Some p | None ->
  let impossible = List.find_map (fun evidence ->
    let target = Reductionops.whd_betaiotazeta env !sigma (typ env sigma evidence) in
    if not (is_global sigma "Coq.Init.Peano.le" target) then None else
    let _,args = head sigma (bz sigma target) in
    match args with [x;y] when is_global sigma "Coq.Init.Datatypes.S" x && is_global sigma "Coq.Init.Datatypes.O" y ->
      let _,xs = head sigma x in
      (match xs with [n] -> Some (app (dp env sigma "le_impossible") [n;evidence]) | _ -> None)
    | _ -> None) (local_terms env) in
  match impossible with Some proof -> Some (app (global env sigma "Coq.Init.Logic.False_rect") [goal;proof]) | None ->
  let contradiction = attempt sigma (fun () ->
    let _,_,proof = List.find (fun (_,target,_) -> is_global sigma "Coq.Init.Logic.False" target)
      (constructor_field_equalities env sigma (local_terms env)) in
    app (global env sigma "Coq.Init.Logic.False_rect") [goal;proof]) in
  match contradiction with Some proof -> Some proof | None ->
  let h,args = head sigma (Reductionops.whd_betaiotazeta env !sigma goal) in
  if is_global sigma "QuickChick.DerivedProofs.IncludesSome" h ||
     is_global sigma "QuickChick.DerivedProofs.Includes" h then
    (match args with [a;g;g';n;n'] ->
      Some (mono env sigma (is_global sigma "QuickChick.DerivedProofs.IncludesSome" h) a g g' n n')
    | _ -> raise Not_found)
  else if is_global sigma "Coq.Init.Peano.le" h then arithmetic env sigma goal
  else match !check_prover env sigma goal with Some proof -> Some proof | None -> !eventual_prover env sigma goal
let with_level enabled f =
  let saved_emit = !S.emit_proofs in
  if enabled && Sys.getenv_opt "QC_CORRECTNESS_PROFILE_ONLY" = Some "1" then S.emit_proofs := false;
  let priority = !S.priority_prover in
  let plain = !plain_families in
  plain_families := [];
  let zero_saved = !zero_certificates in
  zero_certificates := [];
  let saved = !active and previous = !S.extension_prover and certs = !certificates and complete = !completion_certificates and recursive = !induction_certificates and checkers = !checker_certificates and missing = !missing_contracts in
  Hashtbl.reset spine_lemmas;
  active := enabled; missing_contracts := []; certificates := []; completion_certificates := []; induction_certificates := []; checker_certificates := [];
  if enabled then begin
    S.extension_prover := extension;
    S.priority_prover := (fun env sigma goal ->
      if List.exists (fun name -> is_global sigma name goal)
        ["QuickChick.DerivedProofs.IncludesSome";"QuickChick.DerivedProofs.Includes";
         "QuickChick.DerivedProofs.CheckIncludes";"Coq.Init.Peano.le";"Coq.Init.Peano.lt";
         "QuickChick.DerivedProofs.Eventually";"QuickChick.DerivedProofs.RawEventually";
         "QuickChick.DerivedProofs.DataEventually";"QuickChick.DerivedProofs.WeightPositive";
         "QuickChick.DerivedProofs.GenSizedSupport";"QuickChick.DerivedProofs.GenSupport";
         "QuickChick.DerivedProofs.RawMonotone";"QuickChick.DerivedProofs.Monotone";
         "QuickChick.DerivedProofs.RawDataMonotone";"QuickChick.DerivedProofs.RawDataEventually";
         "QuickChick.DerivedProofs.GenSizedRelation";"QuickChick.DerivedProofs.GenRelation";
         "QuickChick.DerivedProofs.ProviderMonotone";"QuickChick.DerivedProofs.ProviderEventually";
         "QuickChick.DerivedProofs.CoFinal";
         "QuickChick.DerivedProofs.RawCheckEventually";"QuickChick.DerivedProofs.RawCheckMonotone";
         "QuickChick.DerivedProofs.CheckEventually";"QuickChick.DerivedProofs.CheckEventuallyFalse";
         "QuickChick.DerivedProofs.FamilyCert"] then extension env sigma goal else None)
  end;
  Fun.protect ~finally:(fun () -> S.emit_proofs := saved_emit;active := saved;plain_families := plain;S.priority_prover := priority;S.extension_prover := previous;zero_certificates := zero_saved;certificates := certs;completion_certificates := complete;induction_certificates := recursive;checker_certificates := checkers;missing_contracts := missing)
    (fun () -> try f () with error when CErrors.noncritical error ->
      if !missing_contracts <> [] then fail "unresolved exact dictionary contract" else raise error)
let soundness_phase f =
  if not !active then f () else
  let priority = !S.priority_prover and extension = !S.extension_prover in
  S.priority_prover := (fun _ _ _ -> None); S.extension_prover := (fun _ _ _ -> None);
  Fun.protect ~finally:(fun () -> S.priority_prover := priority; S.extension_prover := extension) f

let prod env name domain f = mkProd (name,domain,f (push env name domain))
let nat env sigma = global env sigma "Coq.Init.Datatypes.nat"
let zero env sigma = global env sigma "Coq.Init.Datatypes.O"
let succ env sigma x = app (global env sigma "Coq.Init.Datatypes.S") [x]
(* Recover the output and predicate links before reducing the raw telescope. *)
let producer_support_requirement env sigma dictionary =
  let h,args = head sigma (typ env sigma dictionary) in
  if is_global sigma "QuickChick.Classes.GenSized" h || is_global sigma "QuickChick.Classes.Gen" h then
    match args with [a] -> Some (app (dp env sigma
      (if is_global sigma "QuickChick.Classes.Gen" h then "GenSupport" else "GenSizedSupport")) [a;dictionary]) | _ -> None
  else None
let raw_view ?(abstraction=prod) env sigma value callback =
  let rec drop n ty = if n = 0 then ty else match EConstr.kind !sigma ty with
    | Constr.Prod (_,_,body) -> drop (n-1) (Vars.subst1 (zero env sigma) body)
    | _ -> fail "raw family lacks its three explicit size arguments" in
  let finish inner count args output predicate =
    let domain = nat inner sigma in
    let family = mkLambda (anonymous,domain,mkLambda (anonymous,lift 1 domain,
      mkLambda (anonymous,lift 2 domain,
        app (lift (count+3) value) ([mkRel 3;mkRel 2;mkRel 1] @ List.map (lift 3) args)))) in
    callback inner count output predicate family in
  let rec inputs inner count args ty = match EConstr.kind !sigma ty with
    | Constr.Prod (name,domain,body) ->
        abstraction inner name domain (fun inner ->
          let arguments = List.map (lift 1) args @ [mkRel 1] in
          match producer_support_requirement inner sigma (mkRel 1) with
          | None -> inputs inner (count+1) arguments body
          | Some contract -> abstraction inner anonymous contract (fun inner ->
              inputs inner (count+2) (List.map (lift 1) arguments) (lift 1 body)))
    | Constr.LetIn (_,output,_,body) ->
        (match EConstr.kind !sigma (Vars.subst1 output body) with
        | Constr.LetIn (_,predicate,_,_) ->
          finish inner count args output predicate
        | _ -> fail "raw result has no exact predicate link")
    | _ ->
      let h,args' = head sigma ty in
      (match args' with [output] when is_global sigma "QuickChick.Generators.G" h ->
        finish inner count args output (mkLambda (anonymous,output,global inner sigma "Coq.Init.Logic.True"))
      | _ -> fail "raw family has no exact result link") in
  inputs env 0 [] (drop 3 (typ env sigma value))
let checker_family env sigma family =
  let rec result ty = match EConstr.kind !sigma (bz sigma ty) with
    | Constr.Prod (_,_,body) -> result body
    | _ -> let h,args = head sigma ty in
      is_global sigma "Coq.Init.Datatypes.option" h &&
      (match args with [a] -> is_global sigma "Coq.Init.Datatypes.bool" a | _ -> false) in
  result (typ env sigma family)
(* Plain provider workers are monotone under a relation between their actual
   dictionaries. No completeness at a fixed predecessor fuel is assumed. *)
let relational_monotone_target env sigma value =
  let rec drop n ty = if n=0 then ty else match EConstr.kind !sigma ty with
    | Constr.Prod (_,_,body) -> drop (n-1) (Vars.subst1 (zero env sigma) body)
    | _ -> raise Not_found in
  let rec parameters inner count left right ty =
    match EConstr.kind !sigma (bz sigma ty) with
    | Constr.Prod (na,domain,body) ->
      prod inner na domain (fun one ->
        let actual = mkRel 1 in
        match producer_support_requirement one sigma actual with
        | Some _ when Vars.noccurn !sigma 1 body ->
          let cls,args = head sigma (typ one sigma actual) in
          let a = match args with [a] -> a | _ -> raise Not_found in
          let relation = if is_global sigma "QuickChick.Classes.GenSized" cls then "GenSizedRelation" else "GenRelation" in
          prod one anonymous (typ one sigma actual) (fun two ->
            let requirement = app (dp two sigma relation) [lift 1 a;mkRel 2;mkRel 1] in
            prod two anonymous requirement (fun three ->
              parameters three (count+3) (List.map (lift 3) left @ [mkRel 3])
                (List.map (lift 3) right @ [mkRel 2]) (lift 2 body)))
        | Some contract -> prod one anonymous contract (fun two ->
            parameters two (count+2) (List.map (lift 2) left @ [mkRel 2])
              (List.map (lift 2) right @ [mkRel 2]) (lift 1 body))
        | None -> parameters one (count+1) (List.map (lift 1) left @ [actual])
            (List.map (lift 1) right @ [actual]) body)
    | _ ->
      let h,args = head sigma ty in
      let output = match args with [a] when is_global sigma "QuickChick.Generators.G" h -> a | _ -> raise Not_found in
      let rec sizes current n = if n=0 then
        let raw = lift (count+8) value in
        let a = lift 6 output in
        let source = app raw ([mkRel (count+8);mkRel 6;mkRel 4] @ List.map (lift 6) left) in
        let target = app raw ([mkRel (count+7);mkRel 5;mkRel 3] @ List.map (lift 6) right) in
        let goal = includes current sigma false a source target (mkRel 2) (mkRel 1) in
        let le x y = app (global current sigma "Coq.Init.Peano.le") [x;y] in
        let bounds = [le (mkRel (count+8)) (mkRel (count+7));le (mkRel 6) (mkRel 5);
          le (mkRel 4) (mkRel 3);le (mkRel 2) (mkRel 1)] in
        let rec assume current constraints goal = match constraints with
          | [] -> goal
          | bound::rest -> prod current anonymous bound (fun current ->
              assume current (List.map (lift 1) rest) (lift 1 goal)) in
        assume current bounds goal
      else prod current anonymous (nat current sigma) (fun current -> sizes current (n-1)) in
      sizes inner 6 in
  prod env anonymous (nat env sigma) (fun one ->
    prod one anonymous (nat one sigma) (fun two ->
      parameters two 0 [] [] (drop 3 (typ two sigma (lift 2 value)))))
let monotone_target env sigma value =
  let h,_ = head sigma value in
  let plain = match EConstr.kind !sigma h with Constr.Const (c,_) ->
    List.exists (Constant.CanOrd.equal c) !plain_families | _ -> false in
  if plain then relational_monotone_target env sigma value else
  let domain = nat env sigma in
  prod env anonymous domain (fun inner ->
    prod inner anonymous (lift 1 domain) (fun inner ->
      raw_view inner sigma (lift 2 value) (fun inner count output _ family ->
        let all = if checker_family inner sigma family then
          whd inner sigma (app (dp inner sigma "RawCheckMonotone") [family])
        else if (let h,_ = head sigma value in match EConstr.kind !sigma h with
          | Constr.Const (c,_) -> List.exists (Constant.CanOrd.equal c) !plain_families | _ -> false) then
          whd inner sigma (app (dp inner sigma "RawDataMonotone") [output;family])
        else match EConstr.kind !sigma (typ inner sigma (app (dp inner sigma "raw_monotone_of_includes") [output;family])) with
          | Constr.Prod (_,domain,_) -> domain | _ -> raise Not_found in
        let substitute value ty = match EConstr.kind !sigma ty with
          | Constr.Prod (_,_,body) -> Vars.subst1 value body | _ -> raise Not_found in
        substitute (mkRel (count+1)) (substitute (mkRel (count+2)) all))))
let rec conjunction env sigma = function
  | [x] -> x
  | xs -> let l,r = halves xs in app (global env sigma "Coq.Init.Logic.and")
      [conjunction env sigma l;conjunction env sigma r]
let rec project env sigma index goals proof = match goals with
  | [_] -> proof
  | xs -> let l,r = halves xs in let n = List.length l in
    let projection,rest,index = if index < n then "proj1",l,index else "proj2",r,index-n in
    project env sigma index rest (app (global env sigma ("Coq.Init.Logic." ^ projection))
      [conjunction env sigma l;conjunction env sigma r;proof])
let rec prove_all env sigma prover = function
  | [x] -> prover env sigma x
  | xs -> let l,r = halves xs in app (global env sigma "Coq.Init.Logic.conj")
      [conjunction env sigma l;conjunction env sigma r;prove_all env sigma prover l;prove_all env sigma prover r]
let fuel_cases env sigma target = match EConstr.kind !sigma target with
  | Constr.Prod (name,domain,body) ->
    let env = refresh_environment env in
    let motive = mkLambda (name,domain,body) in
    let base_target = Vars.subst1 (zero env sigma) body in
    let base = S.prove env sigma base_target in
    let rec owner inner target = match EConstr.kind !sigma (bz sigma target) with
      | Constr.Prod (na,ty,body) -> owner (push inner na ty) body
      | _ ->
        let h,args = head sigma (bz sigma target) in
        if not (is_global sigma "QuickChick.DerivedProofs.IncludesSome" h) then raise Not_found;
        (match args with [_;g;g';_;_] ->
          let h,args = head sigma g and h',args' = head sigma g' in
          let c = match native_raw_key inner sigma h,native_raw_key inner sigma h' with
            | Some c,Some c' when Constant.CanOrd.equal c c' -> c | _ -> raise Not_found in
          (match args,args' with f::_,f'::_ when
            is_global sigma "Coq.Init.Datatypes.O" (bz sigma f) &&
            is_global sigma "Coq.Init.Datatypes.O" (bz sigma f') -> () | _ -> raise Not_found);
          let _,rules,_ = S.rules_of c in
          if List.length rules < 8 then raise Not_found;
          c
        | _ -> raise Not_found) in
    let cached = if Environ.nb_rel env <> 0 then None else
      attempt sigma (fun () ->
        let constant = owner env base_target in
        let name = GenericLib.fresh_name "Monotone_zero" in
        let domain = nat env sigma in
        let target = mkProd (anonymous,domain,mkProd (anonymous,lift 1 domain,lift 2 base_target)) in
        let proof = mkLambda (anonymous,domain,mkLambda (anonymous,lift 1 domain,lift 2 base)) in
        ignore (declare env sigma name target proof);
        zero_certificates := (constant,Id.to_string name) :: !zero_certificates;
        Feedback.msg_notice (Pp.str ("[qc-monotonicity-zero] theorem=" ^ Id.to_string name));
        name) in
    let env = refresh_environment env in
    let base = match cached with Some name ->
      app (global env sigma (Id.to_string name)) [zero env sigma;zero env sigma] | None -> base in
    let step = lambda env sigma name domain (fun inner ->
      lambda inner sigma anonymous (bz sigma (app (lift 1 motive) [mkRel 1])) (fun inner ->
        S.prove inner sigma (bz sigma (app (lift 2 motive) [succ inner sigma (mkRel 2)])))) in
    app (global env sigma "Coq.Init.Datatypes.nat_ind") [motive;base;step]
  | _ -> fail "monotonicity expected an upper fuel binder"
(* Once both fuel cases compute the same program, reuse one opaque base
   monotonicity proof. The two nat eliminations only adapt their fuel bounds. *)
let rec specialize_base env sigma proof target =
  match EConstr.kind !sigma (bz sigma target) with
  | Constr.Prod (na,domain,body) ->
    let base_domain = match EConstr.kind !sigma (bz sigma (typ env sigma proof)) with
      | Constr.Prod (_,domain,_) -> domain | _ -> raise Not_found in
    lambda env sigma na domain (fun inner ->
      let argument = match attempt sigma (fun () -> unify inner sigma (lift 1 domain) (lift 1 base_domain);mkRel 1) with
        | Some argument -> argument | None -> S.prove inner sigma (lift 1 base_domain) in
      specialize_base inner sigma (proof_app inner sigma (lift 1 proof) [argument]) body)
  | _ -> unify env sigma (typ env sigma proof) target;proof
let rec independent_fuel_cases env sigma remaining base target =
  if remaining = 0 then specialize_base env sigma base target else
  match EConstr.kind !sigma target with
  | Constr.Prod (na,domain,body) ->
    let motive = mkLambda (na,domain,body) in
    let zero = independent_fuel_cases env sigma (remaining-1) base (Vars.subst1 (zero env sigma) body) in
    let step = lambda env sigma na domain (fun inner ->
      lambda inner sigma anonymous (bz sigma (app (lift 1 motive) [mkRel 1])) (fun inner ->
        independent_fuel_cases inner sigma (remaining-1) (lift 2 base)
          (bz sigma (app (lift 2 motive) [succ inner sigma (mkRel 2)])))) in
    app (global env sigma "Coq.Init.Datatypes.nat_ind") [motive;zero;step]
  | _ -> raise Not_found

let validate_schedules entries = if !active then
  List.iter (fun (name,sort,constrained,base,recursive,rules) ->
    Feedback.msg_notice (Pp.str (Printf.sprintf
      "[qc-level2-schedule] mode=%s base=%d recursive=%d" name base recursive));
    List.iter (fun (zero,constructor,negatives,steps) ->
      let rule = match constructor with None -> "<structural>" | Some name -> name in
      List.iter (fun source -> Feedback.msg_notice (Pp.str
        ("[qc-level2-negative] mode=" ^ name ^ " rule=" ^ rule ^ " exact_source=" ^ source))) negatives;
      if sort = GenericLib.D_Enum then
        fail ("unsupported Level 2 dependency: " ^ (if constrained then "D_Enum/MEOpt" else "D_Enum/ME") ^
          " mode=" ^ name ^ " constructor=" ^ rule ^ " step=" ^
          (match steps with [] -> "return" | step::_ -> step) ^
          "; an exact enum support/completeness/completed-search stability certificate is required");
      if sort = GenericLib.D_Gen && zero then fail ("zero-weight branch lacks an unconditional coverage proof: mode=" ^ name ^ " constructor=" ^ rule)) rules) entries
let validate_component entries = if !active then
  List.iter (fun (raw,_,sort,constrained,_,_) ->
    Feedback.msg_notice (Pp.str ("[qc-correctness-contract] raw=" ^ Id.to_string raw));
    if sort = GenericLib.D_Enum then
      fail ("unsupported Level 2 dependency: " ^ (if constrained then "D_Enum/MEOpt" else "D_Enum/ME") ^
        " raw=" ^ Id.to_string raw ^ " step=declared-enumerator; an exact enum support/completeness/completed-search stability certificate is required")) entries
let component entries = if !active then begin
  List.iter (fun (raw,_,sort,constrained,base,recursive) ->
    if sort = GenericLib.D_Gen && not constrained then begin
      let constant = match locate (Id.to_string raw) with GlobRef.ConstRef c -> c | _ -> raise Not_found in
      plain_families := constant :: !plain_families;
      let constructor = Option.map (fun name -> match locate name with GlobRef.ConstructRef c -> c | _ -> raise Not_found) in
      S.family_rules := (constant,List.map constructor base,List.map constructor (base @ recursive)) :: !S.family_rules
    end) entries;
  let entries = List.filter (fun (_,_,sort,constrained,_,_) -> sort = GenericLib.D_Gen || sort = GenericLib.D_Check && constrained) entries in
  if entries <> [] then begin
    let started = Sys.time () in
    let root,_,_,_,_,_ = List.hd entries in
    Feedback.msg_notice (Pp.str (Printf.sprintf "[qc-correctness-start] root=%s members=%d" (Id.to_string root) (List.length entries)));
    let env = Global.env () in let sigma = ref (Evd.from_env env) in
    let statement (raw,_,_,_,_,_) env sigma =
      let state,value = Evd.fresh_global env !sigma (locate (Id.to_string raw)) in sigma := state;
      let target = monotone_target env sigma value in
      ignore (typ env sigma target);
      match EConstr.kind !sigma target with
      | Constr.Prod (name,domain,body) -> mkLambda (name,domain,body)
      | _ -> fail "expected an explicit raw fuel binder" in
    let named = List.length entries > 1 && not (Compat.current_poly ()) in
    let family,members = if named then S.name_family sigma (List.map statement entries)
      else S.Member mkProp,[] in
    let statements = if named then S.family_members family
      else List.map (fun entry -> statement entry env sigma) entries in
    let entries = List.map2 (fun (raw,_,_,_,_,_) statement -> match locate (Id.to_string raw) with
      | GlobRef.ConstRef constant -> raw,constant,mkProd (EConstr.destLambda !sigma statement),statement
      | _ -> fail "expected a raw constant") entries statements in
    let env = Global.env () in
    let scoped inner proofs run =
      let saved = !induction_certificates in
      induction_certificates := List.map2 (fun (_,constant,_,_) proof ->
        constant,proof,mkRel 2,Environ.nb_rel inner) entries proofs @ saved;
      Fun.protect ~finally:(fun () -> induction_certificates := saved) run in
    let goals level fuel = List.map (fun (_,_,_,motive) -> bz sigma (app (lift level motive) [fuel])) entries in
    let domain = nat env sigma in
    let motive = if named then S.family_statement family
      else mkLambda (anonymous,domain,conjunction env sigma (goals 1 (mkRel 1))) in
    (* A program whose successor case still mentions the predecessor depends on
       its fuel. Only otherwise are the two cases compared: alternative lists
       that differ at the end are expensive to tell apart by conversion. *)
    let independent = match entries with [(_,constant,_,_)] ->
      Stdlib.Option.is_some (attempt sigma (fun () ->
        let state,raw = Evd.fresh_global env !sigma (GlobRef.ConstRef constant) in sigma := state;
        let inner = push env anonymous domain in
        let program fuel = Reductionops.nf_betaiotazeta inner !sigma
          (S.delta inner sigma (app (lift 1 raw) [fuel])) in
        let base = program (zero inner sigma) and step = program (succ inner sigma (mkRel 1)) in
        if not (Vars.noccurn !sigma 1 step) then raise Not_found;
        if not (EConstr.eq_constr !sigma base step) then unify inner sigma base step))
      | _ -> false in
    Feedback.msg_notice (Pp.str (Printf.sprintf "[qc-monotonicity-strategy] fuel_independent=%b" independent));
    zero_certificates := [];zero_hits := 0;zero_positive_skips := 0;zero_base_hits := 0;induction_fuel_skips := 0;base_injections := 0;
    let proof = if independent then
      let _,_,target,_ = List.hd entries in
      let rec zero_fuels n target = if n = 0 then target else match EConstr.kind !sigma target with
        | Constr.Prod (_,_,body) -> zero_fuels (n-1) (Vars.subst1 (zero env sigma) body)
        | _ -> raise Not_found in
      let base_target = zero_fuels 2 target in
      let base = S.prove env sigma base_target in
      let name = GenericLib.fresh_name "Monotone_base" in
      ignore (declare env sigma name base_target base);
      let env = Global.env () in
      let base = global env sigma (Id.to_string name) in
      independent_fuel_cases env sigma 2 base target
    else if named then S.family_induction "Monotone" fuel_cases scoped sigma family members
    else begin
      let base = prove_all env sigma fuel_cases (goals 0 (zero env sigma)) in
      let env = refresh_environment env in
      let step = lambda env sigma anonymous domain (fun inner ->
        lambda inner sigma anonymous (bz sigma (app (lift 1 motive) [mkRel 1])) (fun inner ->
          let targets = goals 2 (mkRel 2) in
          scoped inner (List.mapi (fun index _ -> project inner sigma index targets (mkRel 1)) entries)
            (fun () -> prove_all inner sigma fuel_cases (goals 2 (succ inner sigma (mkRel 2)))))) in
      app (global env sigma "Coq.Init.Datatypes.nat_ind") [motive;base;step]
    end in
    let target = mkProd (anonymous,domain,bz sigma (app (lift 1 motive) [mkRel 1])) in
    let group_name = GenericLib.fresh_name "Monotone_SCC" in
    let env = Global.env () in
    ignore (declare env sigma group_name target proof);
    List.iteri (fun index (raw,constant,target,_) ->
      let env = Global.env () in let sigma = ref (Evd.from_env env) in
      let group = global env sigma (Id.to_string group_name) in
      let domain = nat env sigma in
      let proof = lambda env sigma anonymous domain (fun inner ->
        if named then app (List.nth members index) [mkRel 1;app group [mkRel 1]]
        else project_sealed inner sigma index (List.length entries)
          (proof_app inner sigma (lift 1 group) [mkRel 1])) in
      let target = if named then target else typ env sigma proof in
      let name = GenericLib.fresh_name ("Monotone_" ^ Id.to_string raw) in
      let reference = declare env sigma name target proof in
      certificates := (constant,Libnames.string_of_qualid (Nametab.shortest_qualid_of_global Id.Set.empty reference)) :: !certificates) entries;
    Feedback.msg_notice (Pp.str (Printf.sprintf "[qc-monotonicity-cache] zero_hits=%d base_injections=%d positive_fuel_skips=%d induction_fuel_skips=%d base_program_hits=%d" !zero_hits !base_injections !zero_positive_skips !induction_fuel_skips !zero_base_hits));
    Feedback.msg_notice (Pp.str (Printf.sprintf "[qc-monotonicity-scc] members=%d cpu_seconds=%.6f" (List.length entries) (Sys.time () -. started)))
  end;
  !completeness_component entries
end
let tuple_value env sigma ty =
  let rec make ty =
    let h,args = head sigma (whd env sigma ty) in
    if is_global sigma "Coq.Init.Datatypes.unit" h then global env sigma "Coq.Init.Datatypes.tt"
    else if is_global sigma "Coq.Init.Datatypes.prod" h then match args with [a;b] ->
      app (global env sigma "Coq.Init.Datatypes.pair") [a;b;make a;make b]
    | _ -> assert false else fresh env sigma ty in make ty
(* A logical class-valued parameter is fixed by the source relation. Only
   additional computational dictionaries are independently quantified. *)
let logical_raw_argument sigma body =
  let rec find depth ty = match EConstr.kind !sigma ty with
    | Constr.Prod (_,_,body) -> find (depth+1) body
    | Constr.LetIn (_,output,_,body) ->
      (match EConstr.kind !sigma (Vars.subst1 output body) with
      | Constr.LetIn (_,predicate,_,_) -> not (Vars.noccurn !sigma (depth+1) predicate)
      | _ -> false)
    | _ -> false in
  find 0 body
let mapped_result env sigma raw relation =
  let rec consume inner count arguments ty = match EConstr.kind !sigma ty with
    | Constr.Prod (name,domain,body) ->
      if Compat.is_class_type inner !sigma domain && not (logical_raw_argument sigma body) then
        prod inner name domain (fun inner ->
          let arguments = List.map (lift 1) arguments @ [mkRel 1] in
          match producer_support_requirement inner sigma (mkRel 1) with
          | None -> consume inner (count+1) arguments body
          | Some contract -> prod inner anonymous contract (fun inner ->
              consume inner (count+2) (List.map (lift 1) arguments) (lift 1 body)))
      else
        let value = fresh inner sigma domain in
        let arguments = arguments @ [value] and body = Vars.subst1 value body in
        (match producer_support_requirement inner sigma value with
        | None -> consume inner count arguments body
        | Some contract -> prod inner anonymous contract (fun inner ->
            consume inner (count+1) (List.map (lift 1) arguments) (lift 1 body)))
    | Constr.LetIn (_,output,_,body) ->
      (match EConstr.kind !sigma (Vars.subst1 output body) with
      | Constr.LetIn (_,predicate,_,_) ->
        let out = tuple_value inner sigma output in
        unify inner sigma (bz sigma (app predicate [out])) (lift count relation);
        List.iter (fun argument -> ignore (closed inner sigma argument)) arguments;
        let domain = nat inner sigma in
        let family = mkLambda (anonymous,domain,mkLambda (anonymous,lift 1 domain,
          mkLambda (anonymous,lift 2 domain,
            app (lift (count+3) raw) ([mkRel 3;mkRel 2;mkRel 1] @ List.map (lift 3) arguments)))) in
        if checker_family inner sigma family then app (dp inner sigma "RawCheckEventually") [family]
        else app (dp inner sigma "RawEventually") [output;family;out]
      | _ -> fail "completion requires the exact raw predicate link")
    | _ -> fail "unsupported raw completion telescope" in
  let rec sizes n ty = if n = 0 then ty else match EConstr.kind !sigma ty with
    | Constr.Prod (_,_,body) -> sizes (n-1) (Vars.subst1 (zero env sigma) body)
    | _ -> fail "expected three raw size arguments" in
  consume env 0 [] (sizes 3 (typ env sigma raw))
let source_relation env sigma raw =
  let rec find ty = match EConstr.kind !sigma ty with
    | Constr.Prod (_,domain,body) -> let arg = fresh env sigma domain in find (Vars.subst1 arg body)
    | Constr.LetIn (_,output,_,body) ->
      (match EConstr.kind !sigma (Vars.subst1 output body) with
      | Constr.LetIn (_,predicate,_,_) ->
        let relation = bz sigma (app predicate [tuple_value env sigma output]) in
        let h,_ = head sigma relation in
        (match EConstr.kind !sigma h with Constr.Ind _ -> h | _ -> fail "completion predicate is not an inductive relation")
      | _ -> fail "missing predicate link")
    | _ -> fail "missing source predicate" in
  find (typ env sigma raw)
let source_target env sigma raw ind =
  let nparams = match EConstr.kind !sigma ind with Constr.Ind ((mind,_),_) ->
    (Environ.lookup_mind mind env).Declarations.mind_nparams | _ -> 0 in
  let rec telescope inner count arguments ty = match EConstr.kind !sigma (bz sigma ty) with
    | Constr.Prod (name,domain,body) ->
      (match EConstr.kind !sigma (whd inner sigma domain) with
      | Constr.Prod _ when count >= nparams ->
        let contract = app (global inner sigma "QuickChick.Decidability.Dec_Eq") [domain] in
        (match attempt sigma (fun () ->
          let state,proof = Typeclasses.resolve_one_typeclass inner !sigma contract in sigma := state;proof) with
        | Some _ -> ()
        | None -> fail ("UIP/Hedberg boundary: completeness inversion of a function-typed value index requires Dec_Eq: " ^ show inner sigma domain))
      | _ -> ());
      prod inner name domain (fun inner -> telescope inner (count+1)
        (List.map (lift 1) arguments @ [mkRel 1]) body)
    | _ ->
      let relation = app (lift count ind) arguments in
      let result = mapped_result inner sigma (lift count raw) relation in
      mkProd (anonymous,relation,lift 1 result) in
  telescope env 0 [] (typ env sigma ind)
let apply_completion env sigma goal =
  let _,args = head sigma goal in
  let rec source term = match EConstr.kind !sigma (bz sigma term) with
    | Constr.Lambda (_,_,body) -> source body
    | _ -> let h,_ = head sigma term in match EConstr.kind !sigma h with Constr.Const (c,_) -> Some c | _ -> None in
  let key = match args with [_;family;_] | [family] -> source family | _ -> None in
  let candidates = (match key with Some c -> completions_of c | None -> []) in
  let certificate = function
    | LocalProof (proof,scope) -> lift (Environ.nb_rel env - scope) proof
    | GlobalProof reference -> let state,proof = Evd.fresh_global env !sigma reference in sigma := state;proof in
  let source_evidence () =
    List.map (fun (evidence,scope) -> lift (Environ.nb_rel env - scope) evidence) !recursive_evidence in
  (* A recorded call outlives the attempt that made it, and with it the
     evars that the attempt solved. *)
  let record reference proof =
    let proof = Evarutil.nf_evar !sigma (closed env sigma proof) in
    (match reference,!branch_scope with
    | LocalProof _,Some scope when scope = Environ.nb_rel env ->
      if not (List.exists (EConstr.eq_constr !sigma proof) !branch_calls) then branch_calls := proof :: !branch_calls
    | _ -> ());
    proof in
  (* The goal may name the fields of a source premise differently. Call the
     induction hypothesis on the premise itself and transport its conclusion:
     the termination check then sees a plain constructor field instead of an
     equality match over the recursive relation. *)
  let transported reference =
    if is_global sigma "QuickChick.DerivedProofs.RawDataEventually" goal then raise Not_found;
    let evidence = source_evidence () in
    match List.find_map (fun premise -> attempt sigma (fun () ->
      let ty = typ env sigma premise in
      if not (ESorts.is_prop !sigma (Retyping.get_sort_of env !sigma ty)) then raise Not_found;
      (match EConstr.kind !sigma (fst (head sigma ty)) with
      | Constr.Ind _ when not (is_global sigma "Coq.Init.Logic.eq" ty) -> () | _ -> raise Not_found);
      let proof,arguments = instantiate env sigma (certificate reference) [] in
      let source = match List.rev arguments with source::_ -> source | [] -> raise Not_found in
      unify env sigma (S.known_type env sigma source) ty;
      unify env sigma source premise;
      if List.exists (Evarutil.has_undefined_evars !sigma) arguments then raise Not_found;
      let saved = !branch_calls in
      let call = record reference proof in
      match attempt sigma (fun () -> S.normalized_evidence env sigma goal (call::evidence)) with
      | Some proof -> proof
      | None -> branch_calls := saved;raise Not_found)) evidence with
    | Some proof -> proof | None -> raise Not_found in
  let rec select = function
    | [] -> None
    | (_,reference)::rest ->
      let direct ~transport () =
        (match reference,args with
        | LocalProof _,[output;_;witness] when is_global sigma "QuickChick.DerivedProofs.RawDataEventually" goal ->
          let smaller = List.find_map (fun (field,scope) -> attempt sigma (fun () ->
            let field = lift (Environ.nb_rel env - scope) field in
            unify env sigma (typ env sigma field) output;
            unify env sigma witness field;field)) !recursive_evidence in
          (match smaller with Some _ -> () | None -> raise Not_found)
        | _ -> ());
        let proof,arguments = instantiate env sigma (certificate reference) [] in
        unify env sigma (S.known_type env sigma proof) goal;
        (* Recursive completeness may consume only a source premise already
           in the constructor telescope, never invented relation evidence. *)
        List.iter (fun argument -> if Evarutil.has_undefined_evars !sigma argument then begin
          let domain = S.known_type env sigma argument in
          let data_value = if is_global sigma "QuickChick.DerivedProofs.RawDataEventually" goal then
            match args with [output;_;_] ->
              let h,_ = head sigma (whd env sigma domain) and h',_ = head sigma (whd env sigma output) in
              (match EConstr.kind !sigma h,EConstr.kind !sigma h' with
              | Constr.Ind (i,_),Constr.Ind (j,_) -> Ind.CanOrd.equal i j | _ -> false)
            | _ -> false else false in
          let eligible = match reference with
            | LocalProof _ when (ESorts.is_prop !sigma (Retyping.get_sort_of env !sigma domain) || data_value) &&
                not (Compat.is_class_type env !sigma domain) ->
              source_evidence ()
            | _ -> local_terms env in
          let found = List.find_map (fun evidence ->
            attempt sigma (fun () -> unify env sigma (typ env sigma evidence) domain;evidence)) eligible in
          (* Refining an input constructor also refines the types of source
             premises. Transport an existing eligible premise; never synthesize
             a new recursive relation witness here. *)
          let found = match found with Some _ -> found | None ->
            if transport && ESorts.is_prop !sigma (Retyping.get_sort_of env !sigma domain) &&
               not (Compat.is_class_type env !sigma domain)
            then attempt ~label:"level2-source-premise-transport" sigma
              (fun () -> S.normalized_evidence env sigma domain eligible)
            else None in
          match found with Some evidence -> unify env sigma argument evidence
          | None when Compat.is_class_type env !sigma domain ->
            S.assign env sigma argument (S.prove env sigma domain)
          | None -> raise Not_found
        end) (premise_order env sigma arguments);
        record reference proof in
      let label = "level2-completion-certificate" in
      let result = match reference with
        | GlobalProof _ -> attempt ~label sigma (direct ~transport:true)
        | LocalProof _ ->
          match attempt ~label sigma (direct ~transport:false) with
          | Some proof -> Some proof
          | None -> match attempt ~label:"level2-transported-call" sigma (fun () -> transported reference) with
            | Some proof -> Some proof
            | None -> attempt ~label sigma (direct ~transport:true) in
      match result with Some proof -> Some proof | None -> select rest in
  select candidates
let apply_eventual_raw env sigma name goal =
  let value,arguments = instantiate env sigma (dp env sigma name) [] in
  unify env sigma (S.known_type env sigma value) goal;
  List.iter (fun argument -> if Evarutil.has_undefined_evars !sigma argument then
    match apply_completion env sigma (S.known_type env sigma argument) with
    | Some proof -> S.assign env sigma argument proof | None -> raise Not_found) (premise_order env sigma arguments);
  closed env sigma value
let resolve_raw_family env sigma family =
  let inner = push env anonymous (nat env sigma) in
  let rec resolve depth body =
    if depth > 30 then raise Not_found;
    let body = bz sigma body in
    let h,args = head sigma body in
    let selected = match EConstr.kind !sigma h with
      | Constr.Const (c,_) -> S.find_sized c
      | _ -> None in
    match selected,args with
    | Some (_,raw),size::inputs when EConstr.eq_constr !sigma size (mkRel 1) ->
      if List.exists (fun input -> not (Vars.noccurn !sigma 1 input)) inputs then raise Not_found;
      let inputs = List.map (Vars.subst1 (zero env sigma)) inputs in
      let state,raw = Evd.fresh_global env !sigma (GlobRef.ConstRef raw) in sigma := state;
      let domain = nat env sigma in
      mkLambda (anonymous,domain,mkLambda (anonymous,lift 1 domain,mkLambda (anonymous,lift 2 domain,
        app (lift 3 raw) ([mkRel 3;mkRel 2;mkRel 1] @ List.map (lift 3) inputs))))
    | _ ->
      (* A raw call is never an ambient family; do not unfold its branches. *)
      (match EConstr.kind !sigma h with
      | Constr.Const (c,_) when S.is_raw_family c -> raise Not_found
      | _ -> ());
      let reduced = delta inner sigma body in
      if EConstr.eq_constr !sigma body reduced then raise Not_found;
      resolve (depth+1) reduced in
  resolve 0 (app (lift 1 family) [mkRel 1])
(* Path of every rule in the balanced selection tree of its raw family. *)
let selection_path ~base ~all index =
  let nb = List.length base and nr = List.length all - List.length base in
  let rec tree n i = if n <= 1 then [] else let left = n / 2 in
    if i < left then false :: tree left i else true :: tree (n-left) (i-left) in
  let group n i = if n = 1 then [false] else tree n i in
  if nb > 0 && nr > 0 then
    if index < nb then false :: group nb index else true :: group nr (index-nb)
  else group (List.length all) index
let source_branch_path env sigma family =
  match !S.current_rule with None -> None | Some expected ->
  let body = match EConstr.kind !sigma (bz sigma family) with
    | Constr.Lambda (_,_,body) -> (match EConstr.kind !sigma body with
      | Constr.Lambda (_,_,body) -> (match EConstr.kind !sigma body with
        | Constr.Lambda (_,_,body) -> body | _ -> raise Not_found) | _ -> raise Not_found)
    | _ -> raise Not_found in
  let h,_ = head sigma body in
  let constant = match EConstr.kind !sigma h with Constr.Const (c,_) -> c | _ -> raise Not_found in
  let _,base,all = S.rules_of constant in
  let index = (let rec find i = function [] -> None | Some c::_ when Construct.CanOrd.equal c expected -> Some i | _::rest -> find (i+1) rest in find 0 all) in
  let index = match index with Some i -> i | None -> raise Not_found in
  let path = selection_path ~base ~all index in
  Feedback.msg_notice (Pp.str (Printf.sprintf "[qc-selection-spine] leaves=%d depth=%d" (List.length all) (List.length path)));
  ignore env; Some path
(* Every rule of a family reaches its own branch through the same selection
   tree. Proving that route separately for every rule traverses all sibling
   branches each time, which is quadratic in the number of rules. State the
   route to each tree node once: support of the node's generator gives support
   of the raw family. A rule then only handles the generator of its branch. *)
let spine_threshold = 8
let declare_spine constant =
  let _,base,all = S.rules_of constant in
  if List.length all >= spine_threshold then begin
    let paths = List.mapi (fun index _ -> selection_path ~base ~all index) all in
    let abstraction env name domain f = mkLambda (name,domain,f (push env name domain)) in
    (* The node generator is stated over the family's inputs and one size. *)
    let publish path build =
      let env = Global.env () in let sigma = ref (Evd.from_env env) in
      let state,value = Evd.fresh_global env !sigma (GlobRef.ConstRef constant) in sigma := state;
      let node inner family =
        let sized = push inner anonymous (nat inner sigma) in
        let canonical body = refold_generator sized sigma (canonical_generator sized sigma body) in
        let size = mkRel 1 in
        let root = canonical (delta sized sigma (bz sigma (app (lift 1 family) [succ sized sigma size;size;size]))) in
        let rec descend body = function
          | [] -> body,None
          | right::rest ->
            let h,parts = head sigma body in
            if not (is_global sigma "QuickChick.DerivedProofs.backtrack_pair" h) then raise Not_found;
            (match parts with [_;wl;wr;gl;gr] ->
              let enter thunk = canonical (app thunk [global sized sigma "Coq.Init.Datatypes.tt"]) in
              let child = enter (if right then gr else gl) in
              (* Base and recursive rules are grouped under one more thunk. *)
              let child,thunk = match head sigma child with
                | h,[_;thunk] when is_global sigma "QuickChick.Generators.thunkGen" h ->
                  let inside = enter thunk in
                  if is_global sigma "QuickChick.DerivedProofs.backtrack_pair" (fst (head sigma inside))
                  then inside,Some thunk else child,None
                | _ -> child,None in
              if rest = [] then child,Some (right,wl,wr,gl,gr,thunk) else descend child rest
            | _ -> raise Not_found) in
        descend root path in
      let target = raw_view env sigma value (fun inner count output _ family ->
        let body,_ = node inner family in
        let source = mkLambda (anonymous,nat inner sigma,body) in
        prod inner anonymous output (fun inner ->
          prod inner anonymous (app (dp inner sigma "Eventually") [lift 1 output;lift 1 source;mkRel 1]) (fun inner ->
            app (dp inner sigma "RawEventually") [lift 2 output;lift 2 family;mkRel 2]))) in
      ignore (typ env sigma target);
      let proof = raw_view ~abstraction env sigma value (fun inner count output _ family ->
        let body,step = node inner family in
        let source = mkLambda (anonymous,nat inner sigma,body) in
        abstraction inner anonymous output (fun inner ->
          abstraction inner anonymous (app (dp inner sigma "Eventually") [lift 1 output;lift 1 source;mkRel 1]) (fun inner ->
            build inner sigma count (lift 2 output) (lift 2 family) step))) in
      let name = GenericLib.fresh_name ("Spine_" ^ Label.to_string (Constant.label constant)) in
      let reference = declare env sigma name target proof in
      Hashtbl.replace spine_lemmas (constant,path) reference in
    let weight_family inner sigma weight = mkLambda (anonymous,nat inner sigma,Vars.liftn 2 2 weight) in
    let rec build path paths =
      let published = attempt ~label:"level2-selection-spine" (ref Evd.empty) (fun () ->
        match path with
        | [] -> publish [] (fun inner sigma _ output family _ ->
            let monotone = S.prove inner sigma (app (dp inner sigma "RawMonotone") [output;family]) in
            proof_app inner sigma (dp inner sigma "raw_eventually_from_diagonal") [output;family;mkRel 2;monotone;mkRel 1])
        | _ ->
          let parent = Hashtbl.find spine_lemmas (constant,List.rev (List.tl (List.rev path))) in
          publish path (fun inner sigma count output _ step ->
            match step with None -> raise Not_found | Some (right,wl,wr,gl,gr,thunk) ->
            let part = weight_family inner sigma in
            let premise = match thunk with
              | None -> mkRel 1
              | Some thunk -> proof_app inner sigma (dp inner sigma "eventually_thunk")
                  [output;part thunk;mkRel 2;mkRel 1] in
            let positive = S.prove inner sigma (app (dp inner sigma "WeightPositive") [part (if right then wr else wl)]) in
            let evidence = proof_app inner sigma
              (dp inner sigma (if right then "eventually_backtrack_right" else "eventually_backtrack_left"))
              [output;part wl;part wr;part gl;part gr;mkRel 2;positive;premise] in
            let state,parent = Evd.fresh_global inner !sigma parent in sigma := state;
            let inputs = List.init count (fun i -> mkRel (count+2-i)) in
            proof_app inner sigma parent (inputs @ [mkRel 2;evidence]))) in
      match published with None -> () | Some () ->
        List.iter (fun right ->
          let below = List.filter_map (function step::rest when step = right -> Some rest | _ -> None) paths in
          if below <> [] then build (path @ [right]) below) [false;true] in
    build [] paths
  end
(* Longest prepared prefix of the current rule's route, with the rest of it. *)
let prepared_spine sigma family path =
  let rec result term = match EConstr.kind !sigma term with
    | Constr.Lambda (_,_,body) -> result body
    | _ -> let h,_ = head sigma term in
      (match EConstr.kind !sigma h with Constr.Const (c,_) -> Some c | _ -> None) in
  match path,result (bz sigma family) with
  | Some path,Some constant ->
    let rec longest prefix rest = match Hashtbl.find_opt spine_lemmas (constant,prefix) with
      | Some lemma -> Some (lemma,rest)
      | None -> (match List.rev prefix with [] -> None
          | last::before -> longest (List.rev before) (last::rest)) in
    longest path []
  | _ -> None
let exact_generator_eventual ?(data=false) env sigma goal a family x =
  let inner = push env anonymous (nat env sigma) in
  let body = refold_generator inner sigma (canonical_generator inner sigma (app (lift 1 family) [mkRel 1])) in
  let h,args = head sigma body in
  match native_raw_key inner sigma h,args with
  | Some constant,fuel::initial::size::inputs
      when completions_of constant <> [] ->
    if List.exists (fun input -> not (Vars.noccurn !sigma 1 input)) inputs then raise Not_found;
    let s = mkRel 1 in
    let child_size = app (global inner sigma "Coq.Init.Nat.sub") [s;succ inner sigma (zero inner sigma)] in
    let cases = [("eventually_raw_diagonal",[succ inner sigma s;s;s]);
      ("eventually_raw_child",[s;s;child_size])] in
    let lemma = if data then "data_eventually_raw_at" else
      let lemma = List.find_map (fun (name,expected) -> attempt sigma (fun () ->
        List.iter2 (unify inner sigma) [fuel;initial;size] expected;name)) cases in
      match lemma with Some name -> name | None -> raise Not_found in
    let state,raw = Evd.fresh_global env !sigma (GlobRef.ConstRef constant) in sigma := state;
    let inputs = List.map (Vars.subst1 (zero env sigma)) inputs in
    let domain = nat env sigma in
    let raw = mkLambda (anonymous,domain,mkLambda (anonymous,lift 1 domain,mkLambda (anonymous,lift 2 domain,
      app (lift 3 raw) ([mkRel 3;mkRel 2;mkRel 1] @ List.map (lift 3) inputs)))) in
    let target = app (dp env sigma (if data then "RawDataEventually" else "RawEventually")) [a;raw;x] in
    let evidence = match apply_completion env sigma target with Some proof -> proof | None -> raise Not_found in
    let proof = if data then
      let wrap term = mkLambda (anonymous,nat env sigma,term) in
      let f = wrap fuel and i = wrap initial and s = wrap size in
      let grows h = S.prove env sigma (app (dp env sigma "CoFinal") [h]) in
      proof_app env sigma (dp env sigma lemma) [a;raw;f;i;s;x;evidence;grows f;grows i;grows s]
    else proof_app env sigma (dp env sigma lemma) [a;raw;x;evidence] in
    unify env sigma (typ env sigma proof) goal;proof
  | _ -> raise Not_found
(* Public predicates may destructure an arbitrary product witness. Eliminate
   that witness together with its dependent source proof before applying the
   source-induction certificate; kernel conversion cannot invert pair eta. *)
let split_product_witness env sigma goal domain value =
  let rec select domain value =
    let h,args = head sigma (whd env sigma domain) in
    if not (is_global sigma "Coq.Init.Datatypes.prod" h) then raise Not_found;
    match EConstr.kind !sigma value,args with
    | (Constr.Rel _ | Constr.Var _),[_;_] -> value
    | _,[a;b] ->
      let h,parts = head sigma value in
      if not (is_global sigma "Coq.Init.Datatypes.pair" h) then raise Not_found;
      (match parts with [_;_;x;y] -> (try select a x with Not_found -> select b y) | _ -> raise Not_found)
    | _ -> raise Not_found in
  let scrutinee = select domain value in
  let depends ty values = List.exists (fun v -> Termops.count_occurrences !sigma v ty > 0) values in
  let dependent = List.fold_left (fun selected v ->
    if EConstr.eq_constr !sigma v scrutinee then selected else
    if depends (typ env sigma v) (scrutinee :: selected) then selected @ [v] else selected)
      [] (List.rev (local_terms env)) in
  let abstract v body = Termops.replace_term !sigma (lift 1 v) (mkRel 1) (lift 1 body) in
  let generalized = List.fold_right (fun v body -> mkProd (anonymous,typ env sigma v,abstract v body)) dependent goal in
  let predicate = mkLambda (anonymous,typ env sigma scrutinee,abstract scrutinee generalized) in
  let indt = Inductiveops.find_rectype env !sigma (typ env sigma scrutinee) in
  let family,_ = Inductiveops.dest_ind_type indt in
  let (ind,_),_ = Inductiveops.dest_ind_family family in
  let branches = Array.map (fun cs ->
    let rec fields inner count values ty = match EConstr.kind !sigma ty with
      | Constr.Prod (na,dom,body) -> lambda inner sigma na dom (fun inner ->
          fields inner (count+1) (List.map (lift 1) values @ [mkRel 1]) body)
      | _ ->
        let constructor = app (mkConstructU cs.Inductiveops.cs_cstr)
          (List.map (lift count) cs.Inductiveops.cs_params @ values) in
        S.prove inner sigma (app (lift count predicate) [constructor]) in
    fields env 0 [] (EConstr.it_mkProd_or_LetIn mkProp cs.Inductiveops.cs_args))
      (Inductiveops.get_constructors env family) in
  let ci = Inductiveops.make_case_info env ind Constr.RegularStyle in
  app (Inductiveops.make_case_or_project env !sigma indt ci (predicate,ERelevance.relevant) scrutinee branches) dependent

let apply_data_bind env sigma goal =
  let proof,args = instantiate env sigma (dp env sigma "data_eventually_bind") [] in
  unify env sigma (S.known_type env sigma proof) goal;
  let proofs,data = List.partition (fun arg -> ESorts.is_prop !sigma (Retyping.get_sort_of env !sigma (typ env sigma arg))) args in
  List.iter (fun arg -> if Evarutil.has_undefined_evars !sigma arg then
    S.assign env sigma arg (S.prove env sigma (typ env sigma arg))) (List.rev proofs @ data);
  closed env sigma proof
let source_frequency_index sigma family =
  let rec source t = match EConstr.kind !sigma t with Constr.Lambda (_,_,b) -> source b
    | _ -> let h,_ = head sigma t in match EConstr.kind !sigma h with Constr.Const (c,_) -> c | _ -> raise Not_found in
  let c = source family in
  let _,_,all = S.rules_of c in
  let expected = match !S.current_rule with Some c -> c | None -> raise Not_found in
  let rec index i = function [] -> raise Not_found
    | Some c::_ when Construct.CanOrd.equal c expected -> i
    | _::tail -> index (i+1) tail in index 0 all
let nested_eventual_certificates : (EConstr.t * int) list ref = ref []
let eligible_nested_value env sigma x =
  List.exists (fun (field,scope) ->
    EConstr.eq_constr !sigma x (lift (Environ.nb_rel env - scope) field)) !recursive_evidence
let nested_eventual_known env sigma goal x =
  if not (eligible_nested_value env sigma x) then None else
  List.find_map (fun (proof,scope) -> attempt sigma (fun () ->
    let value = app (lift (Environ.nb_rel env - scope) proof) [x] in
    unify env sigma (typ env sigma value) goal; value)) !nested_eventual_certificates
let nested_eventual_body ?(kind="DataEventually") env sigma a family x =
  if not (eligible_nested_value env sigma x) then raise Not_found;
  (match EConstr.kind !sigma x with Constr.Rel _ | Constr.Var _ -> () | _ -> raise Not_found);
  let indt = Inductiveops.find_rectype env !sigma a in
  let ind_family,_ = Inductiveops.dest_ind_type indt in
  let (ind,_),_ = Inductiveops.dest_ind_family ind_family in
  let block = Environ.lookup_mind (fst ind) env in
  if block.Declarations.mind_packets.(snd ind).Declarations.mind_nrealargs <> 0 then
    fail "nested provider completeness requires a datatype without value indices";
  let target = prod env anonymous a (fun inner ->
    app (dp inner sigma kind) [lift 1 a;lift 1 family;mkRel 1]) in
  let context = EConstr.rel_context env in
  let arguments = List.mapi (fun index declaration -> match declaration with
    | Context.Rel.Declaration.LocalAssum _ -> Some (mkRel (index+1))
    | Context.Rel.Declaration.LocalDef _ -> None) context |> List.filter_map Fun.id |> List.rev in
  let closed_target = EConstr.it_mkProd_or_LetIn target context in
  let name = GenericLib.fresh_name "complete_container" in
  let inner = EConstr.push_named (Context.Named.Declaration.LocalAssum
    (Context.make_annot name ERelevance.relevant,closed_target)) env in
  let excluded = !S.excluded_proof_hypotheses in
  let certificates = !nested_eventual_certificates and scope = !branch_scope in
  S.excluded_proof_hypotheses := Id.Set.add name excluded;
  nested_eventual_certificates := (app (mkVar name) arguments,Environ.nb_rel inner) :: certificates;
  branch_scope := None;
  let body = Fun.protect ~finally:(fun () ->
    S.excluded_proof_hypotheses := excluded; nested_eventual_certificates := certificates;
    branch_scope := scope) (fun () ->
    lambda inner sigma anonymous a (fun source_env ->
      let source = mkRel 1 in
      let source_indt = Inductiveops.find_rectype source_env !sigma (lift 1 a) in
      let source_family,_ = Inductiveops.dest_ind_type source_indt in
      let predicate = mkLambda (anonymous,lift 1 a,
        app (dp source_env sigma kind) [lift 2 a;lift 2 family;mkRel 1]) in
      let branches = Array.map (fun cs ->
        let rec fields field_env depth values ty = match EConstr.kind !sigma ty with
          | Constr.Prod (na,dom,body) -> lambda field_env sigma na dom (fun field_env ->
              fields field_env (depth+1) (List.map (lift 1) values @ [mkRel 1]) body)
          | Constr.LetIn (na,value,ty,body) ->
              let next = EConstr.push_rel (Context.Rel.Declaration.LocalDef (na,value,ty)) field_env in
              mkLetIn (na,value,ty,fields next (depth+1) (List.map (lift 1) values) body)
          | _ ->
            let ctor = app (mkConstructU cs.Inductiveops.cs_cstr)
              (List.map (lift depth) cs.Inductiveops.cs_params @ values) in
            let saved = !recursive_evidence and rule = !S.current_rule in
            S.current_rule := Some (fst cs.Inductiveops.cs_cstr);
            recursive_evidence := List.map (fun value -> value,Environ.nb_rel field_env) values;
            Fun.protect ~finally:(fun () -> recursive_evidence := saved; S.current_rule := rule) (fun () ->
              S.prove field_env sigma (bz sigma (app (lift depth predicate) [ctor]))) in
        fields source_env 0 [] (EConstr.it_mkProd_or_LetIn mkProp cs.Inductiveops.cs_args))
        (Inductiveops.get_constructors source_env source_family) in
      let ci = Inductiveops.make_case_info source_env ind Constr.RegularStyle in
      Inductiveops.make_case_or_project source_env !sigma source_indt ci
        (predicate,ERelevance.relevant) source branches)) in
  let used = ref false in
  let rec visit term =
    (match EConstr.kind !sigma term with Constr.Var id when Id.equal id name -> used := true | _ -> ());
    EConstr.iter !sigma visit term in
  visit body;
  let body = EConstr.it_mkLambda_or_LetIn body context in
  let proof = if !used then
    let body = EConstr.Vars.subst_vars !sigma [name] body in
    mkFix (([|List.length arguments|],0),
      ([|Context.make_annot (Name name) ERelevance.relevant|],[|closed_target|],[|body|]))
  else body in
  let proof = app proof (arguments @ [x]) in
  ignore (typ env sigma proof);
  (match scope with Some n when n = Environ.nb_rel env ->
    branch_calls := Evarutil.nf_evar !sigma proof :: !branch_calls | _ -> ());
  proof
let expanding_providers : (EConstr.t * int) list ref = ref []
let provider_family env sigma family =
  let rec body t = match EConstr.kind !sigma (bz sigma t) with
    | Constr.Lambda (_,_,b) -> body b | _ -> t in
  body family
let provider_generator_eventual_impl env sigma goal a family x =
  let inner = push env anonymous (nat env sigma) in
  let body = refold_generator inner sigma (canonical_generator inner sigma (app (lift 1 family) [mkRel 1])) in
  let h,args = head sigma body in
  let constant = match native_raw_key inner sigma h with Some c -> c | None -> raise Not_found in
  if not (List.exists (Constant.CanOrd.equal constant) !plain_families) then raise Not_found;
  match args with fuel::initial::size::inputs ->
    if not (List.exists (fun input -> not (Vars.noccurn !sigma 1 input)) inputs) then raise Not_found;
    List.iter (fun input -> if not (Vars.noccurn !sigma 1 input) && producer_support_requirement inner sigma input = None
      then raise Not_found) inputs;
    let raw = Vars.subst1 (zero env sigma) h in
    let n = nat env sigma in
    let lifted = mkLambda (anonymous,n,mkLambda (anonymous,lift 1 n,
      mkLambda (anonymous,lift 2 n,mkLambda (anonymous,lift 3 n,
        app (lift 4 raw) ([mkRel 3;mkRel 2;mkRel 1] @ List.map (lift 3) inputs))))) in
    let target = app (dp env sigma "ProviderEventually") [a;lifted;x] in
    let evidence = match nested_eventual_known env sigma target x with
      | Some proof -> proof
      | None ->
        if List.exists (fun (previous,scope) ->
          EConstr.eq_constr !sigma lifted (lift (Environ.nb_rel env - scope) previous)) !expanding_providers then raise Not_found;
        S.prove env sigma target in
    let sized term = mkLambda (anonymous,n,term) in
    let f = sized fuel and i = sized initial and s = sized size in
    let grows h = S.prove env sigma (app (dp env sigma "CoFinal") [h]) in
    let proof = proof_app env sigma (dp env sigma "provider_eventually_at")
      [a;lifted;f;i;s;x;evidence;grows f;grows i;grows s] in
    unify env sigma (typ env sigma proof) goal; proof
let () = provider_eventual_hook := (fun env sigma goal a family x ->
  attempt ~label:"level2-provider-family" sigma (fun () -> provider_generator_eventual_impl env sigma goal a family x))
let prove_cofinal env sigma goal family =
  let body = bz sigma (app (lift 1 family) [mkRel 1]) in
  if EConstr.eq_constr !sigma body (mkRel 1) then apply_lemma env sigma "cofinal_identity" goal else
  let h,args = head sigma body in
  let wrap body = mkLambda (anonymous,nat env sigma,body) in
  let recur body = S.prove env sigma (app (dp env sigma "CoFinal") [wrap body]) in
  if is_global sigma "Coq.Init.Datatypes.S" h then match args with [body] ->
    proof_app env sigma (dp env sigma "cofinal_succ") [wrap body;recur body] | _ -> raise Not_found
  else if is_global sigma "Coq.Init.Nat.sub" h || is_global sigma "Coq.Init.Nat.add" h then
    match args with [body;k] when Vars.noccurn !sigma 1 k ->
      let k = Vars.subst1 (zero env sigma) k in
      proof_app env sigma (dp env sigma (if is_global sigma "Coq.Init.Nat.sub" h then "cofinal_sub" else "cofinal_add"))
        [wrap body;k;recur body]
    | _ -> raise Not_found
  else raise Not_found
let eventual_profile_last = ref 0.
(* The component of [target] at which [continuation] returns its argument. *)
let returned_component env sigma continuation target =
  let rec components term = match head sigma term with
    | h,[_;_;left;right] when is_global sigma "Coq.Init.Datatypes.pair" h -> components left @ components right
    | _ -> [term] in
  let expected = components target in
  let rec search bound term =
    let h,args = head sigma term in
    let here = match args with
      | [_;value] when is_global sigma "QuickChick.Generators.returnGen" h ->
        (match head sigma value with
        | h,[_;payload] when is_global sigma "Coq.Init.Datatypes.Some" h ->
          let returned = components payload in
          if List.length returned <> List.length expected then None else
          List.find_map (fun (actual,wanted) -> match EConstr.kind !sigma actual with
            | Constr.Rel index when index = bound -> Some wanted | _ -> None) (List.combine returned expected)
        | _ -> None)
      | _ -> None in
    match here with Some _ -> here | None ->
      let found = ref None in
      EConstr.iter_with_binders !sigma (fun bound -> bound+1) (fun bound term ->
        if !found = None then found := search bound term) bound term;
      !found in
  match EConstr.kind !sigma (bz sigma continuation) with
  | Constr.Lambda (_,_,body) -> (match search 1 (bz sigma body) with Some value -> value | None -> raise Not_found)
  | _ -> raise Not_found
let prove_eventual env sigma goal =
  let now = Sys.time () in
  if Sys.getenv_opt "QC_SOUNDNESS_PROFILE" = Some "1" && now -. !eventual_profile_last > 5. then begin
    eventual_profile_last := now;
    let rendered = show env sigma goal in
    Feedback.msg_notice (Pp.str ("[qc-eventual-progress] context=" ^ string_of_int (Environ.nb_rel env) ^ " goal=" ^
      (if String.length rendered > 1800 then String.sub rendered 0 1800 else rendered)))
  end;
  let h,args = head sigma (Reductionops.whd_betaiotazeta env !sigma goal) in
  let call name = apply_lemma env sigma name goal in
  if is_global sigma "QuickChick.DerivedProofs.CoFinal" h then
    (match args with [family] -> Some (prove_cofinal env sigma goal family) | _ -> raise Not_found)
  else if is_global sigma "QuickChick.DerivedProofs.GenSizedRelation" h || is_global sigma "QuickChick.DerivedProofs.GenRelation" h then
    (match local_contract env sigma goal with Some proof -> Some proof | None ->
      let saved = !missing_contracts in
      let lemma = if is_global sigma "QuickChick.DerivedProofs.GenSizedRelation" h then "genSized_relation_support" else "gen_relation_support" in
      let known = attempt sigma (fun () -> apply_lemma env sigma lemma goal) in
      match known with Some proof -> Some proof | None ->
        missing_contracts := saved; Some (S.prove env sigma (whd env sigma goal)))
  else if is_global sigma "QuickChick.DerivedProofs.ProviderMonotone" h then
    Some (S.prove env sigma (whd env sigma goal))
  else if is_global sigma "QuickChick.DerivedProofs.ProviderEventually" h then
    (match args with [a;family;x] ->
      (match nested_eventual_known env sigma goal x with Some proof -> Some proof | None ->
        let nested = attempt ~label:"level2-provider-induction" sigma (fun () ->
          nested_eventual_body ~kind:"ProviderEventually" env sigma a family x) in
        match nested with Some proof -> Some proof | None ->
          let saved = !expanding_providers and index = !data_branch_index in
          expanding_providers := (family,Environ.nb_rel env) :: saved;
          data_branch_index := (try Some (source_frequency_index sigma family) with Not_found -> None);
          Fun.protect ~finally:(fun () -> expanding_providers := saved; data_branch_index := index)
            (fun () -> Some (call "provider_eventually_from_diagonal")))
    | _ -> raise Not_found)
  else   if is_global sigma "QuickChick.DerivedProofs.GenSizedSupport" h || is_global sigma "QuickChick.DerivedProofs.GenSupport" h then
    Some (exact_contract ~target:goal env sigma (if is_global sigma "QuickChick.DerivedProofs.GenSupport" h then "QuickChick.DerivedProofs.GenSupport" else "QuickChick.DerivedProofs.GenSizedSupport") args) else
  let checker_classes = ["DecOptSizeMonotonic";"DecOptCompletePos";"DecOptCompleteNeg"] in
  let checker = List.find_opt (fun name -> is_global sigma ("QuickChick.CheckerProofs." ^ name) h) checker_classes in
  match checker with Some name -> Some (exact_contract env sigma ("QuickChick.CheckerProofs." ^ name) args) | None ->
  if is_global sigma "QuickChick.DerivedProofs.FamilyCert" h then
    Some (apply_proof env sigma (dp env sigma "Build_FamilyCert") goal)
  else if is_global sigma "QuickChick.DerivedProofs.RawDataMonotone" h then
    Some (S.prove env sigma (whd env sigma goal))
  else if is_global sigma "QuickChick.DerivedProofs.RawDataEventually" h then
    (match apply_completion env sigma goal with Some proof -> Some proof | None ->
      let saved = !data_branch_index in
      data_branch_index := (match args with [_;family;_] -> (try Some (source_frequency_index sigma family) with Not_found -> None) | _ -> None);
      Fun.protect ~finally:(fun () -> data_branch_index := saved)
        (fun () -> Some (call "raw_data_eventually_from_diagonal")))
  else if is_global sigma "QuickChick.DerivedProofs.RawCheckEventually" h then
    (match apply_completion env sigma goal with Some proof -> Some proof
    | None -> Some (call "raw_check_from_diagonal"))
  else if is_global sigma "QuickChick.DerivedProofs.RawCheckMonotone" h then
    Some (S.prove env sigma (whd env sigma goal))
  else if is_global sigma "QuickChick.DerivedProofs.RawEventually" h then
    (match apply_completion env sigma goal with Some proof -> Some proof
    | None ->
      let saved = !branch_path in
      branch_path := (match args with [_;family;_] -> (try source_branch_path env sigma family with Not_found -> None) | _ -> None);
      Fun.protect ~finally:(fun () -> branch_path := saved) (fun () ->
        let prepared = match args with [_;family;_] ->
            Stdlib.Option.bind (prepared_spine sigma family !branch_path) (fun (lemma,rest) ->
              attempt sigma (fun () ->
                let state,lemma = Evd.fresh_global env !sigma lemma in sigma := state;
                let value,arguments = instantiate env sigma lemma [] in
                unify env sigma (S.known_type env sigma value) goal;
                value,arguments,rest))
          | _ -> None in
        match prepared with
        | None -> Some (call "raw_eventually_from_diagonal")
        | Some (value,arguments,rest) ->
          branch_path := Some rest;
          List.iter (fun argument -> if Evarutil.has_undefined_evars !sigma argument then
            S.assign env sigma argument (S.prove env sigma (S.known_type env sigma argument))) (premise_order env sigma arguments);
          Some (closed env sigma value)))
  else if is_global sigma "QuickChick.DerivedProofs.RawMonotone" h then
    Some (call "raw_monotone_of_includes")
  else if is_global sigma "QuickChick.DerivedProofs.Monotone" h then
    (match args with [a;family] ->
      let raw = resolve_raw_family env sigma family in
      let evidence = S.prove env sigma (app (dp env sigma "RawMonotone") [a;raw]) in
      Some (proof_app env sigma (dp env sigma "raw_monotone_diagonal") [a;raw;evidence])
    | _ -> raise Not_found)
  else if is_global sigma "QuickChick.DerivedProofs.WeightPositive" h then
    let lemmas = ["weight_positive_successor";"weight_positive_constant";"weight_positive_size";
      "weight_positive_sum_left";"weight_positive_sum_right"] in
    (match try_proofs env sigma (List.map (dp env sigma) lemmas) goal with
    | Some proof -> Some proof | None -> fail ("missing eventual positive branch coverage: " ^ show env sigma goal))
  else if is_global sigma "QuickChick.DerivedProofs.DataEventually" h then
    (match args with [a;family;x] ->
      let nested = nested_eventual_known env sigma goal x in
      begin match nested with Some proof -> Some proof | None ->
      let inner = push env anonymous (nat env sigma) in
      let body = refold_generator inner sigma (canonical_generator inner sigma (app (lift 1 family) [mkRel 1])) in
      let family_of body = mkLambda (anonymous,nat env sigma,body) in
      let normalized = family_of body in
      if not (EConstr.eq_constr !sigma family normalized) then
        Some (S.prove env sigma (app (dp env sigma "DataEventually") [a;normalized;x]))
      else
      let eta = attempt sigma (fun () ->
        let source = eta_source inner sigma body in
        let source_family = family_of source in
        let evidence = S.prove env sigma (app (dp env sigma "DataEventually") [a;source_family;x]) in
        let proof = proof_app env sigma (dp env sigma "data_eventually_lift_generator") [a;source_family;x;evidence] in
        unify env sigma (typ env sigma proof) goal;proof) in
      (match eta with Some proof -> Some proof | None ->
      let ph,ps = head sigma body in
      let nested = if List.exists (fun name -> is_global sigma name ph)
        ["QuickChick.Producer.listOf";"QuickChick.Generators.bindGen";"QuickChick.Generators.freq_"]
        then attempt ~label:"level2-nested-container" sigma (fun () -> nested_eventual_body env sigma a family x)
        else None in
      match nested with Some proof -> Some proof | None ->
      if is_global sigma "QuickChick.Producer.listOf" ph then
        (match try_proofs env sigma
          [dp env sigma "data_eventually_list_nil";dp env sigma "data_eventually_list_cons"] goal with
        | Some proof -> Some proof | None -> fail "nested list family lacks structural element support")
      else if is_global sigma "QuickChick.Classes.arbitrarySized" ph then
        (match ps with [_;dictionary;size] ->
          if Vars.noccurn !sigma 1 dictionary then begin
            let dictionary = Vars.subst1 (zero env sigma) dictionary in
            let evidence = exact_contract env sigma "QuickChick.DerivedProofs.GenSizedSupport" [a;dictionary] in
            let size = family_of size in
            let growth = S.prove env sigma (app (dp env sigma "CoFinal") [size]) in
            Some (proof_app env sigma (dp env sigma "data_eventually_genSized_at") [a;dictionary;size;x;evidence;growth])
          end else
            let reduced = canonical_generator inner sigma (delta inner sigma body) in
            if EConstr.eq_constr !sigma body reduced then fail "non-progressing recursive dictionary family";
            Some (S.prove env sigma (app (dp env sigma "DataEventually") [a;family_of reduced;x]))
        | _ -> raise Not_found)
      else if is_global sigma "QuickChick.Generators.returnGen" ph then
        (match ps with [_;v] when Vars.noccurn !sigma 1 v ->
          let v = Vars.subst1 (zero env sigma) v in
          let equality = S.prove env sigma (eq env sigma a v x) in
          Some (proof_app env sigma (dp env sigma "data_eventually_return_eq") [a;v;x;equality])
        | _ -> raise Not_found)
      else if is_global sigma "QuickChick.Generators.thunkGen" ph then Some (call "data_eventually_thunk")
      else if is_global sigma "QuickChick.Generators.bindGen" ph then Some (apply_data_bind env sigma goal)
      else if is_global sigma "QuickChick.Generators.freq_" ph then
        (match ps with [_;default;list] ->
          let rec branches i list = match frequency_list inner sigma list with None -> []
            | Some (w,g,tail) -> (i,w,g) :: branches (i+1) tail in
          let choices = branches 0 list in
          let choices = match !data_branch_index with None -> choices | Some i -> List.filter (fun (j,_,_) -> i = j) choices in
          let proof = List.find_map (fun (i,w,g) -> attempt ~label:"level2-data-frequency" sigma (fun () ->
            let member = mkLambda (anonymous,nat env sigma,frequency_member inner sigma i list) in
            let positive = S.prove env sigma (app (dp env sigma "WeightPositive") [family_of w]) in
            let saved = !data_branch_index in data_branch_index := None;
            let evidence = Fun.protect ~finally:(fun () -> data_branch_index := saved)
              (fun () -> S.prove env sigma (app (dp env sigma "DataEventually") [a;family_of g;x])) in
            proof_app env sigma (dp env sigma "data_eventually_frequency")
              [a;family_of default;family_of list;family_of w;family_of g;x;member;positive;evidence])) choices in
          (match proof with Some p -> Some p | None -> fail ("plain-G source branch lacks eventual support: " ^ show env sigma goal))
        | _ -> raise Not_found)
      else
        let known = attempt ~label:"level2-data-raw" sigma (fun () -> exact_generator_eventual ~data:true env sigma goal a family x) in
        (match known with Some proof -> Some proof | None ->
          (match !provider_eventual_hook env sigma goal a family x with Some proof -> Some proof | None ->
            let reduced = canonical_generator inner sigma (delta inner sigma body) in
            if EConstr.eq_constr !sigma body reduced then
              fail ("missing exact data-generator completeness contract: " ^ show env sigma goal);
            Some (S.prove env sigma (app (dp env sigma "DataEventually") [a;family_of reduced;x])))))
      end
    | _ -> raise Not_found)
  else if is_global sigma "QuickChick.DerivedProofs.Eventually" h then
    (match args with [a;family;x] ->
      let product = attempt sigma (fun () -> split_product_witness env sigma goal a x) in
      (match product with Some proof -> Some proof | None ->
      let inner = push env anonymous (nat env sigma) in
      let body = refold_generator inner sigma (canonical_generator inner sigma (app (lift 1 family) [mkRel 1])) in
      let ph,parts = head sigma body in
      let family_of body = mkLambda (anonymous,nat env sigma,body) in
      let child body = S.prove env sigma (app (dp env sigma "Eventually") [a;family_of body;x]) in
      let eta = attempt sigma (fun () ->
        let source = eta_source inner sigma body in
        let evidence = child source in
        let proof = proof_app env sigma (dp env sigma "eventually_lift_generator") [a;family_of source;x;evidence] in
        unify env sigma (typ env sigma proof) goal;proof) in
      match eta with Some proof -> Some proof | None ->
      if is_global sigma "QuickChick.Generators.returnGen" ph then
        (match parts with [_;value] ->
          let _,values = head sigma value in
          (match values with [_;payload] when is_global sigma "Coq.Init.Datatypes.Some" value && Vars.noccurn !sigma 1 payload ->
            let payload = Vars.subst1 (zero env sigma) payload in
            let equality = S.prove env sigma (eq env sigma a payload x) in
            Some (proof_app env sigma (dp env sigma "eventually_return_eq") [a;payload;x;equality])
          | _ when Vars.noccurn !sigma 1 value ->
            let value = Vars.subst1 (zero env sigma) value in
            let some = app (global env sigma "Coq.Init.Datatypes.Some") [a;x] in
            let option_a = app (global env sigma "Coq.Init.Datatypes.option") [a] in
            let equality = S.prove env sigma (eq env sigma option_a value some) in
            Some (proof_app env sigma (dp env sigma "eventually_return_option") [a;value;x;equality])
          | _ -> fail ("branch cannot return the requested witness: " ^ show env sigma goal))
        | _ -> raise Not_found)
      else if is_global sigma "QuickChick.Generators.thunkGen" ph then
        (match parts with [_;thunk] ->
          let evidence = child (app thunk [global inner sigma "Coq.Init.Datatypes.tt"]) in
          Some (proof_app env sigma (dp env sigma "eventually_thunk") [a;family_of thunk;x;evidence])
        | _ -> raise Not_found)
      else
      (* Raw data has no source premise that names it. When the continuation
         returns the drawn value, the requested output already contains it. *)
      let drawn = if not (is_global sigma "QuickChick.Generators.bindGen" ph) then None else
        attempt ~label:"level2-returned-data" sigma (fun () -> match parts with
          | [data;_;generator;continuation] ->
            let witness = returned_component inner sigma continuation (lift 1 x) in
            if not (Vars.noccurn !sigma 1 witness) then raise Not_found;
            let witness = Vars.subst1 (zero env sigma) witness in
            let data = Vars.subst1 (zero env sigma) data in
            let generated = S.prove env sigma (app (dp env sigma "DataEventually") [data;family_of generator;witness]) in
            let evidence = child (bz sigma (app continuation [lift 1 witness])) in
            let proof = proof_app env sigma (dp env sigma "eventually_bind_data")
              [data;a;family_of generator;family_of continuation;witness;x;generated;evidence] in
            unify env sigma (typ env sigma proof) goal;proof
          | _ -> raise Not_found) in
      match drawn with Some proof -> Some proof | None ->
      if is_global sigma "QuickChick.DerivedProofs.backtrack_pair" ph then
        (match parts with [_;wl;wr;gl;gr] ->
          let candidates = match !branch_path with Some (right::rest) -> branch_path := Some rest;[right] | _ -> [false;true] in
          let result = List.find_map (fun right -> attempt ~label:"level2-eventual-branch" sigma (fun () ->
            let weight,branch,lemma = if right then wr,gr,"eventually_backtrack_right" else wl,gl,"eventually_backtrack_left" in
            let positive = S.prove env sigma (app (dp env sigma "WeightPositive") [family_of weight]) in
            let evidence = child (app branch [global inner sigma "Coq.Init.Datatypes.tt"]) in
            proof_app env sigma (dp env sigma lemma)
              [a;family_of wl;family_of wr;family_of gl;family_of gr;x;positive;evidence])) candidates in
          (match result with Some proof -> Some proof | None -> fail ("selected branch has no eventual support: " ^ show env sigma goal))
        | _ -> raise Not_found)
      else
      let guarded = attempt ~label:"level2-eventual-guard" sigma (fun () ->
        let check,continuation = generator_guard inner sigma body in
        let prefix = S.prove env sigma (app (dp env sigma "CheckEventually") [family_of check]) in
        let evidence = child continuation in
        let proof = proof_app env sigma (dp env sigma "eventually_check_guard")
          [a;family_of check;family_of continuation;x;prefix;evidence] in
        unify env sigma (typ env sigma proof) goal;proof) in
      (match guarded with Some proof -> Some proof | None ->
      (* Once the fields of an input are known, a computed condition on it may
         already evaluate. Conversion decides it; the equation in the context
         can still mention the input before its fields were exposed. *)
      let evaluated = attempt ~label:"level2-evaluated-case" sigma (fun () ->
        match EConstr.kind !sigma ph with
        | Constr.Case (ci,u,parameters,predicate,iv,scrutinee,branches) ->
          let value = whd inner sigma scrutinee in
          let vh,_ = head sigma value in
          (match EConstr.kind !sigma vh with Constr.Construct _ -> () | _ -> raise Not_found);
          let reduced = bz sigma (app (mkCase (ci,u,parameters,predicate,iv,value,branches)) parts) in
          if EConstr.eq_constr !sigma body reduced then raise Not_found;
          child reduced
        | _ -> raise Not_found) in
      match evaluated with Some proof -> Some proof | None ->
      let lemmas =
        if is_global sigma "QuickChick.Generators.returnGen" ph then ["eventually_ret"]
        else if is_global sigma "QuickChick.Generators.thunkGen" ph then ["eventually_thunk"]
        else if is_global sigma "QuickChick.Generators.bindGenOpt" ph then ["eventually_bindGenOpt"]
        else if is_global sigma "QuickChick.Generators.bindGen" ph then ["eventually_bind_data"]
        else if is_global sigma "QuickChick.DerivedProofs.backtrack_pair" ph then
          (match !branch_path with
          | Some (right::rest) -> branch_path := Some rest;
            [if right then "eventually_backtrack_right" else "eventually_backtrack_left"]
          | _ -> ["eventually_backtrack_left";"eventually_backtrack_right"])
        else [] in
      let direct = attempt ~label:"level2-generator-call" sigma (fun () -> exact_generator_eventual env sigma goal a family x) in
      let exact = match direct with Some proof -> Some proof | None -> attempt sigma (fun () ->
        let raw = resolve_raw_family env sigma family in
        let target = app (dp env sigma "RawEventually") [a;raw;x] in
        let evidence = match apply_completion env sigma target with Some proof -> proof | None -> raise Not_found in
        proof_app env sigma (dp env sigma "eventually_raw_diagonal") [a;raw;x;evidence]) in
      let known = match exact with Some proof -> Some proof | None ->
        attempt sigma (fun () -> rewrite_known env sigma goal (local_terms env)) in
      (match known with Some proof -> Some proof | None ->
       match try_proofs env sigma (List.map (dp env sigma) lemmas) goal with Some proof -> Some proof | None ->
        let reduced = canonical_generator inner sigma (delta inner sigma body) in
        if not (EConstr.eq_constr !sigma body reduced) then
          Some (S.prove env sigma (app (dp env sigma "Eventually")
            [a;mkLambda (anonymous,nat env sigma,reduced);x]))
        else
          (match attempt sigma (fun () -> rewrite_known env sigma goal (local_terms env)) with
          | Some proof -> Some proof
          | None -> fail ("no eventual support rule for the exact branch: " ^ show env sigma goal)))))
    | _ -> raise Not_found)
  else None
let eventual_depth = ref 0
let eventual_progress = S.fresh_progress ()
let () = eventual_prover := (fun env sigma goal ->
  incr eventual_depth;
  Fun.protect ~finally:(fun () -> decr eventual_depth) (fun () ->
    S.guard_progress eventual_progress ~limit:128 ~depth:(!eventual_depth-1) sigma (fun () -> [goal])
      (fun () -> "non-progressing completeness obligation: " ^ show env sigma goal)
      (fun () -> prove_eventual env sigma goal)))
let seal_branch before env sigma goal proof calls =
  let calls = List.rev calls in
  let facts = List.map (fun call -> GenericLib.fresh_name "complete_fact",typ env sigma call,call) calls in
  let body = List.fold_left (fun body (id,_,call) -> Termops.replace_term !sigma call (mkVar id) body) proof facts in
  let unsealed = ref false in
  let rec inspect value =
    (match EConstr.kind !sigma value with Constr.Var id when Id.Set.mem id !S.excluded_proof_hypotheses -> unsealed := true | _ -> ());
    EConstr.iter !sigma inspect value in
  inspect body;
  if !unsealed then fail "a recursive completeness call escaped its constructor-field certificate scope";
  let count = List.length facts in
  let body = EConstr.Vars.subst_vars !sigma (List.rev (List.map (fun (id,_,_) -> id) facts)) (lift count body) in
  let facts = List.mapi (fun index (id,ty,call) -> id,lift index ty,call) facts in
  let body = List.fold_right (fun (id,ty,_) body -> mkLambda (Context.make_annot (Name id) ERelevance.relevant,ty,body)) facts body in
  let target = List.fold_right (fun (id,ty,_) target -> mkProd (Context.make_annot (Name id) ERelevance.relevant,ty,target)) facts (lift count goal) in
  let context = EConstr.rel_context env in
  let body = EConstr.it_mkLambda_or_LetIn body context and target = EConstr.it_mkProd_or_LetIn target context in
  let name = GenericLib.fresh_name "Complete_branch" in
  let reference = declare (Global.env ()) sigma name target body in
  let env = refresh_environment env in
  (* Preserve every synthesis substitution, while making published levels
     rigid and collapsing solved local universes between constructor proofs. *)
  let levels state = Univ.ContextSet.levels (Evd.universe_context_set state) in
  (* Only the recursive calls leave the branch. Unless they mention a universe
     or an evar of its proof, the rest of the family resumes from the state
     before the branch; its final check recovers the constraints they need. *)
  let calls = List.map (Evarutil.nf_evar !sigma) calls in
  let local = Univ.Level.Set.diff (levels !sigma) (levels before) in
  let escapes call = Evarutil.has_undefined_evars !sigma call ||
    let _,used = EConstr.universes_of_constr !sigma call in
    not (Univ.Level.Set.is_empty (Univ.Level.Set.inter used local)) in
  if not (Evarutil.has_undefined_evars before goal || List.exists escapes calls) then sigma := before;
  let before = Univ.Level.Set.cardinal (levels !sigma) in
  measure "universe_refresh" (fun () ->
    let globals = Environ.universes env in
    let state = Evd.update_sigma_univs globals !sigma in
    let state = Evd.set_universe_context state (UState.demote_global_univs
      (UGraph.domain globals,Univ.Constraints.empty) (Evd.ustate state)) in
    sigma := Evd.minimize_universes state);
  if S.profile_phases () then Feedback.msg_notice (Pp.str (Printf.sprintf
    "[qc-completeness-universes] theorem=%s before=%d after=%d" (Id.to_string name) before
    (Univ.Level.Set.cardinal (Univ.ContextSet.levels (Evd.universe_context_set !sigma)))));
  let state,value = Evd.fresh_global env !sigma reference in sigma := state;
  let arguments = List.mapi (fun index declaration -> match declaration with
    | Context.Rel.Declaration.LocalAssum _ -> Some (mkRel (index+1))
    | Context.Rel.Declaration.LocalDef _ -> None) context |> List.filter_map Fun.id |> List.rev in
  let proof = proof_app env sigma value (arguments @ calls) in
  unify env sigma (typ env sigma proof) goal;
  Feedback.msg_notice (Pp.str (Printf.sprintf "[qc-completeness-branch] theorem=%s recursive_facts=%d" (Id.to_string name) count));
  proof
let rec prove_source_branch env sigma goal = match EConstr.kind !sigma goal with
  | Constr.Prod (name,domain,body) -> lambda env sigma name domain (fun inner -> prove_source_branch inner sigma body)
  | _ ->
    (* Two premises may read the same computed value into different fields, and
       a computed value may evaluate to the constructor that a premise names.
       The executable mentions one of the equal fields, so record the equations
       before its calls are matched with the source premises. *)
    let fields = S.constructor_field_equalities env sigma (S.local_terms env) in
    assume_fields env sigma goal (List.map (fun (_,target,evidence) -> target,evidence) fields)
and assume_fields env sigma goal = function
  | (target,evidence)::rest ->
    let nested = List.map (fun (_,target,evidence) -> target,evidence)
      (S.field_equalities env sigma (S.context_equations env sigma [evidence])) in
    if is_global sigma "Coq.Init.Logic.False" target then
      app (global env sigma "Coq.Init.Logic.False_rect") [goal;evidence]
    else if nested <> [] then assume_fields env sigma goal (nested @ rest)
    else if List.exists (fun local -> EConstr.eq_constr !sigma (typ env sigma local) target) (S.local_terms env)
    then assume_fields env sigma goal rest
    else
      let body = lambda env sigma anonymous target (fun inner ->
        assume_fields inner sigma (lift 1 goal)
          (List.map (fun (target,evidence) -> lift 1 target,lift 1 evidence) rest)) in
      app body [evidence]
  | [] ->
    let saved_scope = !branch_scope and saved_calls = !branch_calls and before = !sigma in
    branch_scope := Some (Environ.nb_rel env);branch_calls := [];
    let proof,calls = Fun.protect ~finally:(fun () -> branch_scope := saved_scope;branch_calls := saved_calls)
      (fun () -> let proof = S.prove env sigma goal in proof,!branch_calls) in
    seal_branch before env sigma goal proof calls
let source_body env sigma raw structural target =
  let env = refresh_environment env in
  let rec telescope inner count ty = match EConstr.kind !sigma (bz sigma ty) with
    | Constr.Prod (name,domain,body) ->
      if count < structural then
        lambda inner sigma name domain (fun inner -> telescope inner (count+1) body)
      else
      lambda inner sigma name domain (fun proof_env ->
        let source = mkRel 1 in
        let indt = Inductiveops.find_rectype proof_env !sigma (typ proof_env sigma source) in
        let family,_ = Inductiveops.dest_ind_type indt in
        let (ind,u),params = Inductiveops.dest_ind_family family in
        let raw = lift (count+1) raw in
        let signature = Inductiveops.make_arity_signature proof_env !sigma true family in
        let parameter_count = List.length params in
        let rec motive inner depth fields ty = match EConstr.kind !sigma ty with
          | Constr.Prod (na,dom,body) ->
            lambda inner sigma na dom (fun inner -> motive inner (depth+1)
              (List.map (lift 1) fields @ [mkRel 1]) body)
          | Constr.LetIn (na,value,domain,body) ->
            let inner' = EConstr.push_rel (Context.Rel.Declaration.LocalDef (na,value,domain)) inner in
            mkLetIn (na,value,domain,motive inner' (depth+1) (List.map (lift 1) fields) body)
          | _ ->
            let indices = List.filteri (fun i _ -> i < List.length fields - 1) fields in
            let relation = app (mkIndU (ind,u)) (List.map (lift depth) params @ indices) in
            mapped_result inner sigma (lift depth raw) relation in
        let motive = motive proof_env 0 [] (EConstr.it_mkProd_or_LetIn mkProp signature) in
        let constructors = Inductiveops.get_constructors proof_env family in
        let branches = Array.map (fun cs ->
          let rec fields inner depth values ty = match EConstr.kind !sigma ty with
            | Constr.Prod (na,dom,body) ->
              lambda inner sigma na (S.fold_literals !sigma dom) (fun inner -> fields inner (depth+1)
                (List.map (lift 1) values @ [mkRel 1]) body)
            | Constr.LetIn (na,value,domain,body) ->
              let inner' = EConstr.push_rel (Context.Rel.Declaration.LocalDef (na,value,domain)) inner in
              mkLetIn (na,value,domain,fields inner' (depth+1) (List.map (lift 1) values) body)
            | _ ->
              let constructor = app (mkConstructU cs.Inductiveops.cs_cstr)
                (List.map (lift depth) cs.Inductiveops.cs_params @ values) in
              let relation = S.fold_literals !sigma (typ inner sigma constructor) in
              let goal = mapped_result inner sigma (lift depth raw) relation in
              let saved = !S.current_rule and previous = !recursive_evidence in
              S.current_rule := Some (fst cs.Inductiveops.cs_cstr);
              recursive_evidence := List.map (fun value -> value,Environ.nb_rel inner) values;
              Fun.protect ~finally:(fun () -> S.current_rule := saved;recursive_evidence := previous)
                (fun () -> prove_source_branch inner sigma goal) in
          fields (refresh_environment proof_env) 0 [] (EConstr.it_mkProd_or_LetIn mkProp cs.Inductiveops.cs_args)) constructors in
        ignore parameter_count;
        let ci = Inductiveops.make_case_info proof_env ind Constr.RegularStyle in
        Inductiveops.make_case_or_project (refresh_environment proof_env) !sigma indt ci
          (motive,ERelevance.relevant) source branches)
    | _ -> fail "source completeness expected an inductive proof argument" in
  telescope env 0 target
let plain_target env sigma raw =
  raw_view env sigma raw (fun inner _ output _ family ->
    mkProd (anonymous,output,app (dp inner sigma "RawDataEventually")
      [lift 1 output;lift 1 family;mkRel 1]))
let plain_body env sigma structural target =
  let rec telescope inner count target = match EConstr.kind !sigma target with
    | Constr.Prod (na,domain,body) when count < structural ->
      lambda inner sigma na domain (fun inner -> telescope inner (count+1) body)
    | Constr.Prod (na,domain,body) ->
      lambda inner sigma na domain (fun proof_env ->
        let source = mkRel 1 in
        let indt = Inductiveops.find_rectype proof_env !sigma (typ proof_env sigma source) in
        let family,_ = Inductiveops.dest_ind_type indt in
        let (ind,_),_ = Inductiveops.dest_ind_family family in
        let block = Environ.lookup_mind (fst ind) proof_env in
        if block.Declarations.mind_packets.(snd ind).Declarations.mind_nrealargs <> 0 then
          fail "plain-G completeness for a datatype with nonuniform value indices requires an explicit exact support contract";
        let abstract = Termops.replace_term !sigma (mkRel 2) (mkRel 1) (lift 1 body) in
        let predicate = mkLambda (anonymous,typ proof_env sigma source,abstract) in
        let branches = Array.map (fun cs ->
          let rec fields env depth values ty = match EConstr.kind !sigma ty with
            | Constr.Prod (na,dom,body) -> lambda env sigma na dom (fun env ->
              fields env (depth+1) (List.map (lift 1) values @ [mkRel 1]) body)
            | Constr.LetIn (na,value,ty,body) ->
              let inner = EConstr.push_rel (Context.Rel.Declaration.LocalDef (na,value,ty)) env in
              mkLetIn (na,value,ty,fields inner (depth+1) (List.map (lift 1) values) body)
            | _ ->
              let ctor = app (mkConstructU cs.Inductiveops.cs_cstr)
                (List.map (lift depth) cs.Inductiveops.cs_params @ values) in
              let saved = !S.current_rule and previous = !recursive_evidence in
              S.current_rule := Some (fst cs.Inductiveops.cs_cstr);
              recursive_evidence := List.map (fun v -> v,Environ.nb_rel env) values;
              Fun.protect ~finally:(fun () -> S.current_rule := saved;recursive_evidence := previous)
                (fun () -> prove_source_branch env sigma (app (lift depth predicate) [ctor])) in
          fields (refresh_environment proof_env) 0 [] (EConstr.it_mkProd_or_LetIn mkProp cs.Inductiveops.cs_args))
            (Inductiveops.get_constructors proof_env family) in
        let ci = Inductiveops.make_case_info proof_env ind Constr.RegularStyle in
        Inductiveops.make_case_or_project (refresh_environment proof_env) !sigma indt ci
          (predicate,ERelevance.relevant) source branches)
    | _ -> fail "plain-G completeness expected a structural datatype value" in
  telescope (refresh_environment env) 0 target
let emit_completeness_inner entries =
  List.iter (fun (raw,_,sort,constrained,_,_) -> if sort = GenericLib.D_Gen && constrained then
    match locate (Id.to_string raw) with
    | GlobRef.ConstRef constant -> declare_spine constant
    | _ -> ()) entries;
  let env = Global.env () in let sigma = ref (Evd.from_env env) in
  let modes = List.map (fun (raw,_,_,_,_,_) ->
    let state,value = Evd.fresh_global env !sigma (locate (Id.to_string raw)) in sigma := state;
    let plain = (match EConstr.kind !sigma value with Constr.Const (c,_) -> List.exists (Constant.CanOrd.equal c) !plain_families | _ -> false) in
    let rec arity n ty = match EConstr.kind !sigma (bz sigma ty) with
      | Constr.Prod (_,_,body) -> arity (n+1) body | _ -> n in
    let target,structural = if plain then
      let target = plain_target env sigma value in target,arity 0 target - 1
    else let ind = source_relation env sigma value in source_target env sigma value ind,arity 0 (typ env sigma ind) in
    ignore (typ env sigma target);
    raw,value,target,structural) entries in
  let names = List.map (fun _ -> GenericLib.fresh_name "complete_relation") modes in
  let fix_env = List.fold_left2 (fun inner name (_,_,target,_) ->
    EConstr.push_named (Context.Named.Declaration.LocalAssum
      (Context.make_annot name ERelevance.relevant,target)) inner) env names modes in
  let saved = !completion_certificates and excluded = !S.excluded_proof_hypotheses in
  S.excluded_proof_hypotheses := List.fold_left (fun ids id -> Id.Set.add id ids) excluded names;
  completion_certificates := List.map2 (fun name (_,raw,_,_) ->
    let constant = match EConstr.kind !sigma raw with Constr.Const (c,_) -> c | _ -> assert false in
    constant,LocalProof (mkVar name,Environ.nb_rel fix_env)) names modes @ saved;
  let bodies = Fun.protect ~finally:(fun () -> completion_certificates := saved;S.excluded_proof_hypotheses := excluded) (fun () ->
    List.map (fun (_,raw,target,structural) ->
      let plain = match EConstr.kind !sigma raw with Constr.Const (c,_) -> List.exists (Constant.CanOrd.equal c) !plain_families | _ -> false in
      if plain then plain_body fix_env sigma structural target else source_body fix_env sigma raw structural target) modes) in
  let recursive = List.exists (fun body ->
    let found = ref false in
    let rec inspect term =
      (match EConstr.kind !sigma term with
      | Constr.Var id when List.exists (Id.equal id) names -> found := true
      | _ -> ());
      if not !found then EConstr.iter !sigma inspect term in
    inspect body; !found) bodies in
  let direct_bodies = bodies in
  let bodies = List.map (EConstr.Vars.subst_vars !sigma (List.rev names)) bodies in
  let names_array = Array.of_list (List.map (fun id -> Context.make_annot (Name id) ERelevance.relevant) names) in
  let types_array = Array.of_list (List.map (fun (_,_,target,_) -> target) modes) in
  let bodies_array = Array.of_list bodies in
  let structural = Array.of_list (List.map (fun (_,_,_,n) -> n) modes) in
  List.iteri (fun index (raw,value,target,_) ->
    (* Primitive records are BiFinite and cannot be a Fix's structural type.
       A certificate without recursive calls is already an ordinary function. *)
    let proof = if recursive then mkFix ((structural,index),(names_array,types_array,bodies_array))
      else List.nth direct_bodies index in
    let env = Global.env () in
    let name = GenericLib.fresh_name ("Complete_" ^ Id.to_string raw) in
    (* Every member declares the same mutual block with another entry point.
       One elaboration collects the universe constraints of all of them. *)
    if recursive && index = 0 then sigma := Typing.check env !sigma proof target;
    let reference = declare ~elaborate:(not recursive) env sigma name target proof in
    let constant = match EConstr.kind !sigma value with Constr.Const (c,_) -> c | _ -> assert false in
    completion_certificates := (constant,GlobalProof reference) :: !completion_certificates) modes
let emit_checker_contracts entries =
  List.iter (fun (raw,_,sort,_,_,_) -> if sort = GenericLib.D_Check then
    List.iter (fun (class_name,lemma,prefix) ->
      let env = Global.env () in let sigma = ref (Evd.from_env env) in
      let state,value = Evd.fresh_global env !sigma (locate (Id.to_string raw)) in sigma := state;
      let abstraction env name domain f = lambda env sigma name domain f in
      let proof = raw_view ~abstraction env sigma value (fun inner _ _ predicate family ->
        let proposition = bz sigma (app predicate [global inner sigma "Coq.Init.Datatypes.tt"]) in
        let fn = app (dp inner sigma lemma) [proposition;family] in
        let premise = match EConstr.kind !sigma (typ inner sigma fn) with
          | Constr.Prod (_,domain,_) -> domain | _ -> raise Not_found in
        proof_app inner sigma fn [S.prove inner sigma premise]) in
      let target = typ env sigma proof in
      let name = GenericLib.fresh_name (prefix ^ Id.to_string raw) in
      let reference = declare env sigma name target proof in
      let constant = match locate (Id.to_string raw) with GlobRef.ConstRef c -> c | _ -> assert false in
      checker_certificates := (constant,class_name,Libnames.string_of_qualid
        (Nametab.shortest_qualid_of_global Id.Set.empty reference)) :: !checker_certificates)
      ["DecOptSizeMonotonic","raw_check_mono_dictionary","MonotonicCheck_";
       "DecOptCompletePos","raw_check_complete_dictionary","CompletePos_"]) entries
let emit_completeness entries = if entries <> [] then begin
  let started = Sys.time () in
  let root,_,_,_,_,_ = List.hd entries in
  Feedback.msg_notice (Pp.str (Printf.sprintf "[qc-completeness-start] root=%s members=%d" (Id.to_string root) (List.length entries)));
  emit_completeness_inner entries;
  emit_checker_contracts entries;
  Feedback.msg_notice (Pp.str (Printf.sprintf "[qc-completeness-scc] members=%d cpu_seconds=%.6f" (List.length entries) (Sys.time () -. started)))
end
let () = completeness_component := emit_completeness
(* The data dictionaries generated between SCCs are executable records.
   Register their exact support contract while their raw certificates are in
   scope, so generic providers (for example list) can consume those records. *)
let data_instance reference = if !active then begin
  let env = Global.env () in let sigma = ref (Evd.from_env env) in
  let state,value = Evd.fresh_global env !sigma reference in sigma := state;
  let rec target inner value ty = match EConstr.kind !sigma (bz sigma ty) with
    | Constr.Prod (name,domain,body) ->
        prod inner name domain (fun inner ->
          let value = app (lift 1 value) [mkRel 1] in
          match producer_support_requirement inner sigma (mkRel 1) with
          | None -> target inner value body
          | Some contract -> prod inner anonymous contract (fun inner ->
              target inner (lift 1 value) (lift 1 body)))
    | _ ->
        let h,args = head sigma ty in
        match args with [a] when is_global sigma "QuickChick.Classes.GenSized" h ->
          app (dp inner sigma "GenSizedSupport") [a;value]
        | _ -> fail "native data support expects GenSized" in
  let target = target env value (typ env sigma value) in
  let rec build inner target = match EConstr.kind !sigma (bz sigma target) with
    | Constr.Prod (na,domain,body) ->
        mkLambda (na,domain,build (push inner na domain) body)
    | _ ->
        let _,args = head sigma target in
        match args with [a;dictionary] ->
          let method_ = app (global inner sigma "QuickChick.Classes.arbitrarySized") [a;dictionary] in
          let family = mkLambda (anonymous,nat inner sigma,app (lift 1 method_) [mkRel 1]) in
          let raw = resolve_raw_family inner sigma family in
          let rec body term = match EConstr.kind !sigma (bz sigma term) with
            | Constr.Lambda (_,_,term) -> body term | _ -> term in
          let raw_head,_ = head sigma (body raw) in
          (match native_raw_key inner sigma raw_head with
          | Some c when List.exists (Constant.CanOrd.equal c) !plain_families -> ()
          | _ -> fail "data dictionary does not select a certified native raw family");
          let monotone = S.prove inner sigma (app (dp inner sigma "RawDataMonotone") [a;raw]) in
          let complete_target = prod inner anonymous a (fun inner ->
            app (dp inner sigma "RawDataEventually") [lift 1 a;lift 1 raw;mkRel 1]) in
          let complete = S.prove inner sigma complete_target in
          let proof = proof_app inner sigma (dp inner sigma "genSized_support_raw_diagonal")
            [a;raw;monotone;complete] in
          unify inner sigma (typ inner sigma proof) target;
          proof
        | _ -> fail "native data support target is not an exact dictionary contract" in
  let proof = build env target in
  let root = Libnames.qualid_basename (Nametab.shortest_qualid_of_global Id.Set.empty reference) in
  let name = GenericLib.fresh_name ("Support_" ^ Id.to_string root) in
  let proof_reference = declare env sigma name target proof in
  Compat.existing_instance Hints.Local proof_reference
    (Some {Typeclasses.hint_priority=Some 42;hint_pattern=None});
  Feedback.msg_notice (Pp.str ("[qc-data-support] theorem=" ^ Id.to_string name))
end

let public reference = if !active then begin
  if profiling_only () then fail "profiling-only mode: Monotonicity/Completeness checked; no public certificate; entire command rolled back";
  let env = Global.env () in let sigma = ref (Evd.from_env env) in
  let state,value = Evd.fresh_global env !sigma reference in sigma := state;
  let rec target inner depth value ty = match EConstr.kind !sigma (bz sigma ty) with
    | Constr.Prod (name,domain,body) ->
      prod inner name domain (fun inner ->
        let value = app (lift 1 value) [mkRel 1] in
        match producer_support_requirement inner sigma (mkRel 1) with
        | None -> target inner (depth+1) value body
        | Some contract -> prod inner anonymous contract (fun inner ->
            target inner (depth+2) (lift 1 value) (lift 1 body)))
    | _ ->
      let _,args = head sigma (bz sigma ty) in
      match args with [a;p] ->
        let method_ = global inner sigma "QuickChick.DependentClasses.arbitrarySizeST" in
        let family = mkLambda (anonymous,nat inner sigma,
          app (lift 1 method_) [lift 1 a;lift 1 p;lift 1 value;mkRel 1]) in
        app (dp inner sigma "FamilyCert") [a;p;family]
      | _ -> fail "Correctness expects GenSizedSuchThat" in
  let target = target env 0 value (typ env sigma value) in
  let proof = S.prove env sigma target in
  let root = Libnames.qualid_basename (Nametab.shortest_qualid_of_global Id.Set.empty reference) in
  let name = GenericLib.fresh_name ("Correct_" ^ Id.to_string root) in
  let reference = declare env sigma name target proof in
  Feedback.msg_notice (Pp.str ("[qc-correctness-public] theorem=" ^ Id.to_string name));
  let env = Global.env () in
  let state,value = Evd.fresh_global env (Evd.from_env env) reference in
  sigma := state;
  let certificate = value in
  let rec bridge_type inner certificate target = match EConstr.kind !sigma (bz sigma target) with
    | Constr.Prod (na,domain,body) ->
      mkProd (na,domain,bridge_type (push inner na domain) (app (lift 1 certificate) [mkRel 1]) body)
    | _ ->
      let _,args = head sigma target in
      match args with [a;p;g] ->
        let fn = app (dp inner sigma "correctSizedST_of_family_cert") [a;p;g] in
        (match EConstr.kind !sigma (typ inner sigma fn) with
        | Constr.Prod (_,_,result) -> Vars.subst1 certificate result
        | _ -> raise Not_found)
      | _ -> raise Not_found in
  let applicable = attempt ~label:"correct-sized-bridge-universe" sigma (fun () ->
    let target = bridge_type env certificate (typ env sigma certificate) in
    ignore (typ env sigma target);target) in
  (match applicable with None -> () | Some target ->
    let rec bridge inner certificate target = match EConstr.kind !sigma (bz sigma target) with
      | Constr.Prod (na,domain,body) ->
        mkLambda (na,domain,bridge (push inner na domain) (app (lift 1 certificate) [mkRel 1]) body)
      | _ ->
        let _,args = head sigma target in
        match args with [a;p;g] ->
          proof_app inner sigma (dp inner sigma "correctSizedST_of_family_cert") [a;p;g;certificate]
        | _ -> raise Not_found in
    let proof = bridge env certificate (typ env sigma certificate) in
    let bridge_name = GenericLib.fresh_name ("CorrectSizedST_" ^ Id.to_string root) in
    ignore (declare env sigma bridge_name target proof);
    Feedback.msg_notice (Pp.str ("[qc-correctness-bridge] theorem=" ^ Id.to_string bridge_name)));
  let assumptions = Assumptions.assumptions Library.indirect_accessor TransparentState.full reference
    (EConstr.to_constr state value) in
  Feedback.msg_notice (Printer.pr_assumptionset env state assumptions)
end
let canonical_check env sigma check =
  let check = bz sigma check in
  let h,args = head sigma check in
  let sized = match EConstr.kind !sigma h with
    | Constr.Const (c,_) -> S.find_sized c
    | _ -> None in
  match sized,args with
  | Some (_,raw),size::inputs ->
    let state,value = Evd.fresh_global env !sigma (GlobRef.ConstRef raw) in sigma := state;
    app value (succ env sigma size :: size :: size :: inputs)
  | _ -> check
let mono_check_inner env sigma check check' =
  let check = refold_generator env sigma (canonical_check env sigma check) and check' = refold_generator env sigma (canonical_check env sigma check') in
  let goal = app (dp env sigma "CheckIncludes") [check;check'] in
  let h,args = head sigma check and h',args' = head sigma check' in
  let matches c = match native_raw_key env sigma h,native_raw_key env sigma h' with
    | Some a,Some b -> Constant.CanOrd.equal a b && Constant.CanOrd.equal a c
    | _ -> false in
  let known = local_mono_candidates env sigma matches args @
    List.map (fun (_,name) -> false,global env sigma name)
      (match native_raw_key env sigma h with Some c when matches c -> certificates_of c | _ -> []) in
  let known = List.find_map (fun (local,proof) -> attempt ~label:"level2-raw-mono" sigma (fun () ->
    apply_mono_certificate env sigma true local proof args args' (zero env sigma) (zero env sigma) goal)) known in
  match known with Some proof -> proof | None ->
  let aligned = attempt sigma (fun () -> rewrite_known env sigma goal (local_terms env)) in
  match aligned with Some proof -> proof | None ->
  let direct = if is_global sigma "QuickChick.Decidability.decOpt" h && is_global sigma "QuickChick.Decidability.decOpt" h' then
    attempt sigma (fun () -> match args,args' with [p;d;s],[p';d';s'] ->
      unify env sigma p p';unify env sigma d d';
      let evidence = exact_contract env sigma "QuickChick.CheckerProofs.DecOptSizeMonotonic" [p;d] in
      let bound = S.prove env sigma (app (global env sigma "Coq.Init.Peano.le") [s;s']) in
      proof_app env sigma (dp env sigma "check_includes_decOpt") [p;d;evidence;s;s';bound]
    | _ -> raise Not_found) else None in
  match direct with Some proof -> proof | None ->
  let recursive c c' = S.prove env sigma (app (dp env sigma "CheckIncludes") [c;c']) in
  let call name args = proof_app env sigma (dp env sigma name) args in
  let list_parts list = let h,args = head sigma (bz sigma list) in
    if is_global sigma "Coq.Init.Datatypes.nil" h then None else
    match args with [_;f;tail] when is_global sigma "Coq.Init.Datatypes.cons" h -> Some (f,tail) | _ -> raise Not_found in
  if EConstr.eq_constr !sigma check check' then call "check_includes_refl" [check]
  else if is_global sigma "Coq.Init.Datatypes.None" check then call "check_includes_none" [check']
  else if is_global sigma "QuickChick.Decidability.checker_backtrack" h && is_global sigma "QuickChick.Decidability.checker_backtrack" h' then
    (match args,args' with [fs],[fs'] ->
      (match list_parts fs,list_parts fs' with
      | Some (f,tail),Some (f',tail') ->
        let unit = global env sigma "Coq.Init.Datatypes.tt" in
        let first = recursive (app f [unit]) (app f' [unit]) in
        let back tail = app (global env sigma "QuickChick.Decidability.checker_backtrack") [tail] in
        let rest = recursive (back tail) (back tail') in
        call "check_includes_backtrack_cons" [f;tail;f';tail';first;rest]
      | _ -> recursive (delta env sigma check) (delta env sigma check'))
    | _ -> raise Not_found)
  else if is_global sigma "QuickChick.Decidability.andBind" h && is_global sigma "QuickChick.Decidability.andBind" h' then
    (match args,args' with [c;k],[c';k'] -> call "check_includes_andBind" [c;c';k;k';recursive c c';recursive k k'] | _ -> raise Not_found)
  else if is_global sigma "QuickChick.Decidability.negbOpt" h && is_global sigma "QuickChick.Decidability.negbOpt" h' then
    (match args,args' with [c],[c'] -> call "check_includes_negb" [c;c';recursive c c'] | _ -> raise Not_found)
  else
    let reduced = delta env sigma check and reduced' = delta env sigma check' in
    if not (EConstr.eq_constr !sigma check reduced && EConstr.eq_constr !sigma check' reduced') then recursive reduced reduced'
    else S.split_case ~depth:0 env sigma goal
let checker_mono_depth = ref 0
let checker_mono_progress = S.fresh_progress ()
let mono_check env sigma check check' =
  incr checker_mono_depth;
  Fun.protect ~finally:(fun () -> decr checker_mono_depth) (fun () ->
    S.guard_progress checker_mono_progress ~limit:128 ~depth:(!checker_mono_depth-1) sigma (fun () -> [check;check'])
      (fun () -> "non-progressing checker monotonicity: " ^ show env sigma (app (dp env sigma "CheckIncludes") [check;check']))
      (fun () -> mono_check_inner env sigma check check'))
let exact_checker_eventual env sigma goal family =
  let inner = push env anonymous (nat env sigma) in
  let body = refold_generator inner sigma (canonical_check inner sigma (app (lift 1 family) [mkRel 1])) in
  let h,args = head sigma body in
  match EConstr.kind !sigma h,args with
  | Constr.Const (constant,_),fuel::initial::size::inputs
      when completions_of constant <> [] ->
    if List.exists (fun input -> not (Vars.noccurn !sigma 1 input)) inputs then raise Not_found;
    let s = mkRel 1 in
    let child_size = app (global inner sigma "Coq.Init.Nat.sub") [s;succ inner sigma (zero inner sigma)] in
    let cases = ["check_eventually_raw",[succ inner sigma s;s;s];
      "check_eventually_child",[s;s;child_size];
      "check_eventually_raw_succ",[succ inner sigma (succ inner sigma s);succ inner sigma s;succ inner sigma s]] in
    let lemma = List.find_map (fun (name,expected) ->
      attempt sigma (fun () -> List.iter2 (unify inner sigma) [fuel;initial;size] expected;name)) cases in
    let lemma = match lemma with Some name -> name | None -> raise Not_found in
    let raw = Vars.subst1 (zero env sigma) h in
    let inputs = List.map (Vars.subst1 (zero env sigma)) inputs in
    let domain = nat env sigma in
    let raw = mkLambda (anonymous,domain,mkLambda (anonymous,lift 1 domain,mkLambda (anonymous,lift 2 domain,
      app (lift 3 raw) ([mkRel 3;mkRel 2;mkRel 1] @ List.map (lift 3) inputs)))) in
    let target = app (dp env sigma "RawCheckEventually") [raw] in
    let evidence = match apply_completion env sigma target with Some proof -> proof | None -> raise Not_found in
    let proof = proof_app env sigma (dp env sigma lemma) [raw;evidence] in
    unify env sigma (typ env sigma proof) goal;proof
  | _ -> raise Not_found
let prove_checker_eventual env sigma goal family =
  let inner = push env anonymous (nat env sigma) in
  let body = bz sigma (app (lift 1 family) [mkRel 1]) in
  let h,_ = head sigma body in
  let exact = attempt ~label:"level2-checker-call" sigma (fun () -> exact_checker_eventual env sigma goal family) in
  let known = match exact with Some proof -> Some proof | None ->
    List.find_map (fun name -> attempt sigma (fun () -> apply_eventual_raw env sigma name goal))
      ["check_eventually_raw";"check_eventually_child";"check_eventually_raw_succ"] in
  match known with Some proof -> proof | None ->
  let lemmas = if is_global sigma "Coq.Init.Datatypes.Some" h then ["check_eventually_true"]
    else if is_global sigma "QuickChick.Decidability.checker_backtrack" h then
      ["check_eventually_backtrack_left";"check_eventually_backtrack_right"]
    else if is_global sigma "QuickChick.Decidability.andBind" h then ["check_eventually_andBind"]
    else if is_global sigma "QuickChick.Decidability.decOpt" h then ["check_eventually_decOpt"]
    else if is_global sigma "QuickChick.Decidability.negbOpt" h then ["check_eventually_negative"]
    else [] in
  match try_proofs env sigma (List.map (dp env sigma) lemmas) goal with Some proof -> proof | None ->
  let reduced = delta inner sigma body in
  if not (EConstr.eq_constr !sigma body reduced) then
    S.prove env sigma (app (dp env sigma "CheckEventually") [mkLambda (anonymous,nat env sigma,reduced)])
  else match attempt sigma (fun () -> rewrite_known env sigma goal (local_terms env)) with
    | Some proof -> proof | None -> fail ("missing positive checker/enumerator completeness contract at: " ^ show env sigma goal)
let checker_equality env sigma goal =
  let _,args = head sigma goal in
  match args with [domain;target;result] when is_global sigma "Coq.Init.Logic.eq" goal ->
    let _,types = head sigma domain in
    if not (is_global sigma "Coq.Init.Datatypes.option" domain &&
      match types with [b] -> is_global sigma "Coq.Init.Datatypes.bool" b | _ -> false) then raise Not_found;
    let truth = global env sigma "Coq.Init.Datatypes.true" in
    let boolean = global env sigma "Coq.Init.Datatypes.bool" in
    let some = app (global env sigma "Coq.Init.Datatypes.Some") [boolean] in
    unify env sigma result (app some [truth]);
    let found = List.find_map (fun evidence -> attempt sigma (fun () ->
      let ty = typ env sigma evidence in
      if not (is_global sigma "Coq.Init.Logic.eq" ty) then raise Not_found;
      let _,parts = head sigma ty in
      match parts with [old_domain;check;old_result] ->
        unify env sigma domain old_domain;
        let _,payloads = head sigma old_result in
        if not (is_global sigma "Coq.Init.Datatypes.Some" old_result) then raise Not_found;
        let value = match payloads with [_;value] -> value | _ -> raise Not_found in
        let same = S.prove env sigma (eq env sigma boolean value truth) in
        let mapped = app (global env sigma "Coq.Init.Logic.f_equal") [boolean;domain;some;value;truth;same] in
        let old_true = app (global env sigma "Coq.Init.Logic.eq_trans") [domain;check;old_result;app some [truth];evidence;mapped] in
        let mono = S.prove env sigma (app (dp env sigma "CheckIncludes") [check;target]) in
        let proof = app mono [truth;old_true] in
        unify env sigma (typ env sigma proof) goal;closed env sigma proof
      | _ -> raise Not_found)) (local_terms env) in
    (match found with Some proof -> proof | None -> raise Not_found)
  | _ -> raise Not_found
let () = check_prover := (fun env sigma goal ->
  let h,args = head sigma goal in
  if is_global sigma "QuickChick.DerivedProofs.CheckIncludes" h then
    match args with [c;c'] -> Some (mono_check env sigma c c') | _ -> raise Not_found
  else if is_global sigma "QuickChick.DerivedProofs.CheckEventually" h then
    match args with [family] -> Some (prove_checker_eventual env sigma goal family) | _ -> raise Not_found
  else if is_global sigma "QuickChick.DerivedProofs.CheckEventuallyFalse" h then
    Some (apply_lemma env sigma "check_eventually_decOpt_neg" goal)
  else if is_global sigma "Coq.Init.Logic.eq" h then
    attempt sigma (fun () -> checker_equality env sigma goal)
  else None)
