(* Level 1 certificates are command-local until the public transaction commits.
   Executable dictionaries are read from kernel terms, never reconstructed by
   their value type. No Ltac is invoked by this module. *)
open Names
open EConstr

let active = ref false
let emit_proofs = ref true
let certificates = ref []
let recursive_certificates = ref []
let sized_families = ref []
(* Families and certificates are only ever prepended, and scopes restore an
   earlier list. Index them by constant and extend the index from the nearest
   known tail: a whole-specification derivation publishes thousands of entries
   and looks one up at almost every proof step. *)
let constant_index key =
  let history = ref [[],Cmap.empty] in
  let recent = 8 in
  fun entries constant ->
    let rec build current =
      match List.find_opt (fun (known,_) -> known == current) !history with
      | Some (_,index) -> index
      | None -> match current with
        | [] -> Cmap.empty
        | entry::rest ->
          let index = build rest in
          let constant = key entry in
          let previous = (match Cmap.find_opt constant index with Some found -> found | None -> []) in
          Cmap.add constant (entry::previous) index in
    let index = build entries in
    (match !history with
    | (known,_)::_ when known == entries -> ()
    | _ -> history := (entries,index) :: List.filteri (fun i _ -> i < recent-1) !history);
    match Cmap.find_opt constant index with Some found -> found | None -> []
let first = function entry::_ -> Some entry | [] -> None
let family_rules = ref []
let rules_index = constant_index (fun (raw,_,_) -> raw)
let find_rules constant = rules_index !family_rules constant
let rules_of constant = match find_rules constant with entry::_ -> entry | [] -> raise Not_found
let remaining_rules = ref []
let current_rule : Names.constructor option ref = ref None
let used_equations = ref []
let excluded_proof_hypotheses = ref Id.Set.empty
let priority_prover = ref (fun _env _sigma _goal -> None)
let extension_prover = ref (fun _env _sigma _goal -> None)
let profile_calls = ref 0
let profile_last = ref 0.
(* Bounded aggregate timing: no goal printing or proof-state mutation. *)
let phase_measure = Sys.getenv_opt "QC_PROOF_PHASES" = Some "1"
let phase_metrics : (string, int * float) Hashtbl.t = Hashtbl.create 8
let phase_metrics_last = ref 0.
let measure label f =
  if not phase_measure then f () else
  let started = Sys.time () in
  Fun.protect ~finally:(fun () ->
    let count,total = match Hashtbl.find_opt phase_metrics label with
      | Some value -> value | None -> 0,0. in
    Hashtbl.replace phase_metrics label (count+1,total+.Sys.time()-.started)) f
let report_metrics () =
  if phase_measure && Sys.time () -. !phase_metrics_last >= 10. then begin
    phase_metrics_last := Sys.time ();
    let fields = Hashtbl.fold (fun label (count,total) rest ->
      Printf.sprintf "%s_calls=%d %s_cpu=%.6f" label count label total :: rest)
      phase_metrics [] |> List.sort String.compare in
    Feedback.msg_notice (Pp.str ("[qc-proof-cost] " ^ String.concat " " fields))
  end
let anonymous = Context.make_annot Anonymous ERelevance.relevant
let fail message = CErrors.user_err (Pp.str ("QuickChick Soundness: " ^ message))
let with_level enabled f =
  let previous = !active and saved = !certificates and recursive = !recursive_certificates and equations = !used_equations and families = !sized_families and rules = !family_rules and remaining = !remaining_rules and rule = !current_rule in
  active := enabled; certificates := []; used_equations := []; sized_families := []; family_rules := []; remaining_rules := []; current_rule := None;
  if phase_measure then (Hashtbl.clear phase_metrics; phase_metrics_last := Sys.time ());
  Fun.protect ~finally:(fun () -> active := previous; certificates := saved; recursive_certificates := recursive; used_equations := equations; sized_families := families; family_rules := rules; remaining_rules := remaining; current_rule := rule)
    (fun () -> if not enabled then f () else
      try f () with
      | Not_found -> fail "no structural proof rule for this kernel dependency"
      | Constr.DestKO -> fail "cannot synthesize a proof for this kernel form (Constr.DestKO)")

let app f args = if args = [] then f else mkApp (f, Array.of_list args)
let fixed_references : (string,GlobRef.t) Hashtbl.t = Hashtbl.create 97
let locate name =
  let name = if String.starts_with ~prefix:"Coq.Init." name then
    "Corelib.Init." ^ String.sub name 9 (String.length name - 9) else name in
  (* References of the fixed libraries never change within a process. *)
  let fixed = List.exists (fun prefix -> String.starts_with ~prefix name) ["QuickChick.";"Corelib.";"Coq."] in
  match if fixed then Hashtbl.find_opt fixed_references name else None with
  | Some reference -> reference
  | None ->
    let reference = Nametab.locate (Libnames.qualid_of_string name) in
    if fixed then Hashtbl.replace fixed_references name reference;
    reference
let global env sigma name =
  let next, value = Evd.fresh_global env !sigma
    (locate name) in
  sigma := next; value
let dp env sigma name = global env sigma ("QuickChick.DerivedProofs." ^ name)
let typ env sigma value = measure "type_of" (fun () ->
  let next, ty = Typing.type_of env !sigma value in sigma := next; ty)
(* The type of a term that is well typed by construction: an instantiated
   theorem, or one of its premises. No argument is checked again. *)
let known_type env sigma value =
  try Retyping.get_type_of ~lax:true env !sigma value with Retyping.RetypeError _ -> typ env sigma value
let whd env sigma = Reductionops.whd_all env !sigma
(* A specification can attach long constants, such as source locations, to
   every rule. Each occurrence costs several nodes per character in every
   goal and proof that mentions the program. Generated programs therefore
   refer to large ground constructor terms by name. The names are ordinary
   transparent definitions, so conversion still sees their values. *)
module LiteralTable = Hashtbl.Make (struct
  type t = Constr.t let equal = Constr.equal let hash = Constr.hash end)
let literal_size = 128
let literal_names : Constant.t LiteralTable.t = LiteralTable.create 127
let literal_values = ref Cmap_env.empty
let reset_literals () = LiteralTable.reset literal_names; literal_values := Cmap_env.empty
let literal_value sigma term = match EConstr.kind sigma term with
  | Constr.Const (c,_) -> Cmap_env.find_opt c !literal_values
  | _ -> None
let map_literals sigma select term =
  let rec ground size term = match EConstr.kind sigma term with
    | Constr.Construct (_,u) | Constr.Ind (_,u) when EInstance.is_empty u -> size+1
    | Constr.App (f,arguments) when EConstr.isConstruct sigma f || EConstr.isInd sigma f ->
      Array.fold_left ground (ground (size+1) f) arguments
    | _ -> raise_notrace Not_found in
  (* The proofs read results and their components structurally. *)
  let structural f = match EConstr.kind sigma f with
    | Constr.Construct ((ind,_),_) -> List.exists (fun name -> match locate name with
      | GlobRef.IndRef other -> Ind.CanOrd.equal ind other | _ -> false)
        ["Coq.Init.Datatypes.option";"Coq.Init.Datatypes.prod"]
    | _ -> false in
  let rec visit term =
    let literal = match EConstr.kind sigma term with
      | Constr.App (f,_) when EConstr.isConstruct sigma f && not (structural f) ->
        (match ground 0 term with
        | size when size >= literal_size -> select (EConstr.to_constr sigma term)
        | _ -> None
        | exception Not_found -> None)
      | _ -> None in
    match literal with
    | Some constant -> of_constr (Constr.mkConst constant)
    | None -> EConstr.map sigma visit term in
  visit term
let fold_literals sigma term =
  if LiteralTable.length literal_names = 0 then term
  else map_literals sigma (LiteralTable.find_opt literal_names) term
let share_literals ~declared env sigma term =
  map_literals sigma (fun value -> match LiteralTable.find_opt literal_names value with
    | Some constant -> Some constant
    | None ->
      let body = of_constr value in
      let name = GenericLib.fresh_name "qc_literal" in
      let info = Declare.Info.make ~poly:(Compat.current_poly ()) () in
      let cinfo = Declare.CInfo.make ~name ~typ:(Some (Retyping.get_type_of env sigma body)) () in
      let reference = Declare.declare_definition ~info ~cinfo ~opaque:false ~body (Evd.from_env (Global.env ())) in
      declared name reference;
      (match reference with
      | GlobRef.ConstRef constant ->
        LiteralTable.replace literal_names value constant;
        literal_values := Cmap_env.add constant value !literal_values;
        Some constant
      | _ -> None)) term

(* Normalize beta/iota/zeta outside native recursive bodies. A recursive
   helper is consumed through its opaque induction certificate; normalizing
   every body below each occurrence duplicates the whole SCC's work. *)
let bz sigma term =
  let rec normalize term =
    let term = Reductionops.whd_betaiotazeta (Global.env ()) !sigma term in
    match EConstr.kind !sigma (fst (EConstr.decompose_app !sigma term)) with
    | Constr.Case (ci,u,parameters,predicate,iv,scrutinee,branches)
        when Option.has_some (literal_value !sigma scrutinee) ->
      let value = of_constr (Option.get (literal_value !sigma scrutinee)) in
      let _,arguments = EConstr.decompose_app !sigma term in
      normalize (mkApp (mkCase (ci,u,parameters,predicate,iv,value,branches),arguments))
    | _ ->
    match EConstr.kind !sigma term with
    | Constr.Fix _ | Constr.CoFix _ -> term
    | Constr.Lambda (_,domain,_) when
        (match EConstr.kind !sigma domain,locate "Coq.Init.Datatypes.unit" with
         | Constr.Ind (a,_),GlobRef.IndRef b -> Ind.CanOrd.equal a b
         | _ -> false) -> term
    | _ -> EConstr.map !sigma normalize term in
  measure "normalize" (fun () -> normalize term)
let lift = Vars.lift
let push env name domain = EConstr.push_rel (Context.Rel.Declaration.LocalAssum (name, domain)) env
let lambda env sigma name domain f =
  mkLambda (name, domain, f (push env name domain))
let head sigma t = let h, args = EConstr.decompose_app !sigma t in h, Array.to_list args
let is_global sigma name t =
  let h, _ = head sigma t in
  match EConstr.kind !sigma h, locate name with
  | Constr.Const (a, _), GlobRef.ConstRef b -> Constant.CanOrd.equal a b
  | Constr.Ind (a, _), GlobRef.IndRef b -> Ind.CanOrd.equal a b
  | Constr.Construct (a, _), GlobRef.ConstructRef b -> Construct.CanOrd.equal a b
  | _ -> false
let eq env sigma a x y = app (global env sigma "Coq.Init.Logic.eq") [a;x;y]
let refl env sigma a x = app (global env sigma "Coq.Init.Logic.eq_refl") [a;x]
let safe env sigma a p g = app (dp env sigma "Safe") [a;p;g]
let unify env sigma x y = measure "unify" (fun () -> sigma := Evarconv.unify env !sigma Conversion.CONV x y)
(* Fill a premise with the proof just synthesized for its type. The proof was
   already checked against that type, and unifying the two again would compare
   the types of both terms once more. Evars refer to local variables by name. *)
let assign env sigma argument proof =
  let direct = match EConstr.kind !sigma argument with
    | Constr.Evar ((evar,_) as existential) ->
      let Evd.EvarInfo info = Evd.find !sigma evar in
      (match Evd.evar_body info with
      | Evd.Evar_defined _ -> None
      | Evd.Evar_empty ->
        let instance = Evd.expand_existential !sigma existential in
        let names = List.map Context.Named.Declaration.get_id (Evd.evar_filtered_context info) in
        let relative = Array.make (Environ.nb_rel env) None in
        let named = ref Id.Set.empty in
        if List.length names <> List.length instance then None else begin
          List.iter2 (fun id value -> match EConstr.kind !sigma value with
            | Constr.Rel i when i <= Array.length relative && relative.(i-1) = None -> relative.(i-1) <- Some (mkVar id)
            | Constr.Var id' when Id.equal id id' -> named := Id.Set.add id !named
            | _ -> ()) names instance;
          let rec translate depth term = match EConstr.kind !sigma term with
            | Constr.Rel i when i > depth -> (match relative.(i-depth-1) with
              | Some value -> value | None -> raise Not_found)
            | Constr.Var id when not (Id.Set.mem id !named) -> raise Not_found
            | Constr.Evar _ -> raise Not_found
            | _ -> EConstr.map_with_binders !sigma succ translate depth term in
          (try Some (evar,translate 0 proof) with Not_found -> None)
        end)
    | _ -> None in
  match direct with
  | Some (evar,body) -> sigma := Evd.define evar body !sigma
  | None -> unify env sigma argument proof
(* Match a local contract's logical conclusion before comparing executable
   sources. Safe/EnumSafe put the source premise first after delta reduction;
   comparing it first can unfold unrelated mutual generators unnecessarily. *)
let unify_contract env sigma left right =
  let lh,ls = head sigma left and rh,rs = head sigma right in
  if (is_global sigma "QuickChick.DerivedProofs.Safe" lh &&
      is_global sigma "QuickChick.DerivedProofs.Safe" rh) ||
     (is_global sigma "QuickChick.DerivedProofs.EnumSafe" lh &&
      is_global sigma "QuickChick.DerivedProofs.EnumSafe" rh) then
    (match ls,rs with [a;p;_],[b;q;_] -> unify env sigma a b;unify env sigma p q | _ -> ());
  if is_global sigma "QuickChick.DerivedProofs.CheckSafe" lh &&
     is_global sigma "QuickChick.DerivedProofs.CheckSafe" rh then
    (match ls,rs with [p;_],[q;_] -> unify env sigma p q | _ -> ());
  unify env sigma left right
let sized_index = constant_index fst
let raw_index = constant_index snd
let find_sized constant = first (sized_index !sized_families constant)
let is_raw_family constant = raw_index !sized_families constant <> []
let certificate_index = constant_index fst
let find_certificates constant = certificate_index !certificates constant
(* Two statements with different rigid heads never unify. Deciding this from the
   heads alone avoids unfolding and traversing a whole generator for every
   unrelated hypothesis of a large proof context. *)
type statement_head = Rigid of GlobRef.t | Product of Constant.t option | Flexible
let constant_heads : (Constant.t,statement_head) Hashtbl.t = Hashtbl.create 97
let rec constant_head env constant =
  match Hashtbl.find_opt constant_heads constant with
  | Some result -> result
  | None ->
    let declaration = Environ.lookup_constant constant env in
    let rec body term = match Constr.kind term with
      | Constr.Lambda (_,_,term) | Constr.Cast (term,_,_) -> body term
      | Constr.Prod _ -> Product (Some constant)
      | Constr.Ind (ind,_) -> Rigid (GlobRef.IndRef ind)
      | Constr.App (head,_) -> body head
      | Constr.Const (next,_) -> (match constant_head env next with
          | Product _ -> Product (Some constant) | other -> other)
      | _ -> Flexible in
    let result = match declaration.Declarations.const_body with
      | Declarations.Def term -> body term
      | _ -> Rigid (GlobRef.ConstRef constant) in
    Hashtbl.replace constant_heads constant result; result
let statement_head env sigma statement =
  let h,_ = head sigma (Reductionops.whd_betaiotazeta env !sigma statement) in
  match EConstr.kind !sigma h with
  | Constr.Ind (ind,_) -> Rigid (GlobRef.IndRef ind)
  | Constr.Prod _ -> Product None
  | Constr.Const (constant,_) -> constant_head env constant
  | _ -> Flexible
let compatible_heads left right = match left,right with
  | Rigid a,Rigid b -> GlobRef.CanOrd.equal a b
  | Rigid _,Product _ | Product _,Rigid _ -> false
  | _ -> true
let find_fact env sigma goal facts use =
  let expected = statement_head env sigma goal in
  let rec find = function
    | [] -> None
    | fact::rest ->
      let statement = typ env sigma fact in
      if not (compatible_heads (statement_head env sigma statement) expected) then find rest else
      match use fact statement with Some result -> Some result | None -> find rest in
  find facts
let fresh env sigma t = let s, e = Evarutil.new_evar env !sigma t in sigma := s; e
let attempt ?(label="") sigma f = let saved = !sigma and rules = !remaining_rules and rule = !current_rule in
  try Some (f ()) with e when CErrors.noncritical e ->
    if label <> "" && Sys.getenv_opt "QC_SOUNDNESS_DEBUG" = Some "1" then
      Feedback.msg_notice Pp.(str ("[qc-proof-attempt] " ^ label ^ ": ") ++ CErrors.print e);
    sigma := saved; remaining_rules := rules; current_rule := rule; None
let closed env sigma t = Pretyping.check_evars env !sigma t; t
let show env sigma t = Pp.string_of_ppcmds (Printer.pr_econstr_env env !sigma t)
(* Check the application rule on inferred argument types as terms are built.
   Complete opaque terms retain final Typing.check and kernel declaration. *)
(* Solve application and goal universe constraints while subterms are small.
   Final sealing still checks the complete proof and the kernel checks it again. *)
let proof_app env sigma fn arguments = measure "application" (fun () ->
  let judgment term =
    let ty = try Retyping.get_type_of ~lax:true env !sigma term with
      | Retyping.RetypeError _ -> raise Not_found in
    Environ.make_judge term ty in
  let state,result = Typing.judge_of_apply env !sigma (judgment fn)
    (Array.of_list (List.map judgment arguments)) in
  sigma := state;
  Environ.j_val result)

let rec trace_normalize sigma term =
  match EConstr.kind !sigma term with
  | Constr.Fix _ | Constr.CoFix _ -> term
  | _ ->
  let h,args = head sigma term in
  if is_global sigma "QuickChick.Show.trace" h then
    match args with _::_::value::rest -> app (trace_normalize sigma value) (List.map (trace_normalize sigma) rest)
    | _ -> EConstr.map !sigma (trace_normalize sigma) term
  else EConstr.map !sigma (trace_normalize sigma) term

(* Unfolding one member of a mutual executable family copies the whole block
   at every recursive call. Restore the declared constants, whose monomorphic
   bodies are kernel-identical to those copies. The table follows the list of
   published families, so its cost does not grow with every lookup. *)
type raw_fix_key = int * Name.t array
let raw_fix_table : (raw_fix_key,EConstr.t * EConstr.t) Hashtbl.t = Hashtbl.create 127
(* Which family a block belongs to, also for polymorphic families: their
   bodies have their own levels, so they are only recognized by name. *)
let raw_fix_constants : (raw_fix_key,Constant.t) Hashtbl.t = Hashtbl.create 127
let raw_fix_families = ref []
let raw_fix_key selected names = selected,Array.map Context.binder_name names
let update_raw_fix_table env =
  let rec fresh_entries known = function
    | families when families == known -> Some []
    | [] -> None
    | entry::rest -> Option.map (fun found -> entry::found) (fresh_entries known rest) in
  if !raw_fix_families != !sized_families then begin
    let entries = match fresh_entries !raw_fix_families !sized_families with
      | Some entries -> entries
      | None -> Hashtbl.reset raw_fix_table; Hashtbl.reset raw_fix_constants; !sized_families in
    List.iter (fun (_,constant) ->
      let declaration = Environ.lookup_constant constant env in
      (match declaration.Declarations.const_body with
      | Declarations.Def body -> (match Constr.kind body with
        | Constr.Fix ((_,selected),(names,_,_)) ->
          Hashtbl.add raw_fix_constants (raw_fix_key selected names) constant
        | _ -> ())
      | _ -> ());
      match declaration.Declarations.const_universes with
      | Declarations.Polymorphic _ -> ()
      | Declarations.Monomorphic ->
        let body = Environ.constant_value_in env (constant,UVars.Instance.empty) in
        match Constr.kind body with
        | Constr.Fix ((_,selected),(names,_,_)) ->
          Hashtbl.add raw_fix_table (raw_fix_key selected names)
            (of_constr body,of_constr (Constr.mkConst constant))
        | _ -> ()) entries;
    raw_fix_families := !sized_families
  end
let refold_raw_fixes env sigma term =
  update_raw_fix_table env;
  let replacements = ref 0 in
  let rec visit value =
    match EConstr.kind !sigma value with
    | Constr.Fix ((_,selected),(names,_,_)) ->
      let candidates = Hashtbl.find_all raw_fix_table (raw_fix_key selected names) in
      let same body = body == value || (match EConstr.kind !sigma body,EConstr.kind !sigma value with
        | Constr.Fix (_,(_,types,bodies)),Constr.Fix (_,(_,types',bodies'))
            when types == types' && bodies == bodies' -> true
        | _ -> EConstr.eq_constr !sigma body value) in
      (match List.find_opt (fun (body,_) -> same body) candidates with
      | Some (_,alias) -> incr replacements;alias
      | None -> value)
    | Constr.CoFix _ -> value
    | _ -> EConstr.map !sigma visit value in
  if Hashtbl.length raw_fix_table = 0 then term,0 else
  let folded = visit term in
  folded,!replacements

(* A recursive executable holds its rules in separate constants. Unfolding the
   recursive constant also opens them, so proofs see the rule tree directly. *)
let raw_bodies = ref Cset_env.empty
let register_raw_body constant = raw_bodies := Cset_env.add constant !raw_bodies

let rec delta env sigma value =
  let h,args = head sigma value in
  match EConstr.kind !sigma h with
  | Constr.Const (c,u) ->
      let body = Environ.constant_value_in env (c,EInstance.kind !sigma u) in
      let reduced = bz sigma (app (of_constr body) args) in
      (match Constr.kind body with
      | Constr.Fix _ ->
        let reduced = fst (refold_raw_fixes env sigma reduced) in
        (match EConstr.kind !sigma (fst (head sigma reduced)) with
        | Constr.Const (c,_) when Cset_env.mem c !raw_bodies -> delta env sigma reduced
        | _ -> reduced)
      | _ -> reduced)
  | Constr.Proj _ -> whd env sigma value
  | Constr.Case (ci,u,params,predicate,iv,scrutinee,branches)
      when Compat.is_class_type env !sigma (typ env sigma scrutinee) ->
      let reduced = delta env sigma scrutinee in
      if EConstr.eq_constr !sigma scrutinee reduced then value else
      bz sigma (app (mkCase (ci,u,params,predicate,iv,reduced,branches)) args)
  | _ -> bz sigma value


let with_leaf_rule f =
  let previous = !current_rule in
  (match !remaining_rules with
  | [] -> current_rule := None
  | rule::rest -> remaining_rules := rest;current_rule := rule);
  if Sys.getenv_opt "QC_SOUNDNESS_RULES" = Some "1" then
    Feedback.msg_notice (Pp.str ("[qc-leaf] remaining=" ^ string_of_int (List.length !remaining_rules) ^ " rule=" ^
      (match !current_rule with None -> "none" | Some c -> Libnames.string_of_qualid (Nametab.shortest_qualid_of_global Id.Set.empty (GlobRef.ConstructRef c)))));
  Fun.protect ~finally:(fun () -> current_rule := previous) f

let with_family env sigma generator f =
  let h,args = head sigma generator in
  match EConstr.kind !sigma h with
  | Constr.Const (constant,_) ->
    (match first (find_rules constant),args with
    | Some (_,base,all),fuel::_ ->
      let previous = !remaining_rules and rule = !current_rule in
      remaining_rules := (if is_global sigma "Coq.Init.Datatypes.O" fuel then base else all);
      current_rule := None;
      Fun.protect ~finally:(fun () -> remaining_rules := previous;current_rule := rule) f
    | _ -> f ())
  | _ -> f ()

(* Instantiate a theorem, then let kernel unification determine data arguments.
   Only remaining proof arguments are synthesized. Each candidate gets its own
   evar-map snapshot, so a rejected certificate cannot contaminate another. *)
let rec has_contract sigma name ty = match EConstr.kind !sigma (bz sigma ty) with
  | Constr.Prod (_,_,body) -> has_contract sigma name body
  | _ -> is_global sigma ("QuickChick.DerivedProofs." ^ name) (bz sigma ty)

let rec instantiate env sigma value args =
  match EConstr.kind !sigma (bz sigma (known_type env sigma value)) with
  | Constr.Prod (_, domain, _) ->
      let argument = fresh env sigma domain in
      instantiate env sigma (app value [argument]) (args @ [argument])
  | _ -> value, args

let premise_order env sigma arguments =
  let proofs,data = List.partition (fun argument ->
    ESorts.is_prop !sigma (Retyping.get_sort_of env !sigma (known_type env sigma argument))) arguments in
  proofs @ data

let evidence_identity env sigma evidence = match EConstr.kind !sigma evidence with
  | Constr.Rel index -> "rel:" ^ string_of_int (Environ.nb_rel env - index)
  | Constr.Var id -> "var:" ^ Id.to_string id
  | _ -> show env sigma evidence
let context_equations env sigma choices =
  List.filter_map (fun evidence ->
    (* Reject unrelated hypotheses by their weak head before traversing their
       dependent result or generator arguments. Normalize actual equalities
       exactly as before. *)
    let ty = Reductionops.whd_betaiotazeta env !sigma (typ env sigma evidence) in
    if not (is_global sigma "Coq.Init.Logic.eq" ty) then None else
    let ty = bz sigma ty in
    let _,args = head sigma ty in
    match args with [a;x;y] ->
      let variable term = match EConstr.kind !sigma term with Constr.Rel _ | Constr.Var _ -> true | _ -> false in
      let constructor term = let h,_ = head sigma term in match EConstr.kind !sigma h with
        | Constr.Construct _ -> true | _ -> Option.has_some (literal_value !sigma h) in
      let reverse = match EConstr.kind !sigma x,EConstr.kind !sigma y with
        | Constr.Rel i,Constr.Rel j -> i < j
        | _,_ when not (variable x) && variable y -> true
        | _,_ when variable x -> false
        | _,_ -> constructor x && not (constructor y) in
      let identity = evidence_identity env sigma evidence in
      if reverse then Some (a,y,x,app (global env sigma "Coq.Init.Logic.eq_sym") [a;x;y;evidence],identity)
      else Some (a,x,y,evidence,identity)
    | _ -> None) choices


let local_terms env =
  List.mapi (fun i _ -> mkRel (i+1)) (Environ.rel_context env) @
  List.filter_map (fun decl -> let id = Context.Named.Declaration.get_id decl in
    if Id.Set.mem id !excluded_proof_hypotheses then None else Some (mkVar id)) (Environ.named_context env)

(* Two matches of the same input give either field equalities or a constructor
   contradiction. Typed, nondependent projections and f_equal suffice; no
   equality of type-index proofs is introduced. *)
let shared_equations env sigma equations =
  List.concat (List.mapi (fun index (a,x,y,h,id) ->
    List.filter_map (fun (_,x',y',h',id') ->
      if not (EConstr.eq_constr !sigma x x') || EConstr.eq_constr !sigma y y' then None else
      Some (a,y,y',app (global env sigma "Coq.Init.Logic.eq_trans")
        [a;y;x;y';app (global env sigma "Coq.Init.Logic.eq_sym") [a;x;y;h];h'],id ^ ":" ^ id'))
      (List.filteri (fun j _ -> j > index) equations)) equations)
let field_equalities env sigma equations =
  List.concat_map (fun (a,x,y,equality,identity) ->
    match attempt sigma (fun () ->
      if ESorts.is_prop !sigma (Retyping.get_sort_of env !sigma a) then raise Not_found;
      let dh,parameters = head sigma (whd env sigma a) in
      let xh,xs = head sigma (whd env sigma x) and yh,ys = head sigma (whd env sigma y) in
      match EConstr.kind !sigma dh,EConstr.kind !sigma xh,EConstr.kind !sigma yh with
      | Constr.Ind (ind,u),Constr.Construct ((ci,index),_),Constr.Construct ((cj,jndex),_)
          when Ind.CanOrd.equal ind ci && Ind.CanOrd.equal ci cj ->
        let block = Environ.lookup_mind (fst ind) env in
        if block.Declarations.mind_packets.(snd ind).Declarations.mind_nrealargs <> 0 then raise Not_found;
        let info = Inductiveops.make_case_info env ind Constr.RegularStyle in
        if index <> jndex then begin
          let boolean = global env sigma "Coq.Init.Datatypes.bool" in
          let yes = global env sigma "Coq.Init.Datatypes.true" in
          let no = global env sigma "Coq.Init.Datatypes.false" in
          let branches = Array.mapi (fun branch fields ->
            Array.make fields anonymous,if branch=index-1 then yes else no)
            info.Constr.ci_cstr_ndecls in
          let body = mkCase (info,u,Array.of_list (List.map (lift 1) parameters),
            (([|anonymous|],lift 2 boolean),ERelevance.relevant),
            Constr.NoInvert,mkRel 1,branches) in
          let tag = mkLambda (anonymous,a,body) in
          sigma := Typing.check env !sigma tag (mkProd (anonymous,a,lift 1 boolean));
          let different = app (global env sigma "Coq.Init.Logic.f_equal") [a;boolean;tag;x;y;equality] in
          sigma := Typing.check env !sigma different (eq env sigma boolean yes no);
          [identity ^ ":clash",global env sigma "Coq.Init.Logic.False",
            app (dp env sigma "constructor_tags_distinct") [different]]
        end else
        let count = info.Constr.ci_cstr_ndecls.(index-1) in
        if count <> info.Constr.ci_cstr_nargs.(index-1) ||
           List.length parameters <> info.Constr.ci_npar ||
           List.length xs <> info.Constr.ci_npar+count || List.length ys <> List.length xs
        then raise Not_found;
        List.filter_map (fun field ->
          match attempt ~label:"constructor-field" sigma (fun () ->
            let left = List.nth xs (info.Constr.ci_npar+field) and right = List.nth ys (info.Constr.ci_npar+field) in
            if EConstr.eq_constr !sigma left right || Evarutil.has_undefined_evars !sigma left || Evarutil.has_undefined_evars !sigma right then raise Not_found;
            let b = typ env sigma left in
            let branches = Array.mapi (fun branch fields ->
              Array.make fields anonymous,
              if branch=index-1 then mkRel (count-field) else lift (1+fields) left) info.Constr.ci_cstr_ndecls in
            let body = mkCase (info,u,Array.of_list (List.map (lift 1) parameters),
              (([|anonymous|],lift 2 b),Retyping.relevance_of_type env !sigma b),
              Constr.NoInvert,mkRel 1,branches) in
            let projection = mkLambda (anonymous,a,body) in
            sigma := Typing.check env !sigma projection (mkProd (anonymous,a,lift 1 b));
            let proof = app (global env sigma "Coq.Init.Logic.f_equal") [a;b;projection;x;y;equality] in
            let target = eq env sigma b left right in
            sigma := Typing.check env !sigma proof target;
            identity ^ ":field:" ^ string_of_int field,target,proof) with
          | Some fact -> Some fact | None -> None) (List.init count Fun.id)
      | _ -> raise Not_found) with Some facts -> facts | None -> []) equations
let constructor_field_equalities env sigma choices =
  let equations = context_equations env sigma choices in
  field_equalities env sigma (equations @ shared_equations env sigma equations)

(* Evidence of a relation without constructors proves every goal. Such evidence
   need not be convertible with the premise of the selected rule: for a
   universe-polymorphic relation the certificate of the callee is stated at its
   own levels. Known result equations are used to expose the relation. *)
let eliminate_empty_evidence env sigma goal =
  let choices = local_terms env in
  let equations = List.rev (context_equations env sigma choices) |> List.filter (fun (_,x,_,_,_) ->
    match EConstr.kind !sigma x with Constr.Rel _ | Constr.Var _ -> true | _ -> false) in
  let rec expose ty proof pending =
    let reduced = whd env sigma ty in
    let h,arguments = head sigma reduced in
    match EConstr.kind !sigma h with
    | Constr.Ind (ind,u) ->
      let block = Environ.lookup_mind (fst ind) env in
      let packet = block.Declarations.mind_packets.(snd ind) in
      if Array.length packet.Declarations.mind_consnames <> 0 then raise Not_found;
      let count = block.Declarations.mind_nparams in
      let parameters = List.filteri (fun i _ -> i < count) arguments in
      let info = Inductiveops.make_case_info env ind Constr.RegularStyle in
      let binders = Array.make (packet.Declarations.mind_nrealdecls+1) anonymous in
      let result = mkCase (info,u,Array.of_list parameters,
        ((binders,lift (Array.length binders) goal),Retyping.relevance_of_type env !sigma goal),
        Constr.NoInvert,proof,[||]) in
      sigma := Typing.check env !sigma result goal;
      result
    | Constr.Case _ ->
      let rec rewrite before = function
        | [] -> raise Not_found
        | (a,x,y,equality,_ as item)::after ->
          let changed = bz sigma (Termops.replace_term !sigma x y reduced) in
          if EConstr.eq_constr !sigma changed reduced then rewrite (item::before) after else
          let predicate = mkLambda (anonymous,a,
            Termops.replace_term !sigma (lift 1 x) (mkRel 1) (lift 1 reduced)) in
          let transported = app (global env sigma "Coq.Init.Logic.eq_ind") [a;x;predicate;proof;y;equality] in
          expose changed transported (List.rev_append before after) in
      rewrite [] pending
    | _ -> raise Not_found in
  let rec find = function
    | [] -> raise Not_found
    | evidence::rest ->
      match attempt sigma (fun () ->
        let ty = typ env sigma evidence in
        if not (ESorts.is_prop !sigma (Retyping.get_sort_of env !sigma ty)) then raise Not_found;
        expose ty evidence equations) with
      | Some proof -> proof | None -> find rest in
  find choices

(* A depth limit detects obligations that make no progress. A constant in a
   rule's output, such as a string, is compiled to one nested match per
   constructor, so its proof is legitimately deeper than any fixed limit. Past
   the limit, bound the steps that add matches to the goal, and the consecutive
   steps that leave their number unchanged. Every other step removes a match,
   so the search still terminates. *)
let case_nodes sigma terms =
  let count = ref 0 in
  let rec visit term =
    (match EConstr.kind !sigma term with Constr.Case _ -> incr count | _ -> ());
    EConstr.iter !sigma visit term in
  List.iter visit terms; !count
let guard_progress state ~limit ~depth sigma terms failure run =
  if depth <= limit then run () else
  let nodes = case_nodes sigma (terms ()) in
  let (previous,flat,rises) as saved = !state in
  let flat = if nodes = previous then flat+1 else 0 in
  let rises = if nodes > previous then rises+1 else rises in
  if flat > 32 || rises > 32 then fail (failure ());
  state := (nodes,flat,rises);
  Fun.protect ~finally:(fun () -> state := saved) run
let fresh_progress () = ref (max_int,0,0)
let prove_progress = fresh_progress ()

let rec prove ?(depth=0) env sigma goal =
  let proof = guard_progress prove_progress ~limit:100 ~depth sigma (fun () -> [bz sigma goal])
    (fun () -> "proof depth exceeded at " ^ show env sigma goal)
    (fun () -> synthesize ~depth env sigma goal) in
  let inferred = try Retyping.get_type_of ~lax:true env !sigma proof with
    | Retyping.RetypeError _ -> raise Not_found in
  measure "goal_check" (fun () ->
    sigma := Typing.check_actual_type env !sigma
      (Environ.make_judge proof inferred) goal);
  report_metrics ();
  proof

and synthesize ~depth env sigma goal =
  if Sys.getenv_opt "QC_SOUNDNESS_PROFILE" = Some "1" then begin
    incr profile_calls;
    let now = Sys.time () in
    if now -. !profile_last >= 5. then begin
      profile_last := now;
      let h,args = head sigma goal in
      let summary = if is_global sigma "QuickChick.DerivedProofs.Safe" h then
          (match args with [_;p;_] -> show env sigma p | _ -> show env sigma h)
        else show env sigma h in
      let summary = if String.length summary > 240 then String.sub summary 0 240 else summary in
      let details = if depth < 60 && not (is_global sigma "Coq.Init.Logic.eq" goal) then "" else
        let excerpt term = let value = show env sigma term in
          if String.length value > 1400 then String.sub value 0 1400 else value in
        let facts = local_terms env |> List.filter_map (fun hypothesis ->
          let ty = bz sigma (typ env sigma hypothesis) in
          if ESorts.is_prop !sigma (Retyping.get_sort_of env !sigma ty) &&
            not (is_global sigma "Coq.Init.Logic.and" ty) &&
            (match EConstr.kind !sigma ty with Constr.Prod _ -> false | _ -> true)
          then Some (excerpt ty) else None) in
        " target=" ^ excerpt goal ^ " facts=" ^ String.concat "; " facts in
      Feedback.msg_notice (Pp.str (Printf.sprintf "[qc-proof-progress] calls=%d depth=%d context=%d equations=%d goal=%s"
        !profile_calls depth (Environ.nb_rel env) (List.length !used_equations) (summary ^ " rule=" ^ (match !current_rule with None -> "none" | Some c -> Libnames.string_of_qualid (Nametab.shortest_qualid_of_global Id.Set.empty (GlobRef.ConstructRef c))) ^ details)))
    end
  end;
  let next env goal = prove ~depth:(depth+1) env sigma goal in
  let goal = bz sigma goal in
  match !priority_prover env sigma goal with Some proof -> proof | None ->
  match EConstr.kind !sigma goal with
  | Constr.Prod (name, domain, codomain) ->
      lambda env sigma name domain (fun inner -> next inner codomain)
  | Constr.LetIn (_, value, _, body) -> next env (Vars.subst1 value body)
  | _ ->
  let choices = local_terms env in
  let known = find_fact env sigma goal choices (fun value statement ->
    attempt sigma (fun () -> unify env sigma statement goal; value)) in
  match known with Some p -> p | None ->
  let rec apply_local = function
    | [] -> None
    | hypothesis::rest ->
      let ht = Reductionops.whd_betaiotazeta env !sigma (typ env sigma hypothesis) in
      match EConstr.kind !sigma ht with
      | Constr.Prod _ ->
        (match attempt sigma (fun () ->
          let proof,arguments = instantiate env sigma hypothesis [] in
          unify_contract env sigma (typ env sigma proof) goal;
          List.iter (fun argument -> if Evarutil.has_undefined_evars !sigma argument then
            assign env sigma argument (prove ~depth:(depth+1) env sigma (known_type env sigma argument))) (premise_order env sigma arguments);
          closed env sigma proof) with Some proof -> Some proof | None -> apply_local rest)
      | _ -> apply_local rest in
  match apply_local choices with Some p -> p | None ->
  let absurd = List.find_opt (fun h -> is_global sigma "Coq.Init.Logic.False" (whd env sigma (typ env sigma h))) choices in
  match absurd with
  | Some h -> app (global env sigma "Coq.Init.Logic.False_rect") [goal;h]
  | None ->
  if is_global sigma "QuickChick.DerivedProofs.CheckNoFalse" goal then begin
    let _,args = head sigma goal in
    match args with [c] -> prove_nofalse ~depth env sigma c | _ -> assert false
  end else
  if is_global sigma "QuickChick.DerivedProofs.CheckSafe" goal then begin
    let _,args = head sigma goal in
    match args with [p;c] -> prove_check ~depth env sigma p c | _ -> assert false
  end else if is_global sigma "QuickChick.DerivedProofs.EnumSafe" goal then begin
    let _,args = head sigma goal in
    match args with [a;p;e] -> prove_enum ~depth env sigma a p e | _ -> assert false
  end else
  if is_global sigma "QuickChick.DerivedProofs.Safe" goal then begin
    let _, args = head sigma goal in
    match args with [a;p;g] -> prove_safe ~depth env sigma a p g | _ -> assert false
  end else
  match !extension_prover env sigma goal with Some proof -> proof | None ->
  if Compat.is_class_type env !sigma goal then
    let reduced = whd env sigma goal in
    if not (EConstr.eq_constr !sigma reduced goal) then next env reduced
    else constructors ~depth env sigma goal choices
  else
  (* Equality reflection is constructive. No uniqueness-of-proofs principle
     is introduced for proof-valued pattern inputs. *)
  if is_global sigma "Coq.Init.Logic.eq" goal then begin
    let _, args = head sigma goal in
    match args with [a;x;y] ->
      (match attempt sigma (fun () -> unify env sigma x y; refl env sigma a x) with
      | Some p -> p
      | None ->
        (* A transparent computed value can be stuck on an input match. Expose
           that match before looking for branch equations, including when the
           computation's polymorphic instance differs from the executable's. *)
        let reduced_x = whd env sigma x and reduced_y = whd env sigma y in
        if not (EConstr.eq_constr !sigma x reduced_x && EConstr.eq_constr !sigma y reduced_y)
        then next env (eq env sigma a reduced_x reduced_y) else
        (* A branch that cannot return the witness still to be chosen. Its
           context is consistent, so no rewriting can make the sides meet. *)
        let constructor term = match EConstr.kind !sigma (fst (head sigma (whd env sigma term))) with
          | Constr.Construct (c,_) -> Some c | _ -> None in
        (match constructor x,constructor y with
        | Some c,Some c' when Evarutil.has_undefined_evars !sigma goal && not (Construct.CanOrd.equal c c') ->
          fail ("the sides of this equation have different constructors: " ^ show env sigma goal)
        | _ -> constructors ~depth env sigma goal choices))
    | _ -> assert false
  end else constructors ~depth env sigma goal choices

and constructors ~depth env sigma goal choices =
  match attempt sigma (fun () -> normalized_evidence env sigma goal choices) with
  | Some proof -> proof
  | None -> match attempt sigma (fun () -> checker_evidence ~enrich:(not (is_global sigma "Coq.Init.Logic.eq" goal)) ~depth env sigma goal choices) with
  | Some proof -> proof
  | None ->
  (* A scheduled premise must use the witnesses produced by that schedule.
     Do not invent a recursively defined relation witness for unresolved data
     fields of a different constructor; use existing checker/producer evidence. *)
  if Evarutil.has_undefined_evars !sigma goal &&
     not (is_global sigma "Coq.Init.Logic.eq" goal) then raise Not_found;
  match attempt sigma (fun () -> inject_constructor_fields ~depth env sigma goal choices) with
  | Some proof -> proof
  | None ->
  let build_constructor target value =
    let value, arguments = instantiate env sigma value [] in
    unify env sigma (typ env sigma value) target;
    List.iter (fun argument ->
      if Evarutil.has_undefined_evars !sigma argument then begin
        let domain = known_type env sigma argument in
        let proof = prove ~depth:(depth+1) env sigma domain in
        assign env sigma argument proof
      end) (premise_order env sigma arguments);
    closed env sigma value in
  let try_value value =
    let fast () =
      let equations = List.rev (context_equations env sigma choices) |> List.filter (fun (_,x,_,_,_) ->
        match EConstr.kind !sigma x with Constr.Rel _ | Constr.Var _ -> true | _ -> false) in
      let rec normalize target = function
        | [] -> build_constructor target value
        | (a,x,y,equality,_)::rest ->
          let changed = bz sigma (Termops.replace_term !sigma x y target) in
          if EConstr.eq_constr !sigma target changed then normalize target rest else
          let proof = normalize changed rest in
          let predicate = mkLambda (anonymous,a,
            Termops.replace_term !sigma (lift 1 x) (mkRel 1) (lift 1 target)) in
          let symmetry = app (global env sigma "Coq.Init.Logic.eq_sym") [a;x;y;equality] in
          app (global env sigma "Coq.Init.Logic.eq_ind") [a;y;predicate;proof;x;symmetry] in
      let proof = normalize goal equations in
      sigma := Typing.check env !sigma proof goal;
      proof in
    match attempt ~label:"constructor-fast" sigma fast with Some proof -> Some proof
    | None -> attempt sigma (fun () -> build_constructor goal value) in
  let h, _ = head sigma (whd env sigma goal) in
  let candidates = match EConstr.kind !sigma h with
    | Constr.Ind ((mind, packet), u) ->
        let block = Environ.lookup_mind mind env in
        (match !current_rule with
        | Some ((expected,_ ) as constructor) when Ind.CanOrd.equal expected (mind,packet) -> [mkConstructU (constructor,u)]
        | _ -> List.init (Array.length block.Declarations.mind_packets.(packet).mind_consnames)
            (fun i -> mkConstructU (((mind,packet),i+1),u)))
    | _ -> [] in
  let rec select = function
    | c :: rest -> (match try_value c with Some p -> p | None -> select rest)
    | [] ->
      (match attempt sigma (fun () -> checker_evidence ~depth env sigma goal choices) with
      | Some proof -> proof | None ->
        match attempt sigma (fun () -> canonical_relation ~depth env sigma goal choices) with
        | Some proof -> proof | None ->
        match attempt sigma (fun () -> rewrite_known ~depth env sigma goal choices) with
        | Some proof -> proof | None ->
          match attempt sigma (fun () -> enrich_equalities ~depth env sigma goal choices) with
          | Some proof -> proof | None -> split_case ~depth env sigma goal) in
  select candidates

and inject_constructor_fields ~depth env sigma goal choices =
  let facts = constructor_field_equalities env sigma choices in
  let rec select = function
    | [] -> raise Not_found
    | (identity,target,evidence)::rest ->
       if is_global sigma "Coq.Init.Logic.False" target then
         app (global env sigma "Coq.Init.Logic.False_rect") [goal;evidence]
       else
      if List.mem identity !used_equations || List.exists (fun local ->
        match attempt sigma (fun () -> unify env sigma (typ env sigma local) target) with Some () -> true | None -> false) choices
      then select rest else
      match attempt sigma (fun () ->
        let saved = !used_equations in used_equations := identity::saved;
        let body = Fun.protect ~finally:(fun () -> used_equations := saved) (fun () ->
          lambda env sigma anonymous target (fun inner ->
            prove ~depth:(depth+1) inner sigma (lift 1 goal))) in
        app body [evidence]) with Some proof -> proof | None -> select rest in
  select facts

and canonical_relation ~depth env sigma goal choices =
  if is_global sigma "Coq.Init.Logic.eq" goal then raise Not_found;
  let transport ty proof (a,x,y,equality,_) =
    let changed = bz sigma (Termops.replace_term !sigma x y ty) in
    if EConstr.eq_constr !sigma ty changed then ty,proof else
    let predicate = mkLambda (anonymous,a,
      Termops.replace_term !sigma (lift 1 x) (mkRel 1) (lift 1 ty)) in
    changed,app (global env sigma "Coq.Init.Logic.eq_ind") [a;x;predicate;proof;y;equality] in
  (* Ordinary directed rewrites already handle chains. Closure is needed
     when two facts eliminate the same left side to different right sides. *)
  let equations = context_equations env sigma choices in
  if not (List.exists (fun (_,x,y,_,_) -> List.exists (fun (_,x',y',_,_) ->
    EConstr.eq_constr !sigma x x' && not (EConstr.eq_constr !sigma y y')) equations) equations)
  then raise Not_found;
  (* Substitute earlier equations into later equations as well as the goal.
     In particular x=y and x=z must yield y=z before x disappears. *)
  let rules = List.fold_left (fun rules (a,x,y,equality,identity) ->
    let ty,proof = List.fold_left (fun (ty,proof) rule -> transport ty proof rule)
      (eq env sigma a x y,equality) rules in
    let _,parts = head sigma ty in
    match parts with [a;x;y] when not (EConstr.eq_constr !sigma x y) ->
      rules @ [a,x,y,proof,identity]
    | _ -> rules) [] equations in
  let rec normalize goal = function
    | [] -> prove ~depth:(depth+1) env sigma goal
    | (a,x,y,equality,_)::rest ->
      let changed = bz sigma (Termops.replace_term !sigma x y goal) in
      if EConstr.eq_constr !sigma goal changed then normalize goal rest else
      let proof = normalize changed rest in
      let predicate = mkLambda (anonymous,a,
        Termops.replace_term !sigma (lift 1 x) (mkRel 1) (lift 1 goal)) in
      let symmetry = app (global env sigma "Coq.Init.Logic.eq_sym") [a;x;y;equality] in
      app (global env sigma "Coq.Init.Logic.eq_ind") [a;y;predicate;proof;x;symmetry] in
  let changed = List.fold_left (fun target (_,x,y,_,_) ->
    bz sigma (Termops.replace_term !sigma x y target)) goal rules in
  if EConstr.eq_constr !sigma changed goal then raise Not_found;
  normalize goal rules

and normalized_evidence env sigma goal choices =
  let equations = List.rev (context_equations env sigma choices) in
  let rec candidates = function
    | [] -> raise Not_found
    | evidence::rest ->
      match attempt sigma (fun () ->
        let ty = bz sigma (typ env sigma evidence) in
        if not (ESorts.is_prop !sigma (Retyping.get_sort_of env !sigma ty)) then raise Not_found;
        (match EConstr.kind !sigma ty with Constr.Prod _ -> raise Not_found | _ -> ());
        let rec normalize ty proof pending =
          match attempt sigma (fun () -> unify env sigma ty goal;proof) with
          | Some proof -> proof
          | None ->
            let rec rewrite before = function
              | [] -> raise Not_found
              | (a,x,y,equality,_ as item)::after ->
                let changed = bz sigma (Termops.replace_term !sigma x y ty) in
                if EConstr.eq_constr !sigma changed ty then rewrite (item::before) after else
                let predicate = mkLambda (anonymous,a,
                  Termops.replace_term !sigma (lift 1 x) (mkRel 1) (lift 1 ty)) in
                let transported = app (global env sigma "Coq.Init.Logic.eq_ind") [a;x;predicate;proof;y;equality] in
                normalize changed transported (List.rev_append before after) in
            rewrite [] pending in
        (* An equality cannot be transported along itself: that only yields a
           trivial equation and hides the rewriting it needs. *)
        let identity = evidence_identity env sigma evidence in
        normalize ty evidence (List.filter (fun (_,_,_,_,id) -> id <> identity) equations)) with
      | Some proof -> proof | None -> candidates rest in
  match attempt sigma (fun () -> candidates choices) with
  | Some proof -> proof
  | None -> aligned_evidence env sigma goal choices

(* The goal and the evidence can name equal values differently, and no single
   rewriting of the evidence yields the goal. Rewrite both to the normal form
   of the equations in the context. *)
and aligned_evidence env sigma goal choices =
  let expected = statement_head env sigma goal in
  (match expected with Rigid _ -> () | _ -> raise Not_found);
  if is_global sigma "Coq.Init.Logic.eq" goal then raise Not_found;
  let available = List.filter (fun evidence ->
    let ty = typ env sigma evidence in
    (match EConstr.kind !sigma ty with Constr.Prod _ -> false | _ -> true) &&
    compatible_heads (statement_head env sigma ty) expected &&
    ESorts.is_prop !sigma (Retyping.get_sort_of env !sigma ty)) choices in
  if available = [] then raise Not_found;
  (* An unresolved witness keeps its own context. *)
  let rec replace x y term =
    if EConstr.eq_constr !sigma term x then y else
    match EConstr.kind !sigma term with
    | Constr.Evar _ -> term
    | _ -> EConstr.map_with_binders !sigma (fun (x,y) -> lift 1 x,lift 1 y)
        (fun (x,y) term -> replace x y term) (x,y) term in
  let abstract a x term = mkLambda (anonymous,a,replace (lift 1 x) (mkRel 1) (lift 1 term)) in
  let eq_ind = global env sigma "Coq.Init.Logic.eq_ind" in
  let forward rules ty proof = List.fold_left (fun (ty,proof) (a,x,y,equality) ->
    let changed = replace x y ty in
    if EConstr.eq_constr !sigma changed ty then ty,proof else
    changed,app eq_ind [a;x;abstract a x ty;proof;y;equality]) (ty,proof) rules in
  let rules = List.fold_left (fun rules (a,x,y,equality,_) ->
    let ty,proof = forward rules (eq env sigma a x y) equality in
    let _,parts = head sigma ty in
    match parts with
    | [a;x;y] when not (EConstr.eq_constr !sigma x y) -> rules @ [a,x,y,proof]
    | _ -> rules) [] (context_equations env sigma choices) in
  if rules = [] then raise Not_found;
  let target,steps = List.fold_left (fun (term,steps) (a,x,y,equality) ->
    let changed = replace x y term in
    if EConstr.eq_constr !sigma changed term then term,steps else
    changed,(a,x,y,equality,abstract a x term) :: steps) (goal,[]) rules in
  let found = List.find_map (fun evidence -> attempt sigma (fun () ->
    let ty,proof = forward rules (bz sigma (typ env sigma evidence)) evidence in
    unify env sigma ty target;
    let proof = List.fold_left (fun proof (a,x,y,equality,predicate) ->
      let symmetry = app (global env sigma "Coq.Init.Logic.eq_sym") [a;x;y;equality] in
      app eq_ind [a;y;predicate;proof;x;symmetry]) proof steps in
    sigma := Typing.check env !sigma proof goal;
    proof)) available in
  match found with Some proof -> proof | None -> raise Not_found

and enrich_equalities ~depth env sigma goal choices =
  let rec equations = function
    | [] -> raise Not_found
    | equation::rest ->
      let et = bz sigma (typ env sigma equation) in
      if not (is_global sigma "Coq.Init.Logic.eq" et) then equations rest else
      let _,args = head sigma et in
      match args with [a;x;y] ->
        let rec hypotheses = function
          | [] -> equations rest
          | hypothesis::others ->
            let ht = bz sigma (typ env sigma hypothesis) in
            let eligible = not (is_global sigma "Coq.Init.Logic.eq" ht) &&
              (match EConstr.kind !sigma ht with Constr.Prod _ -> false | _ -> true) &&
              ESorts.is_prop !sigma (Retyping.get_sort_of env !sigma ht) in
            let rewritten = if eligible then bz sigma (Termops.replace_term !sigma x y ht) else ht in
            if EConstr.eq_constr !sigma (bz sigma ht) rewritten ||
              List.exists (fun local -> match attempt sigma (fun () -> unify env sigma (typ env sigma local) rewritten) with Some () -> true | None -> false) choices
            then hypotheses others else
            match attempt sigma (fun () ->
              let predicate = mkLambda (anonymous,a,
                Termops.replace_term !sigma (lift 1 x) (mkRel 1) (lift 1 ht)) in
              let transported = app (global env sigma "Coq.Init.Logic.eq_ind") [a;x;predicate;hypothesis;y;equation] in
              ignore (typ env sigma transported);
              app (lambda env sigma anonymous rewritten (fun inner ->
                prove ~depth:(depth+1) inner sigma (lift 1 goal))) [transported]) with
            | Some proof -> proof | None -> hypotheses others in
        hypotheses choices
      | _ -> equations rest in
  equations choices

and checker_evidence ?(enrich=true) ~depth env sigma goal choices =
  let rec find = function
    | [] -> raise Not_found
    | hypothesis::rest ->
      let result = attempt sigma (fun () ->
        let ht = bz sigma (typ env sigma hypothesis) in
        if not (is_global sigma "Coq.Init.Logic.eq" ht) then raise Not_found;
        let _,eqargs = head sigma ht in
        let check,result = match eqargs with [_;c;r] -> c,r | _ -> raise Not_found in
        let check,result,hypothesis =
          let ch,cs = head sigma check in
          if is_global sigma "QuickChick.Decidability.negbOpt" ch then
            match cs with [original] ->
              let _,rs = head sigma result in
              (match rs with [_;boolean] ->
                let proof = app (dp env sigma "negbOpt_some") [original;boolean;hypothesis] in
                let ty = bz sigma (typ env sigma proof) in
                let _,args = head sigma ty in
                (match args with [_;_;normalized] -> original,normalized,proof | _ -> raise Not_found)
              | _ -> raise Not_found)
            | _ -> raise Not_found
          else check,result,hypothesis in
        if not (is_global sigma "Coq.Init.Datatypes.Some" result) then raise Not_found;
        let _,values = head sigma result in
        let boolean = match values with [_;b] -> b | _ -> raise Not_found in
        let boolean_type = global env sigma "Coq.Init.Datatypes.bool" in
        unify env sigma (typ env sigma boolean) boolean_type;
        let rec classify = function
          | [] -> raise Not_found
          | (positive,name)::alternatives ->
            let truth = global env sigma name in
            let expected = eq env sigma boolean_type boolean truth in
            let evidence = if EConstr.eq_constr !sigma boolean truth then Some (refl env sigma boolean_type truth)
              else match List.find_opt (fun local -> match attempt sigma (fun () -> unify env sigma (typ env sigma local) expected) with
                | Some () -> true | None -> false) choices with
              | Some proof -> Some proof
              | None ->
                let bh,bs = head sigma boolean in
                if is_global sigma "Coq.Init.Datatypes.negb" bh then
                  (match bs with [original] ->
                    let opposite = bz sigma (delta env sigma (app bh [truth])) in
                    let expected = eq env sigma boolean_type original opposite in
                    (match List.find_opt (fun local -> match attempt sigma (fun () -> unify env sigma (typ env sigma local) expected) with
                      | Some () -> true | None -> false) choices with
                    | Some proof -> Some (app (global env sigma "Coq.Init.Logic.f_equal")
                        [boolean_type;boolean_type;bh;original;opposite;proof])
                    | None -> None)
                  | _ -> None)
                else None in
            match evidence with Some equality -> positive,truth,equality | None -> classify alternatives in
        let positive,truth,equality = classify [true,"Coq.Init.Datatypes.true";false,"Coq.Init.Datatypes.false"] in
        let option_bool = app (global env sigma "Coq.Init.Datatypes.option") [boolean_type] in
        let some = app (global env sigma "Coq.Init.Datatypes.Some") [boolean_type] in
        let mapped = app (global env sigma "Coq.Init.Logic.f_equal") [boolean_type;option_bool;some;boolean;truth;equality] in
        let normalized_hypothesis = app (global env sigma "Coq.Init.Logic.eq_trans")
          [option_bool;check;result;app some [truth];hypothesis;mapped] in
        let ch,args = head sigma check in
        let proof = if is_global sigma "QuickChick.Decidability.decOpt" ch then
          match args with [proposition;dictionary;fuel] ->
            let class_name,method_name = if positive then "DecOptSoundPos","sound" else "DecOptSoundNeg","sound_neg" in
            let contract = app (global env sigma ("QuickChick.CheckerProofs." ^ class_name)) [proposition;dictionary] in
            (match attempt sigma (fun () ->
              let state,evidence = Typeclasses.resolve_one_typeclass env !sigma contract in sigma := state; evidence) with
            | Some evidence -> app (global env sigma ("QuickChick.CheckerProofs." ^ method_name))
                [proposition;dictionary;evidence;fuel;normalized_hypothesis]
            | None ->
              let p,certificate = match attempt sigma (fun () -> checker_certificate env sigma check) with
                | Some result -> result
                | None -> fail ("missing " ^ class_name ^ " for exact checker dictionary " ^ show env sigma dictionary) in
              unify env sigma p proposition;
              if positive then app certificate [normalized_hypothesis]
              else let nf = prove ~depth:(depth+1) env sigma (app (dp env sigma "CheckNoFalse") [check]) in
                app (dp env sigma "check_nofalse_sound_neg") [proposition;check;nf;normalized_hypothesis])
          | _ -> raise Not_found
        else if positive then
          let _,certificate = checker_certificate env sigma check in app certificate [normalized_hypothesis]
        else
          let proposition,_ = checker_certificate env sigma check in
          let nf = prove ~depth:(depth+1) env sigma (app (dp env sigma "CheckNoFalse") [check]) in
          app (dp env sigma "check_nofalse_sound_neg") [proposition;check;nf;normalized_hypothesis] in
        match attempt sigma (fun () -> unify env sigma (typ env sigma proof) goal;proof) with
        | Some proof -> proof | None ->
          if not enrich then raise Not_found;
          let proposition = typ env sigma proof in
          let already = List.exists (fun local -> match attempt sigma (fun () -> unify env sigma (typ env sigma local) proposition) with
            | Some () -> true | None -> false) choices in
          if already then raise Not_found;
          app (lambda env sigma anonymous proposition (fun inner ->
            prove ~depth:(depth+1) inner sigma (lift 1 goal))) [proof]) in
      match result with Some proof -> proof | None -> find rest in
  find choices

and contract_candidates env sigma =
  List.map (fun (_,proof,_,scope) -> lift (Environ.nb_rel env - scope) proof) !recursive_certificates @
  List.map (fun (_,name) -> global env sigma name) !certificates

and checker_certificate env sigma check =
  match known_certificate ~tag:"CheckSafe" env sigma check with
  | Some proof ->
    let ty = bz sigma (typ env sigma proof) in
    let _,args = head sigma ty in
    (match args with [p;source] -> unify env sigma source check;ignore (closed env sigma proof);p,proof
     | _ -> raise Not_found)
  | None ->
    let normalized = bz sigma (trace_normalize sigma check) in
    let h,_ = head sigma normalized in
    let reducible = is_global sigma "QuickChick.Decidability.decOpt" h ||
      (match EConstr.kind !sigma h with Constr.Case _ | Constr.Proj _ -> true | _ -> false) in
    if not reducible then raise Not_found;
    let reduced = delta env sigma normalized in
    if EConstr.eq_constr !sigma normalized reduced then raise Not_found;
    checker_certificate env sigma reduced

and positive_check_contract ~depth env sigma check =
  match attempt sigma (fun () -> checker_certificate env sigma check) with
  | Some result -> result
  | None ->
    let h,args = head sigma check in
    if is_global sigma "QuickChick.Decidability.negbOpt" h then
      (match args with [source] ->
        (match attempt sigma (fun () -> checker_certificate env sigma source) with
        | Some (p,_) ->
          let nf = prove ~depth:(depth+1) env sigma (app (dp env sigma "CheckNoFalse") [source]) in
          app (global env sigma "Coq.Init.Logic.not") [p],
            app (dp env sigma "check_safe_negb_nofalse") [p;source;nf]
        | None ->
        let h,args = head sigma source in
        if not (is_global sigma "QuickChick.Decidability.decOpt" h) then fail "negative derived checker requires a negative contract";
        (match args with [p;dictionary;fuel] ->
          let contract = app (global env sigma "QuickChick.CheckerProofs.DecOptSoundNeg") [p;dictionary] in
          let state,evidence = Typeclasses.resolve_one_typeclass env !sigma contract in sigma := state;
          app (global env sigma "Coq.Init.Logic.not") [p],
            app (dp env sigma "check_safe_negb_dec") [p;dictionary;evidence;fuel]
        | _ -> raise Not_found))
      | _ -> raise Not_found)
    else if is_global sigma "QuickChick.Decidability.decOpt" h then
      (match args with [p;dictionary;fuel] ->
        let contract = app (global env sigma "QuickChick.CheckerProofs.DecOptSoundPos") [p;dictionary] in
        let state,evidence = Typeclasses.resolve_one_typeclass env !sigma contract in sigma := state;
        p,app (global env sigma "QuickChick.CheckerProofs.sound") [p;dictionary;evidence;fuel]
      | _ -> raise Not_found)
    else fail ("unsupported positive checker dependency: " ^ show env sigma check)

and rewrite_goal ~depth env sigma goal choices =
  match attempt sigma (fun () -> rewrite_known ~depth env sigma goal choices) with
  | Some proof -> proof | None -> split_case ~depth env sigma goal

and rewrite_known ~depth env sigma goal choices =
  let rec select = function
    | [] -> raise Not_found
    | h :: rest ->
      let ht = bz sigma (typ env sigma h) in
      if not (is_global sigma "Coq.Init.Logic.eq" ht) then select rest else
      let _, args = head sigma ht in
      match args with [a;x;y] ->
        let identity = match EConstr.kind !sigma h with
          | Constr.Rel index -> "rel:" ^ string_of_int (Environ.nb_rel env - index)
          | Constr.Var id -> "var:" ^ Id.to_string id
          | _ -> show env sigma h in
        if List.mem identity !used_equations then select rest else
        (match attempt sigma (fun () ->
          let rewritten = Termops.replace_term !sigma x y goal in
          if EConstr.eq_constr !sigma goal rewritten then raise Not_found;
          let saved = !used_equations in
          used_equations := identity :: saved;
          let proof = Fun.protect ~finally:(fun () -> used_equations := saved)
            (fun () -> prove ~depth:(depth+1) env sigma rewritten) in
          let predicate = mkLambda (anonymous,a,
            Termops.replace_term !sigma (lift 1 x) (mkRel 1) (lift 1 goal)) in
          let symmetry = app (global env sigma "Coq.Init.Logic.eq_sym") [a;x;y;h] in
          app (global env sigma "Coq.Init.Logic.eq_ind") [a;y;predicate;proof;x;symmetry]) with
        | Some p -> p | None -> select rest)
      | _ -> select rest in
  select choices

and prove_safe ~depth env sigma a p generator =
  let g = bz sigma (trace_normalize sigma generator) in
  let h, args = head sigma g in
  let call name args = proof_app env sigma (dp env sigma name) args in
  let child env a p g = prove ~depth:(depth+1) env sigma (safe env sigma a p g) in
  if is_global sigma "QuickChick.Generators.MkGen" h then
    (match args with [_;sampler] ->
      let body = match EConstr.kind !sigma sampler with
        | Constr.Lambda (_,_,body) -> (match EConstr.kind !sigma body with
            | Constr.Lambda (_,_,body) -> bz sigma body | _ -> raise Not_found)
        | _ -> raise Not_found in
      let rh,rs = head sigma body in
      if not (is_global sigma "QuickChick.Generators.run" rh) then fail "unsupported primitive sampler";
      (match rs with [_;source;n;r] when EConstr.eq_constr !sigma n (mkRel 2) && EConstr.eq_constr !sigma r (mkRel 1) ->
        if not (EConstr.Vars.noccurn !sigma 1 source && EConstr.Vars.noccurn !sigma 2 source) then fail "sampler depends on its ambient size/seed";
        let source = EConstr.Vars.substl [mkProp;mkProp] source in
        call "safe_run_eta" [a;p;source;child env a p source]
      | _ -> fail "unsupported sampled operation")
    | _ -> assert false)
  else if is_global sigma "QuickChick.Generators.returnGen" h then
    match args with [_;value] ->
      if is_global sigma "Coq.Init.Datatypes.None" value then call "safe_fail" [a;p]
      else let _, vs = head sigma value in
      (match vs with [_;x] -> call "safe_ret" [a;p;x;prove ~depth:(depth+1) env sigma (app p [x])]
      | _ -> fail "returnGen is not option-valued")
    | _ -> assert false
  else if is_global sigma "QuickChick.Generators.thunkGen" h then
    match args with [_;thunk] ->
      let unit = global env sigma "Coq.Init.Datatypes.tt" in
      let body = bz sigma (trace_normalize sigma (app thunk [unit])) in
      let proof () = child env a p body in
      let evidence = if is_global sigma "QuickChick.DerivedProofs.backtrack_pair" body then proof ()
        else with_leaf_rule proof in
      call "safe_thunkGen" [a;p;thunk;evidence]
    | _ -> assert false
  else if is_global sigma "QuickChick.DerivedProofs.backtrack_pair" h then
    match args with [_;wl;wr;gl;gr] ->
      let unit = global env sigma "Coq.Init.Datatypes.tt" in
      let left_proof = child env a p (app gl [unit]) in
      let right_proof = child env a p (app gr [unit]) in
      call "safe_backtrack_pair" [a;p;wl;wr;gl;gr;left_proof;right_proof]
    | _ -> assert false
  else if is_global sigma "QuickChick.Generators.bindGen" h then
    match args with [domain;_;source;k] ->
      let mapped = attempt ~label:"option-map" sigma (fun () ->
        let _,domains = head sigma domain in
        if not (is_global sigma "Coq.Init.Datatypes.option" domain) then raise Not_found;
        let input_type = match domains with [ty] -> ty | _ -> raise Not_found in
        let map = match EConstr.kind !sigma k with
          | Constr.Lambda (_,_,body) ->
            let rh,rs = head sigma body in
            if not (is_global sigma "QuickChick.Generators.returnGen" rh) then raise Not_found;
            let value = match rs with [_;value] -> value | _ -> raise Not_found in
            let mh,ms = head sigma value in
            if not (is_global sigma "Coq.Init.Datatypes.option_map" mh) then raise Not_found;
            (match ms with [_;_;mapping;input] when EConstr.eq_constr !sigma input (mkRel 1) ->
              if not (EConstr.Vars.noccurn !sigma 1 mapping) then raise Not_found;
              EConstr.Vars.subst1 (mkProp) mapping
            | _ -> raise Not_found)
          | _ -> raise Not_found in
        let q,evidence = source_certificate ~depth env sigma input_type source in
        let continuation = lambda env sigma anonymous input_type (fun inner ->
          lambda inner sigma anonymous (app (lift 1 q) [mkRel 1]) (fun inner ->
            prove ~depth:(depth+1) inner sigma (app (lift 2 p) [app (lift 2 map) [mkRel 2]]))) in
        call "safe_option_map" [input_type;a;q;p;source;map;evidence;continuation]) in
      (match mapped with Some proof -> proof | None ->
        let continuation = lambda env sigma anonymous domain (fun inner ->
          child inner (lift 1 a) (lift 1 p) (app (lift 1 k) [mkRel 1])) in
        call "safe_bindGen" [domain;a;p;source;k;continuation])
    | _ -> assert false
  else if is_global sigma "QuickChick.Generators.bindGenOpt" h then
    match args with [domain;_;source;k] ->
      let q, evidence = source_certificate ~depth env sigma domain source in
      let continuation = lambda env sigma anonymous domain (fun inner ->
        let hyp = app (lift 1 q) [mkRel 1] in
        lambda inner sigma anonymous hyp (fun inner ->
          child inner (lift 2 a) (lift 2 p) (app (lift 2 k) [mkRel 2]))) in
      call "safe_bindGenOpt" [domain;a;p;q;source;k;evidence;continuation]
    | _ -> assert false
  else
    match known_certificate env sigma g with
    | Some evidence -> unify env sigma (typ env sigma evidence) (safe env sigma a p g); evidence
    | None ->
      let reduced = delta env sigma g in
      if not (EConstr.eq_constr !sigma g reduced) then
        with_family env sigma g (fun () -> child env a p reduced)
      else split_case ~depth env sigma (safe env sigma a p g)

and prove_check ~depth env sigma p check =
  let check = bz sigma (trace_normalize sigma check) in
  let h,args = head sigma check in
  let call name args = proof_app env sigma (dp env sigma name) args in
  let target = call "CheckSafe" [p;check] in
  let child env p check = prove ~depth:(depth+1) env sigma (app (dp env sigma "CheckSafe") [p;check]) in
  if is_global sigma "Coq.Init.Datatypes.None" h then call "check_safe_none" [p]
  else if is_global sigma "Coq.Init.Datatypes.Some" h then
    (match args with [_;b] ->
      if is_global sigma "Coq.Init.Datatypes.true" b then call "check_safe_true" [p;prove ~depth:(depth+1) env sigma p]
      else if is_global sigma "Coq.Init.Datatypes.false" b then call "check_safe_false" [p]
      else let reduced = delta env sigma b in
        if not (EConstr.eq_constr !sigma b reduced) then
          child env p (app (global env sigma "Coq.Init.Datatypes.Some") [global env sigma "Coq.Init.Datatypes.bool";reduced])
        else split_case ~depth env sigma target
    | _ -> assert false)
  else if is_global sigma "QuickChick.Decidability.andBind" h then
    (match args with [c;k] ->
      let q,evidence = positive_check_contract ~depth env sigma c in
      let continuation = lambda env sigma anonymous q (fun inner -> child inner (lift 1 p) (lift 1 k)) in
      call "check_safe_andBind" [p;q;c;k;evidence;continuation]
    | _ -> assert false)
  else if is_global sigma "QuickChick.Decidability.checker_backtrack" h then
    (match args with [branches] ->
      let rec compose branches =
        let bh,bs = head sigma (bz sigma branches) in
        if is_global sigma "Coq.Init.Datatypes.nil" bh then call "check_safe_backtrack_nil" [p]
        else match bs with [_;first;rest] ->
          let first_proof = with_leaf_rule (fun () -> child env p (app first [global env sigma "Coq.Init.Datatypes.tt"])) in
          let rest_proof = compose rest in
          call "check_safe_backtrack_cons" [p;first;rest;first_proof;rest_proof]
        | _ -> fail ("unsupported checker alternative list: " ^ show env sigma branches) in
      compose branches
    | _ -> assert false)
  else if is_global sigma "QuickChick.Enumerators.enumerating" h then
    (match args with [a;e;k;n] ->
      let continuation = lambda env sigma anonymous a (fun inner -> child inner (lift 1 p) (app (lift 1 k) [mkRel 1])) in
      call "check_safe_enum" [a;p;e;k;n;continuation]
    | _ -> assert false)
  else if is_global sigma "QuickChick.Enumerators.enumeratingOpt" h then
    (match args with [a;e;k;n] ->
      let q,evidence = source_certificate ~depth env sigma a e in
      let continuation = lambda env sigma anonymous a (fun inner ->
        lambda inner sigma anonymous (app (lift 1 q) [mkRel 1]) (fun inner ->
          child inner (lift 2 p) (app (lift 2 k) [mkRel 2]))) in
      call "check_safe_enum_opt" [a;p;q;e;k;n;evidence;continuation]
    | _ -> assert false)
  else
    match attempt sigma (fun () -> rewrite_known ~depth env sigma target (local_terms env)) with
    | Some proof -> proof
    | None -> match attempt sigma (fun () ->
      let _,proof = checker_certificate env sigma check in
      unify env sigma (typ env sigma proof) target;proof) with
    | Some proof -> proof
    | None -> let reduced = delta env sigma check in
      if not (EConstr.eq_constr !sigma check reduced) then with_family env sigma check (fun () -> child env p reduced)
      else split_case ~depth env sigma target

and prove_nofalse ~depth env sigma check =
  let check = bz sigma (trace_normalize sigma check) in let h,args = head sigma check in
  let target = app (dp env sigma "CheckNoFalse") [check] in
  let child c = prove ~depth:(depth+1) env sigma (app (dp env sigma "CheckNoFalse") [c]) in
  let rec attach = function
    | [] -> None
    | value::rest -> match attempt sigma (fun () ->
        if not (has_contract sigma "CheckNoFalse" (typ env sigma value)) then raise Not_found;
        let proof,_ = instantiate env sigma value [] in
        unify env sigma (typ env sigma proof) target;closed env sigma proof) with
      | Some proof -> Some proof | None -> attach rest in
  match attach (contract_candidates env sigma) with
  | Some proof -> proof
  | None ->
  if is_global sigma "Coq.Init.Datatypes.None" h then dp env sigma "check_nofalse_none"
  else if is_global sigma "Coq.Init.Datatypes.Some" h then
    (match args with [_;b] when is_global sigma "Coq.Init.Datatypes.true" b -> dp env sigma "check_nofalse_true"
    | _ -> raise Not_found)
  else if is_global sigma "QuickChick.Enumerators.enumeratingOpt" h then
    (match args with [a;e;k;n] ->
      let eh,es = head sigma e in
      if is_global sigma "QuickChick.Enumerators.enumIncomplete" eh then
        (match es with [_;source] -> app (dp env sigma "check_nofalse_incomplete") [a;source;k;n] | _ -> raise Not_found)
      else raise Not_found
    | _ -> raise Not_found)
  else if is_global sigma "QuickChick.Decidability.checker_backtrack" h then
    (match args with [branches] ->
      let rec compose branches =
        let _,bs = head sigma (bz sigma branches) in
        match bs with [_;first;rest] ->
          (match attempt sigma (fun () -> app (dp env sigma "check_nofalse_backtrack_left")
            [first;rest;child (app first [global env sigma "Coq.Init.Datatypes.tt"])]) with
          | Some proof -> proof
          | None -> app (dp env sigma "check_nofalse_backtrack_right") [first;rest;compose rest])
        | _ -> raise Not_found in compose branches
    | _ -> raise Not_found)
  else
    match attempt sigma (fun () -> rewrite_known ~depth env sigma target (local_terms env)) with
    | Some proof -> proof
    | None -> let reduced = delta env sigma check in
      if not (EConstr.eq_constr !sigma check reduced) then child reduced
      else split_case ~depth env sigma target

and prove_enum ~depth env sigma a p enumeration =
  let e = bz sigma (trace_normalize sigma enumeration) in let h,args = head sigma e in
  let call name args = proof_app env sigma (dp env sigma name) args in
  let child env a p e = prove ~depth:(depth+1) env sigma (app (dp env sigma "EnumSafe") [a;p;e]) in
  if is_global sigma "QuickChick.Enumerators.MkEnum" h then
    (match args with [_;sampler] ->
      let body = match EConstr.kind !sigma sampler with Constr.Lambda (_,_,body) -> bz sigma body | _ -> raise Not_found in
      let rh,rs = head sigma body in
      if not (is_global sigma "QuickChick.Enumerators.run" rh) then fail "unsupported primitive enumeration";
      (match rs with [_;source;n] when EConstr.eq_constr !sigma n (mkRel 1) ->
        if not (EConstr.Vars.noccurn !sigma 1 source) then fail "enumerator depends on ambient size";
        let source = EConstr.Vars.subst1 mkProp source in
        call "enum_safe_run_eta" [a;p;source;child env a p source]
      | _ -> fail "unsupported enumeration operation")
    | _ -> assert false)
  else if is_global sigma "QuickChick.Enumerators.returnEnum" h then
    (match args with [_;value] ->
      if is_global sigma "Coq.Init.Datatypes.None" value then call "enum_safe_none" [a;p]
      else let _,vs = head sigma value in
      (match vs with [_;x] -> call "enum_safe_ret" [a;p;x;prove ~depth:(depth+1) env sigma (app p [x])]
       | _ -> fail "returnEnum is not option-valued")
    | _ -> assert false)
  else if is_global sigma "QuickChick.Enumerators.bindEnum" h then
    (match args with [domain;_;source;k] ->
      let continuation = lambda env sigma anonymous domain (fun inner ->
        child inner (lift 1 a) (lift 1 p) (app (lift 1 k) [mkRel 1])) in
      call "enum_safe_bind" [domain;a;p;source;k;continuation]
    | _ -> assert false)
  else if is_global sigma "QuickChick.Producer.bindOpt" h then
    (match List.rev args with k::source::_::_::rest ->
      let domain = List.nth args (List.length args - 4) in
      let q,evidence = source_certificate ~depth env sigma domain source in
      let continuation = lambda env sigma anonymous domain (fun inner ->
        lambda inner sigma anonymous (app (lift 1 q) [mkRel 1]) (fun inner ->
          child inner (lift 2 a) (lift 2 p) (app (lift 2 k) [mkRel 2]))) in
      call "enum_safe_bind_opt" [domain;a;p;q;source;k;evidence;continuation]
    | _ -> assert false)
  else if is_global sigma "QuickChick.Enumerators.enumerate" h then
    (match args with [_;branches] ->
      let rec compose branches =
        let bh,bs = head sigma (bz sigma branches) in
        if is_global sigma "Coq.Init.Datatypes.nil" bh then call "enum_safe_enumerate_nil" [a;p]
        else match bs with [_;first;rest] ->
          let first_proof = with_leaf_rule (fun () -> child env a p first) in
          let rest_proof = compose rest in
          call "enum_safe_enumerate_cons" [a;p;first;rest;first_proof;rest_proof]
        | _ -> fail "unsupported enumerator alternatives" in compose branches
    | _ -> assert false)
  else
    let matched = attempt sigma (fun () ->
      let _,proof = source_certificate ~depth env sigma a e in
      unify env sigma (typ env sigma proof) (call "EnumSafe" [a;p;e]);proof) in
    match matched with Some proof -> proof | None ->
      let reduced = delta env sigma e in
      if not (EConstr.eq_constr !sigma e reduced) then with_family env sigma e (fun () -> child env a p reduced)
      else split_case ~depth env sigma (call "EnumSafe" [a;p;e])

and known_certificate ?(tag="") env sigma g =
  let h,args = head sigma (bz sigma g) in
  let from_constant constant arguments =
    let recursive = List.find_opt (fun (source,_,_,_) -> Constant.CanOrd.equal constant source) !recursive_certificates in
    match recursive with
    | Some (_,proof,fuel,scope) when arguments <> [] &&
        EConstr.eq_constr !sigma (List.hd arguments) (lift (Environ.nb_rel env - scope) fuel) ->
        Some (app (lift (Environ.nb_rel env - scope) proof) (List.tl arguments))
    | _ -> match List.find_opt (fun (_,name) ->
        tag = "" || has_contract sigma tag (typ env sigma (global env sigma name))) (find_certificates constant) with
      | Some (_,proof) -> Some (app (global env sigma proof) arguments)
      | None -> None in
  match EConstr.kind !sigma h with
  | Constr.Const (constant,_) ->
      (match find_sized constant,args with
      | Some (_,raw),size::inputs ->
          from_constant raw (app (global env sigma "Coq.Init.Datatypes.S") [size] :: size :: size :: inputs)
      | _ -> from_constant constant args)
  | Constr.Fix ((_,selected),(names,_,_)) ->
      let identity = Array.map Context.binder_name names in
      let candidate = List.find_opt (fun (constant,_,_,_) ->
        let state,value = Evd.fresh_global env !sigma (GlobRef.ConstRef constant) in sigma := state;
        (* Only expose the raw Fix head. Strong normalization here traverses
           every body in the mutual group for every candidate lookup. *)
        let value = match EConstr.kind !sigma value with
          | Constr.Const (c,u) ->
            of_constr (Environ.constant_value_in env (c,EInstance.kind !sigma u))
          | _ -> raise Not_found in
        let value = Reductionops.whd_betaiotazeta env !sigma value in
        match EConstr.kind !sigma value with
        | Constr.Fix ((_,index),(other,_,_)) -> index = selected && Array.map Context.binder_name other = identity
        | _ -> false) !recursive_certificates in
      (match candidate with Some (constant,_,_,_) -> from_constant constant args | None -> None)
  | _ -> None

and source_certificate ~depth env sigma a g =
  (* Generator conversion alone does not identify the scheduled predicate:
     two different families may both reduce to None. Preserve the exact raw
     family, sized wrapper, or native mutual-Fix arm before any unfolding. *)
  match known_certificate env sigma g with
  | Some proof ->
      let ty = bz sigma (typ env sigma proof) in
      if not (is_global sigma "QuickChick.DerivedProofs.Safe" ty || is_global sigma "QuickChick.DerivedProofs.EnumSafe" ty)
      then fail "wrong certificate contract for producer family";
      let _,args = head sigma ty in
      (match args with [domain;p;source] ->
        unify env sigma domain a;unify env sigma source g;
        ignore (closed env sigma proof);p,proof
      | _ -> assert false)
  | None ->
      let g = bz sigma (trace_normalize sigma g) in
      let h,args = head sigma g in
      if is_global sigma "QuickChick.Enumerators.enumIncomplete" h then
        (match args with [_;source] ->
          let q = mkLambda (anonymous,a,global env sigma "Coq.Init.Logic.True") in
          q,app (dp env sigma "enum_safe_incomplete") [a;source]
        | _ -> assert false)
      else if is_global sigma "QuickChick.Generators.returnGen" h || is_global sigma "QuickChick.Enumerators.returnEnum" h then
        let lemma = if is_global sigma "QuickChick.Generators.returnGen" h then "safe_ret" else "enum_safe_ret" in
        match args with [_;value] ->
          if is_global sigma "Coq.Init.Datatypes.None" value then
            let q = mkLambda (anonymous,a,global env sigma "Coq.Init.Logic.False") in
            q,app (dp env sigma (if lemma = "safe_ret" then "safe_fail" else "enum_safe_none")) [a;q]
          else let _,values = head sigma value in
          (match values with [_;x] ->
            let q = mkLambda (anonymous,a,eq env sigma (lift 1 a) (mkRel 1) (lift 1 x)) in
            q,app (dp env sigma lemma) [a;q;x;refl env sigma a x]
          | _ -> fail "unsupported optional source")
        | _ -> assert false
      else let reduced = delta env sigma g in
      if EConstr.eq_constr !sigma reduced g then
        fail ("no Soundness certificate for exact optional source family: " ^ show env sigma g)
      else source_certificate ~depth:(depth+1) env sigma a reduced

and prune_case ~depth env sigma goal scrutinee =
  (* Use input-match equalities before enumerating a computed case. Otherwise
     a cast of an already known constructor creates many impossible branches. *)
  let equations = List.rev (context_equations env sigma (local_terms env)) in
  let rec reduce target observed equations =
    let value = whd env sigma observed in
    let h,_ = head sigma value in
    match EConstr.kind !sigma h with
    | Constr.Construct _ ->
      let reduced = bz sigma (Termops.replace_term !sigma observed value target) in
      if EConstr.eq_constr !sigma target reduced then raise Not_found;
      prove ~depth:(depth+1) env sigma reduced
    | _ -> match equations with
      | [] -> raise Not_found
      | (a,x,y,equality,_)::rest ->
        let variable = match EConstr.kind !sigma x with Constr.Rel _ | Constr.Var _ -> true | _ -> false in
        let changed = if variable then bz sigma (Termops.replace_term !sigma x y observed) else observed in
        if EConstr.eq_constr !sigma changed observed then reduce target observed rest else
        let rewritten = bz sigma (Termops.replace_term !sigma x y target) in
        let proof = reduce rewritten changed rest in
        let predicate = mkLambda (anonymous,a,
          Termops.replace_term !sigma (lift 1 x) (mkRel 1) (lift 1 target)) in
        let symmetry = app (global env sigma "Coq.Init.Logic.eq_sym") [a;x;y;equality] in
        app (global env sigma "Coq.Init.Logic.eq_ind") [a;y;predicate;proof;x;symmetry] in
  let proof = reduce goal scrutinee equations in
  sigma := Typing.check env !sigma proof goal;
  proof

and split_case ~depth env sigma goal =
  let rec find outer term = match EConstr.kind !sigma term with
    | Constr.Case (ci,b,c,d,e,f,g) ->
      let block = Environ.lookup_mind (fst ci.Constr.ci_ind) env in
      let unindexed = block.Declarations.mind_packets.(snd ci.Constr.ci_ind).Declarations.mind_nrealargs = 0 in
      if outer && unindexed then Some (term,(ci,b,c,d,e,f,g)) else
      (match find outer f with Some inner -> Some inner | None -> Some (term,(ci,b,c,d,e,f,g)))
    | Constr.Lambda _ | Constr.Prod _ | Constr.Fix _ | Constr.CoFix _ -> None
    | _ ->
      let result = ref None in
      EConstr.iter !sigma (fun part -> if !result = None then result := find outer part) term;
      !result in
  let original = find false goal in
  let preferred = find true goal in
  (* A computed bool/option result needs only its own branches. Splitting its
     input first duplicates a large source datatype at every guard. Keep the
     original dependency-ordered path as a transactional fallback. *)
  let preferred = match preferred,original with
    | Some (selected,case),Some (previous,_) when not (EConstr.eq_constr !sigma selected previous) ->
      attempt ~label:"computed-outer" sigma (fun () -> measure "outer_case" (fun () ->
        let proof = split_case_at ~depth env sigma goal selected case in
        (* Branches have their ordinary goal checks already. Use the same
           inferred-result check as prove; closing the opaque theorem retains
           its full Typing.check and independent kernel declaration. *)
        let inferred = try Retyping.get_type_of ~lax:true env !sigma proof with
          | Retyping.RetypeError _ -> raise Not_found in
        measure "outer_goal_check" (fun () ->
          sigma := Typing.check_actual_type env !sigma (Environ.make_judge proof inferred) goal);
        proof))
    | _ -> None in
  match preferred with Some proof -> proof | None ->
  match original with
  | None -> (match attempt ~label:"empty-evidence" sigma (fun () -> eliminate_empty_evidence env sigma goal) with
    | Some proof -> proof
    | None -> fail ("unsupported leaf rule=" ^ (match !current_rule with None -> "none" | Some c -> Libnames.string_of_qualid (Nametab.shortest_qualid_of_global Id.Set.empty (GlobRef.ConstructRef c))) ^ " (no constructor/evidence): " ^ show env sigma goal ^ " context=" ^ String.concat "; " (List.map (fun h -> show env sigma h ^ " : " ^ show env sigma (typ env sigma h)) (local_terms env))))
  | Some (selected,case) -> split_case_at ~depth env sigma goal selected case

and split_case_at ~depth env sigma goal selected case =
    let ci,u,params,_,_,scrutinee,branches = EConstr.annotate_case env !sigma case in
    (* Executable guards must carry their exact dictionary contract even when
       the proposition could also be proved independently at the final leaf. *)
    if (is_global sigma "QuickChick.DerivedProofs.Safe" goal ||
        is_global sigma "QuickChick.DerivedProofs.EnumSafe" goal ||
        is_global sigma "QuickChick.DerivedProofs.CheckSafe" goal) &&
       (is_global sigma "QuickChick.Decidability.decOpt" scrutinee ||
        is_global sigma "QuickChick.Decidability.negbOpt" scrutinee) then
      ignore (positive_check_contract ~depth env sigma scrutinee);
    match attempt ~label:"computed-prune" sigma (fun () -> prune_case ~depth env sigma goal scrutinee) with
    | Some proof -> proof
    | None ->
    let block = Environ.lookup_mind (fst ci.Constr.ci_ind) env in
    if block.Declarations.mind_packets.(snd ci.Constr.ci_ind).Declarations.mind_nrealargs <> 0 then
      split_indexed_case ~depth env sigma goal case
    else
    let domain = whd env sigma (typ env sigma scrutinee) in
    let changed observed level =
      let lifted = lift level selected in
      match EConstr.kind !sigma lifted with
      | Constr.Case (ci,u,params,pred,iv,_,branches) ->
          mkCase (ci,u,params,pred,iv,observed,branches)
      | _ -> assert false in
    let branch_goal level observed =
      Termops.replace_term !sigma (lift level selected) (changed observed level) (lift level goal) in
    let predicate = mkLambda (anonymous,domain,
      mkProd (anonymous,eq env sigma (lift 1 domain) (lift 1 scrutinee) (mkRel 1),
        lift 1 (branch_goal 1 (mkRel 1)))) in
    let proof_branches = Array.mapi (fun index (context,_) ->
      let rec fields inner count arguments = function
        | [] ->
          let constructor = app (mkConstructU ((ci.Constr.ci_ind,index+1),u))
            (Array.to_list (Array.map (lift count) params) @ List.rev arguments) in
          let equality = eq inner sigma (lift count domain) (lift count scrutinee) constructor in
          lambda inner sigma anonymous equality (fun inner ->
            prove ~depth:(depth+1) inner sigma (lift 1 (branch_goal count constructor)))
        | Context.Rel.Declaration.LocalAssum (name,ty)::rest ->
          lambda inner sigma name ty (fun inner ->
            fields inner (count+1) (mkRel 1 :: List.map (lift 1) arguments) rest)
        | Context.Rel.Declaration.LocalDef (name,value,ty)::rest ->
          let inner' = EConstr.push_rel (Context.Rel.Declaration.LocalDef (name,value,ty)) inner in
          mkLetIn (name,value,ty,fields inner' (count+1) (List.map (lift 1) arguments) rest) in
      fields env 0 [] (List.rev context)) branches in
    let proof = mkCase (EConstr.contract_case env !sigma
      (ci,(predicate,Retyping.relevance_of_type env !sigma goal),Constr.NoInvert,scrutinee,proof_branches)) in
    app proof [refl env sigma domain scrutinee]

and split_indexed_case ~depth env sigma goal case =
  let ci,u,params,_,_,scrutinee,branches = EConstr.annotate_case env !sigma case in
  let scrutinee_type = whd env sigma (typ env sigma scrutinee) in
  let _,arguments = head sigma scrutinee_type in
  let indices = List.filteri (fun i _ -> i >= Array.length params) arguments in
  let variables = indices @ [scrutinee] in
  let is_variable term = match EConstr.kind !sigma term with Constr.Rel _ | Constr.Var _ -> true | _ -> false in
  if not (is_variable scrutinee) then
    split_indexed_computed ~depth env sigma goal case
  else begin
  if not (List.for_all is_variable indices) then fail "unsupported non-variable type indices";
  let depends domain variables = List.exists (fun variable ->
    Termops.count_occurrences !sigma variable domain > 0) variables in
  if Array.exists (fun param -> depends param indices) params then
    fail ("unsupported proof-input/index alias pattern (would require proof identity): " ^ show env sigma scrutinee);
  let rec unique = function [] -> true | x::xs ->
    not (List.exists (EConstr.eq_constr !sigma x) xs) && unique xs in
  if not (unique variables) then fail "non-independent indexed match inputs";
  let dependent = List.fold_left (fun selected variable ->
    if List.exists (EConstr.eq_constr !sigma variable) variables then selected
    else if depends (typ env sigma variable) (variables @ selected) then selected @ [variable]
    else selected) [] (List.rev (local_terms env)) in
  let abstract variable body = Termops.replace_term !sigma (lift 1 variable) (mkRel 1) (lift 1 body) in
  let generalized = List.fold_right (fun variable body ->
    mkProd (anonymous,typ env sigma variable,abstract variable body)) dependent goal in
  let predicate = List.fold_right (fun variable body ->
    mkLambda (anonymous,typ env sigma variable,abstract variable body)) variables generalized in
  ignore (typ env sigma predicate);
  let proof_branches = Array.mapi (fun index (context,_) ->
    let rec fields inner count arguments = function
      | [] ->
        let constructor = app (mkConstructU ((ci.Constr.ci_ind,index+1),u))
          (Array.to_list (Array.map (lift count) params) @ List.rev arguments) in
        let _,result_arguments = head sigma (whd inner sigma (typ inner sigma constructor)) in
        let result_indices = List.filteri (fun i _ -> i >= Array.length params) result_arguments in
        prove ~depth:(depth+1) inner sigma (app (lift count predicate) (result_indices @ [constructor]))
      | Context.Rel.Declaration.LocalAssum (name,ty)::rest ->
        lambda inner sigma name ty (fun inner -> fields inner (count+1)
          (mkRel 1 :: List.map (lift 1) arguments) rest)
      | Context.Rel.Declaration.LocalDef (name,value,ty)::rest ->
        let inner' = EConstr.push_rel (Context.Rel.Declaration.LocalDef (name,value,ty)) inner in
        mkLetIn (name,value,ty,fields inner' (count+1) (List.map (lift 1) arguments) rest) in
    fields env 0 [] (List.rev context)) branches in
  let proof = mkCase (EConstr.contract_case env !sigma
    (ci,(predicate,Retyping.relevance_of_type env !sigma generalized),Constr.NoInvert,scrutinee,proof_branches)) in
  app proof dependent
  end

and split_indexed_computed ~depth env sigma goal case =
  match attempt ~label:"indexed-cps" sigma (fun () -> cps_case ~depth env sigma goal case) with
  | Some proof -> proof
  | None ->
  (* An indexed result may have a wider index arity than its constructors.
     In that case an abstract index cannot be passed to a constructor, even
     though the concrete result is in Set. For transparent computations, split
     their underlying input match instead. This is conversion only: preserve
     the original executable and use ordinary branch equations for its inputs. *)
  let scrutinee = let _,_,_,_,_,subject,_ = case in subject in
  match attempt ~label:"computed-source" sigma (fun () ->
    let reduced = whd env sigma scrutinee in
    let h,_ = head sigma reduced in
    (match EConstr.kind !sigma h with Constr.Case _ -> () | _ -> raise Not_found);
    if EConstr.eq_constr !sigma scrutinee reduced then raise Not_found;
    let exposed = Termops.replace_term !sigma scrutinee reduced goal in
    prove ~depth:(depth+1) env sigma exposed) with
  | Some proof -> proof
  | None ->
  let ci,u,params,_,_,scrutinee,branches = EConstr.annotate_case env !sigma case in
  let scrutinee_type = whd env sigma (typ env sigma scrutinee) in
  let _,arguments = head sigma scrutinee_type in
  let indices = List.filteri (fun i _ -> i >= Array.length params) arguments in
  if not (List.for_all (fun term -> match EConstr.kind !sigma term with Constr.Rel _ | Constr.Var _ -> true | _ -> false) indices)
  then split_rigid_computed ~depth env sigma goal case else
  let depends domain variables = List.exists (fun variable -> Termops.count_occurrences !sigma variable domain > 0) variables in
  if Array.exists (fun parameter -> depends parameter indices) params then fail "computed proof/index parameter alias";
  let dependent = List.fold_left (fun selected variable ->
    if List.exists (EConstr.eq_constr !sigma variable) indices then selected
    else if depends (typ env sigma variable) (indices @ selected) then selected @ [variable]
    else selected) [] (List.rev (local_terms env)) in
  let abstract variable body = Termops.replace_term !sigma (lift 1 variable) (mkRel 1) (lift 1 body) in
  let selected = mkCase case in
  let changed = match EConstr.kind !sigma (lift 1 selected) with
    | Constr.Case (ci,u,params,p,iv,_,bs) -> mkCase (ci,u,params,p,iv,mkRel 1,bs)
    | _ -> assert false in
  let changed_goal = Termops.replace_term !sigma (lift 1 selected) changed (lift 1 goal) in
  let equality = eq env sigma (lift 1 scrutinee_type) (lift 1 scrutinee) (mkRel 1) in
  let statement = mkProd (anonymous,equality,lift 1 changed_goal) in
  let statement = List.fold_right (fun variable body ->
    mkProd (anonymous,lift 1 (typ env sigma variable),abstract (lift 1 variable) body)) dependent statement in
  let predicate = mkLambda (anonymous,scrutinee_type,statement) in
  let predicate = List.fold_right (fun index body ->
    mkLambda (anonymous,typ env sigma index,abstract index body)) indices predicate in
  ignore (typ env sigma predicate);
  let proof_branches = Array.mapi (fun index (context,_) ->
    let rec fields inner count arguments = function
      | [] ->
        let constructor = app (mkConstructU ((ci.Constr.ci_ind,index+1),u))
          (Array.to_list (Array.map (lift count) params) @ List.rev arguments) in
        let _,result_arguments = head sigma (whd inner sigma (typ inner sigma constructor)) in
        let result_indices = List.filteri (fun i _ -> i >= Array.length params) result_arguments in
        prove ~depth:(depth+1) inner sigma (app (lift count predicate) (result_indices @ [constructor]))
      | Context.Rel.Declaration.LocalAssum (name,ty)::rest ->
        lambda inner sigma name ty (fun inner -> fields inner (count+1) (mkRel 1::List.map (lift 1) arguments) rest)
      | Context.Rel.Declaration.LocalDef (name,value,ty)::rest ->
        let inner' = EConstr.push_rel (Context.Rel.Declaration.LocalDef (name,value,ty)) inner in
        mkLetIn (name,value,ty,fields inner' (count+1) (List.map (lift 1) arguments) rest) in
    fields env 0 [] (List.rev context)) branches in
  let proof = mkCase (EConstr.contract_case env !sigma
    (ci,(predicate,Retyping.relevance_of_type env !sigma goal),Constr.NoInvert,scrutinee,proof_branches)) in
  app proof (dependent @ [refl env sigma scrutinee_type scrutinee])

(* A computed scrutinee whose type has rigid indices, as in
   [match f x : Action C string with Unmatched _ _ => e1 | _ => e2 end].
   Generalize the match over its indices and scrutinee, with one premise per
   branch: [forall payload, scrutinee = C payload -> goal(branch)]. A field
   fixed by the abstract index is not a payload. A constructor that cannot
   inhabit the abstract index gets no equation; its branch is proved directly.
   Indices are never compared, so no equality of index proofs is assumed. *)
and split_rigid_computed ~depth env sigma goal case =
  let ci,u,params,_,_,scrutinee,annotated = EConstr.annotate_case env !sigma case in
  let _,(expanded,_),_,_,branches = EConstr.expand_case env !sigma case in
  let selected = mkCase case in
  let unsupported () =
    fail ("unsupported computed match with rigid indices: " ^ show env sigma scrutinee) in
  let _,actual = head sigma (whd env sigma (typ env sigma scrutinee)) in
  let indices = List.filteri (fun i _ -> i >= Array.length params) actual in
  let count = List.length indices + 1 in
  let binders,result = EConstr.decompose_lambda_n_assum !sigma count expanded in
  if not (Vars.noccur_between !sigma 1 count result) then unsupported ();
  let abstract_env = EConstr.push_rel_context binders env in
  let replace level observed =
    Termops.replace_term !sigma (lift level selected) observed (lift level goal) in
  let subject = mkRel 1 in
  let changed = match EConstr.kind !sigma (lift count selected) with
    | Constr.Case (ci,u,params,p,iv,_,bs) -> mkCase (ci,u,params,p,iv,subject,bs)
    | _ -> assert false in
  let premise index branch =
    let constructor = app (mkConstructU ((ci.Constr.ci_ind,index+1),u))
      (Array.to_list (Array.map (lift count) params)) in
    let subject_type = typ abstract_env sigma subject in
    let saved = !sigma in
    let fields = try
        let applied,arguments = instantiate abstract_env sigma constructor [] in
        unify abstract_env sigma (typ abstract_env sigma applied) subject_type;
        let arguments = List.map (Evarutil.nf_evar !sigma) arguments in
        let classify term =
          if not (Evarutil.has_undefined_evars !sigma term) then Some (Some term)
          else if EConstr.isEvar !sigma term then Some None else None in
        let classified = List.map classify arguments in
        if List.mem None classified then None else Some (List.map Option.get classified)
      with e when CErrors.noncritical e -> None in
    sigma := saved;
    Option.map (fun fields ->
      let rec build inner level arguments ty = function
        | [] ->
          let arguments = List.rev arguments in
          let equality = eq inner sigma (lift level subject_type) (lift level subject)
            (app (lift level constructor) arguments) in
          mkProd (anonymous,equality,lift 1 (replace (count+level)
            (bz sigma (app (lift (count+level) branch) arguments))))
        | field::fields ->
          (match field,EConstr.kind !sigma (whd inner sigma ty) with
          | Some value,Constr.Prod (_,_,body) ->
            let value = lift level value in
            build inner level (value::arguments) (Vars.subst1 value body) fields
          | None,Constr.Prod (name,domain,body) ->
            mkProd (name,domain,build (push inner name domain) (level+1)
              (mkRel 1::List.map (lift 1) arguments) body fields)
          | _ -> assert false) in
      List.map (function None -> true | Some _ -> false) fields,
      build abstract_env 0 [] (typ abstract_env sigma constructor) fields) fields in
  let premises = Array.mapi premise branches in
  let statement = Array.fold_right (fun premise body -> match premise with
    | Some (_,ty) -> mkProd (anonymous,ty,lift 1 body) | None -> body) premises (replace count changed) in
  let predicate = EConstr.it_mkLambda_or_LetIn statement binders in
  ignore (typ env sigma predicate);
  let total = Array.fold_left (fun n premise -> if premise = None then n else n+1) 0 premises in
  let position index = Array.fold_left (fun n premise -> if premise = None then n else n+1) 0
    (Array.sub premises 0 index) in
  let proof_branches = Array.mapi (fun index (context,_) ->
    let rec fields inner level arguments = function
      | [] ->
        let arguments = List.rev arguments in
        let constructor = app (mkConstructU ((ci.Constr.ci_ind,index+1),u))
          (Array.to_list (Array.map (lift level) params) @ arguments) in
        let constructor_type = whd inner sigma (typ inner sigma constructor) in
        let result_indices = List.filteri (fun i _ -> i >= Array.length params)
          (snd (head sigma constructor_type)) in
        let rec premises_of inner remaining ty =
          if remaining > 0 then match EConstr.kind !sigma ty with
            | Constr.Prod (name,domain,body) ->
              lambda inner sigma name domain (fun inner -> premises_of inner (remaining-1) body)
            | _ -> assert false
          else match premises.(index) with
            | Some (payloads,_) ->
              let payload = List.concat (List.map2 (fun keep argument ->
                if keep then [lift total argument] else []) payloads arguments) in
              app (mkRel (total-position index))
                (payload @ [refl inner sigma (lift total constructor_type) (lift total constructor)])
            | None -> prove ~depth:(depth+1) inner sigma ty in
        premises_of inner total (Reductionops.beta_applist !sigma
          (lift level predicate,result_indices @ [constructor]))
      | Context.Rel.Declaration.LocalAssum (name,ty)::rest ->
        lambda inner sigma name ty (fun inner -> fields inner (level+1)
          (mkRel 1 :: List.map (lift 1) arguments) rest)
      | Context.Rel.Declaration.LocalDef _::_ -> unsupported () in
    fields env 0 [] (List.rev context)) annotated in
  let proof = mkCase (EConstr.contract_case env !sigma
    (ci,(predicate,Retyping.relevance_of_type env !sigma goal),Constr.NoInvert,scrutinee,proof_branches)) in
  let rec close proofs remaining ty =
    if remaining = 0 then List.rev proofs else match EConstr.kind !sigma ty with
      | Constr.Prod (_,domain,body) ->
        close (prove ~depth:(depth+1) env sigma domain::proofs) (remaining-1) (lift (-1) body)
      | _ -> assert false in
  app proof (close [] total (Reductionops.beta_applist !sigma (predicate,indices @ [scrutinee])))

and cps_case ~depth env sigma goal case =
  (* A computed indexed constructor view is a dependent eliminator returning
     a payload handler. Prove its Hoare rule at an abstract index and scrutinee;
     instantiate it only afterwards. The original source equality is passed
     to the handler, so no equality of type-index proofs is assumed. *)
  let ci,u,params,_,_,scrutinee,_ = EConstr.annotate_case env !sigma case in
  let _,(expanded,_),_,_,branches = EConstr.expand_case env !sigma case in
  let index_name,index_domain,self_name,self_domain = match EConstr.kind !sigma expanded with
    | Constr.Lambda (iname,idomain,body) ->
      (match EConstr.kind !sigma body with Constr.Lambda (sname,sdomain,_) -> iname,idomain,sname,sdomain
       | _ -> raise Not_found)
    | _ -> raise Not_found in
  let selected = mkCase case in
  let h,args = head sigma (match head sigma goal with _,[_;_;g] -> g | _ -> raise Not_found) in
  if not (EConstr.eq_constr !sigma h selected) || List.length args <> 1 then raise Not_found;
  let handler = List.hd args in
  let selected_branch = ref None in
  Array.iteri (fun index branch ->
    let rec peel count term = match EConstr.kind !sigma term with
      | Constr.Lambda (_,_,body) -> peel (count+1) body
      | _ -> let h,_ = head sigma term in
        match EConstr.kind !sigma h with
        | Constr.Rel 1 when count > 0 -> selected_branch := Some index
        | _ -> () in
    peel 0 branch) branches;
  let selected_branch = match !selected_branch with Some i -> i | None -> raise Not_found in
  let _,goal_args = head sigma goal in
  let a,p = match goal_args with [a;p;_] -> a,p | _ -> raise Not_found in
  let statement_and_proof = lambda env sigma index_name index_domain (fun index_env ->
    lambda index_env sigma self_name self_domain (fun self_env ->
      let lifted_case = match EConstr.kind !sigma (lift 2 selected) with
        | Constr.Case (ci,u,parameters,pred,iv,_,bs) -> mkCase (ci,u,parameters,pred,iv,mkRel 1,bs)
        | _ -> assert false in
      let handler_name,handler_type = match EConstr.kind !sigma (whd self_env sigma (typ self_env sigma lifted_case)) with
        | Constr.Prod (name,domain,_) -> name,domain | _ -> raise Not_found in
      lambda self_env sigma handler_name handler_type (fun handler_env ->
        let rec obligation inner count payloads ty = match EConstr.kind !sigma (bz sigma ty) with
          | Constr.Prod (name,domain,body) ->
            mkProd (name,domain,obligation (push inner name domain) (count+1)
              (List.map (lift 1) payloads @ [mkRel 1]) body)
          | _ ->
            let constructor = mkConstructU ((ci.Constr.ci_ind,selected_branch+1),u) in
            let constructor,arguments = instantiate inner sigma constructor [] in
            let scrutinee = mkRel (count+2) in
            unify inner sigma (typ inner sigma constructor) (typ inner sigma scrutinee);
            let unsolved = List.filter (Evarutil.has_undefined_evars !sigma) arguments in
            if List.length unsolved <> List.length payloads then raise Not_found;
            List.iter2 (unify inner sigma) unsolved payloads;
            let equality = eq inner sigma (typ inner sigma scrutinee) scrutinee constructor in
            mkProd (anonymous,equality,safe inner sigma (lift (count+4) a) (lift (count+4) p)
              (app (mkRel (count+2)) (List.map (lift 1) payloads))) in
        let premise = obligation handler_env 0 [] (lift 1 handler_type) in
        lambda handler_env sigma anonymous premise (fun proof_env ->
          prove ~depth:(depth+1) proof_env sigma (safe proof_env sigma (lift 4 a) (lift 4 p)
            (app (lift 2 lifted_case) [mkRel 2])))))) in
  let _,actual_arguments = head sigma (whd env sigma (typ env sigma scrutinee)) in
  let actual_index = List.nth actual_arguments (Array.length params) in
  let partial = app statement_and_proof [actual_index;scrutinee;handler] in
  let premise = match EConstr.kind !sigma (whd env sigma (typ env sigma partial)) with
    | Constr.Prod (_,premise,_) -> premise | _ -> raise Not_found in
  let proof = app partial [prove ~depth:(depth+1) env sigma premise] in
  unify env sigma (typ env sigma proof) goal;
  proof

(* Refold only exact monomorphic raw Fix bodies. This preserves conversion and
   section dependencies while keeping native mutual blocks out of proof arguments.
   Binder names index candidates; full kernel-term equality authorizes replacement. *)
(* Phase timings avoid the cost of rendering intermediate generator goals. *)
let profile_phases () = Sys.getenv_opt "QC_SOUNDNESS_PROFILE" = Some "1" ||
  Sys.getenv_opt "QC_PROOF_PHASES" = Some "1"
(* Sealing can minimize universes that occur only in another SCC member's
   provider contract. Project the declared proposition, not its synthesis copy. *)
let project_sealed env sigma index length proof =
  let rec select index length formula proof =
    if length = 1 then proof else
    let h,args = head sigma (Reductionops.whd_betaiotazeta env !sigma formula) in
    match args with [left;right] when is_global sigma "Coq.Init.Logic.and" h ->
      let count = length / 2 in
      let name,index,length,selected = if index < count then "proj1",index,count,left
        else "proj2",index-count,length-count,right in
      let proof = proof_app env sigma (global env sigma ("Coq.Init.Logic." ^ name)) [left;right;proof] in
      select index length selected proof
    | _ -> CErrors.user_err (Pp.str "QuickChick SCC proof projection: expected a balanced conjunction") in
  select index length (Retyping.get_type_of ~lax:true env !sigma proof) proof
(* [elaborate:false] leaves a term whose parts were already elaborated together
   to the kernel, which checks every declaration in any case. *)
let declare ?(opaque=true) ?(elaborate=true) env sigma name ty body =
  let started = Sys.time () in
  let phase label = if profile_phases () then
    Feedback.msg_notice (Pp.str (Printf.sprintf
      "[qc-proof-phase] theorem=%s phase=%s cpu_seconds=%.6f"
      (Id.to_string name) label (Sys.time () -. started))) in
  phase "refold-start";
  let body,replacements = refold_raw_fixes env sigma body in
  if profile_phases () then
    Feedback.msg_notice (Pp.str (Printf.sprintf
      "[qc-proof-refold] theorem=%s replacements=%d" (Id.to_string name) replacements));
  phase "finalize-start";
  (* A large SCC instantiates many polymorphic combinator lemmas. Close its
     solved evars and universe graph as an ordinary Coq proof does before
     rechecking the complete term. Keep the synthesis map: later projections
     still refer to its original universe instances. *)
  let finalized,(ty,body) = Evarutil.finalize !sigma (fun normalize ->
    normalize ty,normalize body) in
  let ty = of_constr ty and body = of_constr body in
  (* Rebuild the closed local universe graph from the current global graph.
     Solved fresh levels need not remain as graph nodes during full rechecking.
     UState.update_sigma_univs preserves the normalized local context and quality state. *)
  let finalized = Evd.update_sigma_univs (Environ.universes env) finalized in
  phase "typecheck-start";
  let checked = if elaborate then Typing.check env finalized body ty else finalized in
  ignore (closed env (ref checked) body);
  phase "opaque-declaration-start";
  let info = Declare.Info.make ~poly:(Compat.current_poly ()) () in
  let cinfo = Declare.CInfo.make ~name ~typ:(Some ty) () in
  let declared = Declare.declare_definition ~info ~cinfo ~opaque ~body checked in
  phase "sealed";
  declared

(* The induction hypothesis of a mutual family states one fact per member.
   Every node of that balanced conjunction is a named constant and every member
   has a sealed projection lemma, so a recursive call costs one application
   whatever the size of the family. Statements are closed functions of fuel. *)
type family = Member of EConstr.t | Node of Constant.t * family * family
let halves xs = let half = List.length xs / 2 in
  List.filteri (fun i _ -> i < half) xs,List.filteri (fun i _ -> i >= half) xs
let family_statement = function Member statement -> statement
  | Node (constant,_,_) -> mkConst constant
let family_at sigma family fuel = bz sigma (app (family_statement family) [fuel])
let rec family_members = function Member statement -> [statement]
  | Node (_,left,right) -> family_members left @ family_members right
let name_family sigma statements =
  let nat env sigma = global env sigma "Coq.Init.Datatypes.nat" in
  let constant = function GlobRef.ConstRef constant -> constant
    | _ -> fail "expected a family constant" in
  (* A statement is elaborated only in the universe state of its own node. *)
  let rec build = function
    | [statement] -> statement,Member mkProp
    | statements ->
      let left,right = halves statements in
      let left,left_family = build left in let right,right_family = build right in
      let env = Global.env () in let sigma = ref (Evd.from_env env) in
      let at statement = bz sigma (app (lift 1 (statement env sigma)) [mkRel 1]) in
      let left = at left in let right = at right in
      let body = mkLambda (anonymous,nat env sigma,app (global env sigma "Coq.Init.Logic.and") [left;right]) in
      let name = GenericLib.fresh_name "qc_family_statement" in
      let constant = constant (declare ~opaque:false env sigma name
        (mkProd (anonymous,nat env sigma,mkProp)) body) in
      (fun _ _ -> mkConst constant),Node (constant,left_family,right_family) in
  let _,family = build statements in
  (* Publishing a statement fixes its universes. Read the statements back so
     that every later use mentions the published levels. *)
  let env = Global.env () in
  sigma := Evd.from_env env;
  let rec published family statement = match family with
    | Member _ -> Member statement
    | Node (constant,left,right) ->
      let body = of_constr (Environ.constant_value_in env (constant,UVars.Instance.empty)) in
      let binder,domain,body = EConstr.destLambda !sigma body in
      (match head sigma body with
      | _,[l;r] -> Node (constant,published left (mkLambda (binder,domain,l)),
          published right (mkLambda (binder,domain,r)))
      | _ -> fail "expected a family conjunction") in
  let family = published family (family_statement family) in
  let rec projections family proof = match family with
    | Member statement -> [statement,proof]
    | Node (_,left,right) ->
      let project name = app (global env sigma ("Coq.Init.Logic." ^ name))
        [family_at sigma left (mkRel 2);family_at sigma right (mkRel 2);proof] in
      projections left (project "proj1") @ projections right (project "proj2") in
  let members = List.map (fun (statement,proof) ->
    let env = Global.env () in
    let assumption = app (family_statement family) [mkRel 1] in
    let close bind body = bind (anonymous,nat env sigma,bind (anonymous,assumption,body)) in
    let name = GenericLib.fresh_name "qc_family_member" in
    mkConst (constant (declare env sigma name
      (close mkProd (bz sigma (app statement [mkRel 2]))) (close mkLambda proof))))
    (projections family (mkRel 1)) in
  sigma := Evd.from_env (Global.env ());
  family,members
(* Prove [forall fuel, family fuel] by induction. Each base and step case is a
   separate lemma with its own universe state, so one member's proof does not
   slow down the next. [scoped] publishes the recursive certificates. *)
let family_induction prefix prover scoped sigma family members =
  let lemma suffix make =
    let env = Global.env () in let sigma = ref (Evd.from_env env) in
    let target,proof = make env sigma in
    match declare (Global.env ()) sigma (GenericLib.fresh_name (prefix ^ suffix)) target proof with
    | GlobRef.ConstRef constant -> mkConst constant
    | _ -> fail "expected a family lemma constant" in
  let nat env sigma = global env sigma "Coq.Init.Datatypes.nat" in
  let zero env sigma = global env sigma "Coq.Init.Datatypes.O" in
  let next env sigma fuel = app (global env sigma "Coq.Init.Datatypes.S") [fuel] in
  let assumption = app (family_statement family) [mkRel 1] in
  let cases = List.map (fun statement ->
    let base = lemma "_base" (fun env sigma ->
      let goal = bz sigma (app statement [zero env sigma]) in
      goal,prover env sigma goal) in
    let step = lemma "_step" (fun env sigma ->
      let goal = bz sigma (app statement [next env sigma (mkRel 2)]) in
      mkProd (anonymous,nat env sigma,mkProd (anonymous,assumption,goal)),
      lambda env sigma anonymous (nat env sigma) (fun inner ->
        lambda inner sigma anonymous assumption (fun inner ->
          scoped inner (List.map (fun member -> app member [mkRel 2;mkRel 1]) members)
            (fun () -> prover inner sigma goal)))) in
    base,step) (family_members family) in
  let env = Global.env () in
  let rec assemble family fuel proofs = match family with
    | Member _ -> List.hd proofs
    | Node (_,left,right) ->
      let l,r = halves proofs in
      app (global env sigma "Coq.Init.Logic.conj")
        [family_at sigma left fuel;family_at sigma right fuel;assemble left fuel l;assemble right fuel r] in
  let nat = nat env sigma in
  let base = assemble family (zero env sigma) (List.map fst cases) in
  let step = mkLambda (anonymous,nat,mkLambda (anonymous,assumption,
    assemble family (next env sigma (mkRel 2))
      (List.map (fun (_,step) -> app step [mkRel 2;mkRel 1]) cases))) in
  app (global env sigma "Coq.Init.Datatypes.nat_ind")
    [mkLambda (anonymous,nat,assumption);base;step]

(* The linked result type contains the actual predicate before zeta erasure.
   Its structure, rather than a generated identifier, identifies the link. *)
let rec contract sort env sigma value ty =
  match EConstr.kind !sigma ty with
  | Constr.Prod (name,domain,body) ->
      let env' = push env name domain in
      mkProd (name,domain,contract sort env' sigma (app (lift 1 value) [mkRel 1]) body)
  | Constr.LetIn (_,output,_,body) ->
      (match EConstr.kind !sigma (Vars.subst1 output body) with
      | Constr.LetIn (_,predicate,_,_) ->
          (match sort with
          | GenericLib.D_Check -> app (dp env sigma "CheckSafe")
              [app predicate [global env sigma "Coq.Init.Datatypes.tt"];value]
          | GenericLib.D_Enum -> app (dp env sigma "EnumSafe") [output;predicate;value]
          | _ -> safe env sigma output predicate value)
      | _ -> fail "raw result type lacks a predicate link")
  | _ -> fail "raw result type lacks a predicate link"

let audit_dictionaries raw =
  if Sys.getenv_opt "QC_SOUNDNESS_DICTIONARIES" = Some "1" then begin
    let env = Global.env () in let sigma = ref (Evd.from_env env) in
    let reference = Nametab.locate (Libnames.qualid_of_ident raw) in
    let state,value = Evd.fresh_global env !sigma reference in sigma := state;
    let body = delta env sigma value in
    let seen = ref [] in
    let globals term =
      let found = ref [] in
      let rec visit term =
        (match EConstr.kind !sigma term with Constr.Const (c,_) ->
          let name = Libnames.string_of_qualid (Nametab.shortest_qualid_of_global Id.Set.empty (GlobRef.ConstRef c)) in
          found := name :: !found | _ -> ());
        EConstr.iter !sigma visit term in
      visit term; List.sort_uniq String.compare !found in
    let methods = ["QuickChick.Classes.arbitrarySized";"QuickChick.Classes.enumSized";
      "QuickChick.DependentClasses.arbitrarySizeST";"QuickChick.DependentClasses.enumSizeST";
      "QuickChick.Decidability.decOpt"] in
    let rec visit term =
      let h,args = head sigma term in
      List.iter (fun method_name -> if is_global sigma method_name h then
        let position = if String.ends_with ~suffix:"SizeST" method_name then 2 else 1 in
        if List.length args > position then
          let references = globals (List.nth args position) in
          if references <> [] then
            let record = method_name ^ ":" ^ String.concat "," references in
            if not (List.mem record !seen) then seen := record :: !seen) methods;
      EConstr.iter !sigma visit term in
    visit body;
    List.iter (fun record -> Feedback.msg_notice (Pp.str ("[qc-dictionary] raw=" ^ Id.to_string raw ^ " " ^ record))) (List.rev !seen)
  end

let component entries = if !active then begin
  let sized_names = List.map (fun (raw,sized,_,_,_,_) -> raw,sized) entries in
  List.iter (fun (raw,sized) ->
    match Nametab.locate (Libnames.qualid_of_ident raw),Nametab.locate (Libnames.qualid_of_ident sized) with
    | GlobRef.ConstRef raw,GlobRef.ConstRef sized -> sized_families := (sized,raw) :: !sized_families
    | _ -> assert false) sized_names;
  List.iter (fun (raw,_,_,constrained,base,recursive) -> if constrained then
    let constant = match Nametab.locate (Libnames.qualid_of_ident raw) with GlobRef.ConstRef c -> c | _ -> assert false in
    let constructor = Option.map (fun name -> match locate name with GlobRef.ConstructRef c -> c | _ -> fail "expected source rule constructor") in
    family_rules := (constant,List.map constructor base,List.map constructor (base @ recursive)) :: !family_rules) entries;
  let entries = List.filter (fun (_,_,sort,constrained,_,_) -> sort <> GenericLib.D_Thm && constrained) entries in
  if !emit_proofs && entries <> [] then begin
    let started = Sys.time () in
    let root,_,_,_,_,_ = List.hd entries in
    Feedback.msg_notice (Pp.str (Printf.sprintf "[qc-soundness-start] root=%s members=%d" (Id.to_string root) (List.length entries)));
    audit_dictionaries root;
    profile_calls := 0; profile_last := Sys.time ();
    let env = Global.env () in let sigma = ref (Evd.from_env env) in
    let locate raw = Nametab.locate (Libnames.qualid_of_ident raw) in
    let statement (raw,_,sort,_,_,_) env sigma =
      let state,value = Evd.fresh_global env !sigma (locate raw) in sigma := state;
      let target = contract sort env sigma value (typ env sigma value) in
      ignore (typ env sigma target);
      match EConstr.kind !sigma target with
      | Constr.Prod (binder,nat,body) -> mkLambda (binder,nat,body)
      | _ -> fail "expected an explicit raw fuel binder" in
    (* A polymorphic section abstracts over universes, so its statements stay
       inside one theorem; every other mutual family is named. *)
    let named = List.length entries > 1 && not (Compat.current_poly ()) in
    let family,members = if named then name_family sigma (List.map statement entries)
      else Member mkProp,[] in
    let statements = if named then family_members family
      else List.map (fun entry -> statement entry env sigma) entries in
    let entries = List.map2 (fun (raw,_,_,_,_,_) statement -> match locate raw with
      | GlobRef.ConstRef constant -> raw,constant,mkProd (EConstr.destLambda !sigma statement),statement
      | _ -> fail "expected a raw constant") entries statements in
    let env = Global.env () in
    let nat = global env sigma "Coq.Init.Datatypes.nat" in
    let rec conjunction inner = function
      | [p] -> p
      | ps -> let left,right = halves ps in
          app (global inner sigma "Coq.Init.Logic.and") [conjunction inner left;conjunction inner right] in
    let rec prove_all inner = function
      | [p] -> prove inner sigma p
      | ps -> let left,right = halves ps in
          app (global inner sigma "Coq.Init.Logic.conj")
            [conjunction inner left;conjunction inner right;prove_all inner left;prove_all inner right] in
    let rec project inner index ps value = match ps with
      | [_] -> value
      | _ -> let left,right = halves ps in
        let n = List.length left in
        let projection,offset,selected = if index < n then "proj1",index,left else "proj2",index-n,right in
        let value = app (global inner sigma ("Coq.Init.Logic." ^ projection))
          [conjunction inner left;conjunction inner right;value] in
        project inner offset selected value in
    let goals level fuel = List.map (fun (_,_,_,motive) -> bz sigma (app (lift level motive) [fuel])) entries in
    let scoped inner proofs run =
      let saved = !recursive_certificates in
      recursive_certificates := List.map2 (fun (_,constant,_,_) proof ->
        constant,proof,mkRel 2,Environ.nb_rel inner) entries proofs @ saved;
      Fun.protect ~finally:(fun () -> recursive_certificates := saved) run in
    let motive = if named then family_statement family
      else mkLambda (anonymous,nat,conjunction (push env anonymous nat) (goals 1 (mkRel 1))) in
    let zero = global env sigma "Coq.Init.Datatypes.O" in
    let successor = global env sigma "Coq.Init.Datatypes.S" in
    let proof = if named then family_induction "Sound" (fun env sigma goal -> prove env sigma goal) scoped sigma family members else
      let base = prove_all env (goals 0 zero) in
      let step = lambda env sigma anonymous nat (fun inner ->
        let assumption = bz sigma (app (lift 1 motive) [mkRel 1]) in
        lambda inner sigma anonymous assumption (fun inner ->
          let induction_goals = goals 2 (mkRel 2) in
          scoped inner (List.mapi (fun index _ -> project inner index induction_goals (mkRel 1)) entries)
            (fun () -> prove_all inner (goals 2 (app (lift 2 successor) [mkRel 2]))))) in
      app (global env sigma "Coq.Init.Datatypes.nat_ind") [motive;base;step] in
    let env = Global.env () in
    let target = mkProd (anonymous,nat,bz sigma (app (lift 1 motive) [mkRel 1])) in
    let group_name = GenericLib.fresh_name "Sound_SCC" in
    ignore (declare env sigma group_name target proof);
    List.iteri (fun index (raw,constant,target,_) ->
      let env = Global.env () in let sigma = ref (Evd.from_env env) in
      let group = global env sigma (Id.to_string group_name) in
      let proof = lambda env sigma anonymous nat (fun inner ->
        let evidence = app group [mkRel 1] in
        if named then app (List.nth members index) [mkRel 1;evidence]
        else project_sealed inner sigma index (List.length entries) (proof_app inner sigma group [mkRel 1])) in
      let target = if named then target else typ env sigma proof in
      let name = GenericLib.fresh_name ("Sound_" ^ Id.to_string raw) in
      let declared = declare env sigma name target proof in
      certificates := (constant,Libnames.string_of_qualid (Nametab.shortest_qualid_of_global Id.Set.empty declared)) :: !certificates) entries;
    List.iter (fun (raw,constant,target,_) ->
      let env = Global.env () in
      let rec nofalse ty = match EConstr.kind !sigma ty with
        | Constr.Prod (name,domain,body) -> mkProd (name,domain,nofalse body)
        | _ -> let _,args = head sigma (bz sigma ty) in
          if not (is_global sigma "QuickChick.DerivedProofs.CheckSafe" ty) then raise Not_found;
          match args with [_;c] -> app (dp env sigma "CheckNoFalse") [c] | _ -> raise Not_found in
      ignore (attempt sigma (fun () ->
        let target = nofalse target in
        ignore (typ env sigma target);
        let proof = prove env sigma target in
        let name = GenericLib.fresh_name ("NoFalse_" ^ Id.to_string raw) in
        let declared = declare env sigma name target proof in
        certificates := (constant,Libnames.string_of_qualid (Nametab.shortest_qualid_of_global Id.Set.empty declared)) :: !certificates))) entries;
    List.iter (fun (raw,_,raw_target,_) ->
      let env = Global.env () in
      let zero = global env sigma "Coq.Init.Datatypes.O" in
      let rec drop count target = if count = 0 then target else match EConstr.kind !sigma target with
        | Constr.Prod (_,_,body) -> drop (count-1) (EConstr.Vars.subst1 zero body)
        | _ -> raise Not_found in
      let bridge args target =
          if not (is_global sigma "QuickChick.DerivedProofs.CheckSafe" target) then raise Not_found;
          let _,parts = head sigma target in
          let p = match parts with [p;_] -> p | _ -> raise Not_found in
          let sized = global env sigma (Id.to_string (List.assoc raw sized_names)) in
          let method_ = mkLambda (anonymous,nat,app (lift 1 sized) (mkRel 1::List.map (lift 1) args)) in
          let dictionary = app (global env sigma "QuickChick.Decidability.Build_DecOpt") [p;method_] in
          p,dictionary in
      let rec make class_name args target = match EConstr.kind !sigma target with
        | Constr.Prod (name,domain,body) ->
            mkProd (name,domain,make class_name (List.map (lift 1) args @ [mkRel 1]) body)
        | _ -> let p,d = bridge args target in
            app (global env sigma ("QuickChick.CheckerProofs." ^ class_name)) [p;d] in
      let rec checker target = match EConstr.kind !sigma target with
        | Constr.Prod (_,_,body) -> checker body
        | _ -> is_global sigma "QuickChick.DerivedProofs.CheckSafe" target in
      if checker raw_target then
        List.iter (fun (class_name,prefix) ->
          let emit () =
            let target = make class_name [] (drop 3 raw_target) in
            ignore (typ env sigma target);
            let proof = prove env sigma target in
            let name = GenericLib.fresh_name (prefix ^ Id.to_string raw) in
            ignore (declare env sigma name target proof) in
          if class_name = "DecOptSoundPos" then emit ()
          else ignore (attempt ~label:class_name sigma emit))
          ["DecOptSoundPos","SoundPos_";"DecOptSoundNeg","SoundNeg_"]) entries;
    Feedback.msg_notice (Pp.str (Printf.sprintf "[qc-soundness-scc] members=%d cpu_seconds=%.6f" (List.length entries) (Sys.time () -. started)))
  end
end

let public reference = if !active && !emit_proofs then begin
  let env = Global.env () in let sigma = ref (Evd.from_env env) in
  let next,value = Evd.fresh_global env !sigma reference in sigma := next;
  let rec goal env value ty = match EConstr.kind !sigma (bz sigma ty) with
    | Constr.Prod (name,domain,body) ->
        mkProd (name,domain,goal (push env name domain) (app (lift 1 value) [mkRel 1]) body)
    | _ ->
      let _,args = head sigma (bz sigma ty) in
      match args with [a;p] ->
        let nat = global env sigma "Coq.Init.Datatypes.nat" in
        let meth = global env sigma "QuickChick.DependentClasses.arbitrarySizeST" in
        mkProd (anonymous,nat,safe env sigma (lift 1 a) (lift 1 p)
          (app (lift 1 meth) [lift 1 a;lift 1 p;lift 1 value;mkRel 1]))
      | _ -> fail "Soundness expects GenSizedSuchThat" in
  let target = goal env value (typ env sigma value) in
  ignore (typ env sigma target);
  let proof = prove env sigma target in
  let root = Libnames.qualid_basename (Nametab.shortest_qualid_of_global Id.Set.empty reference) in
  let name = GenericLib.fresh_name ("Sound_" ^ Id.to_string root) in
  let reference = declare env sigma name target proof in
  let env = Global.env () in
  let sigma,value = Evd.fresh_global env (Evd.from_env env) reference in
  Feedback.msg_notice (Pp.str ("[qc-soundness-public] theorem=" ^ Id.to_string name));
  let assumptions = Assumptions.assumptions Library.indirect_accessor TransparentState.full reference (EConstr.to_constr sigma value) in
  Feedback.msg_notice (Printer.pr_assumptionset env sigma assumptions)
end
