open Quickchick_plugin
let run () =
 let env = Global.env () in
 let sigma,goal=Constrintern.interp_constr_evars env (Evd.from_env env)
  (ScheduleContext.native_eq_parse "((fun (A : Set) (_ : EqualityProbeUniverses.Operations A) => QuickChick.Decidability.Dec_Eq A) EqualityProbeUniverses.Wrapper EqualityProbeUniverses.wrapper_ops)") in
 let goal=Reductionops.nf_betaiotazeta env sigma goal in
 let _,args=Typeclasses.dest_class_app env sigma goal in
 let ty=EConstr.of_constr (List.hd args) in
 let before=Global.env () in
 let old=ScheduleContext.dec_eq_derivable env sigma ty in
 Feedback.msg_notice Pp.(str (Printf.sprintf "[universe-probe] ordinary=%b global_unchanged=%b" old (Global.env ()==before)));
 if Global.env () != before then CErrors.user_err Pp.(str "Ordinary equality availability probe changed Global.env");
 if not (ScheduleContext.native_eq_derivable sigma ty) then CErrors.user_err Pp.(str "Native equality probe failed after specialized dictionary requirement");
 if Global.env () != before then CErrors.user_err Pp.(str "Native equality availability probe changed Global.env");
 let sigma,ty=Constrintern.interp_constr_evars env (Evd.from_env env)
   (ScheduleContext.native_eq_parse "EqualityProbeUniverses.Box nat") in
 if not (ScheduleContext.native_eq_derivable sigma ty) then CErrors.user_err Pp.(str "Needed polymorphic request universes were lost");
 if Global.env () != before then CErrors.user_err Pp.(str "Polymorphic native equality probe changed Global.env")
let () = let open Ltac_plugin.Tacentries in
 tactic_extend "coq-quickchick-equality-probe-universes" "equality_probe_universes" ~level:0
 [TyML(TyIdent("equality_probe_universes",TyNil),(fun _ -> run (); Proofview.tclUNIT ()))]
