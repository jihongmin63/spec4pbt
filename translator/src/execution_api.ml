(* All names are derived from Context's already escaped callable base. *)
let eval_name base = base ^ "_eval"
let path_name base = base ^ "_eval_path"
let paths_name base = base ^ "_paths"
let path_id_name base path = Printf.sprintf "%s_path_%d_id" base path
let after_call_name base path call = Printf.sprintf "%s_path_%d_after_call_%d" base path call
let iteration_name base path iteration = Printf.sprintf "%s_path_%d_iteration_%d" base path iteration
let case_name relation number = Printf.sprintf "%s_case_%d" relation number

let start_call base type_arguments inputs start outcome final =
  let values = type_arguments @ inputs @ [paths_name base ^ " tt"; "None"; start; outcome; final] in
  String.concat " " (eval_name base :: List.map (fun value -> "(" ^ value ^ ")") values)
