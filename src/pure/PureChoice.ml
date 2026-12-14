(** The functions and the trait methods which may make choices.

    A function which may make choices (it draws random bytes from the operating
    system, for instance) does not return a [Result], which is deterministic,
    but an interaction tree which also has the choice effect (Lean backend only:
    see [Aeneas/Std/Random.lean]).

    The analysis is used at two places:
    - by the micro-passes, which must not merge two calls which may make choices
      (the two calls may return different values)
    - by the extraction, to print the types and the binds. *)

open Pure

module MethodSet = Set.Make (struct
  type t = TraitDeclId.id * trait_method_id

  let compare (d0, m0) (d1, m1) =
    let c = TraitDeclId.compare_id d0 d1 in
    if c <> 0 then c else compare_trait_method_id m0 m1
end)

type t = {
  funs : PureUtils.FunLoopIdSet.t;
      (** The functions (and the loops, and the bodies of the loops) which may
          make choices *)
  methods : MethodSet.t;
      (** The methods of the trait declarations which may make choices: the type
          of such a method has the choice effect, for all the implementations of
          the trait. *)
}

let empty : t =
  { funs = PureUtils.FunLoopIdSet.empty; methods = MethodSet.empty }

(** Does a method of a trait declaration make choices? *)
let trait_method_may_choose (info : t) (trait_decl_id : TraitDeclId.id)
    (method_id : trait_method_id) : bool =
  MethodSet.mem (trait_decl_id, method_id) info.methods

let fun_may_choose (info : t) (id : PureUtils.fun_loop_id) : bool =
  PureUtils.FunLoopIdSet.mem id info.funs

(** Does an expression (transitively) call a function which may make choices? *)
let texpr_may_choose (info : t) (e : texpr) : bool =
  let found = ref false in
  let visitor =
    object
      inherit [_] iter_expr

      method! visit_qualif _ id =
        match id.id with
        | FunOrOp (Fun (FromLlbc (FunId fid, lp_id))) ->
            if fun_may_choose info (fid, lp_id) then found := true
        | FunOrOp (Fun (FromLlbc (TraitMethod (tref, method_id), _))) ->
            if
              trait_method_may_choose info tref.trait_decl_ref.trait_decl_id
                method_id
            then found := true
        | _ -> ()
    end
  in
  visitor#visit_texpr () e;
  !found

(** The opaque functions and the trait methods which the user declares as making
    choices (option [-choice-funs]).

    We can not look at the body of an opaque function: unless the user says
    otherwise we consider that it is deterministic.

    Likewise, we only see the implementations of a trait which are in the crate
    we extract: unless the user says otherwise, a method none of whose
    implementations makes choices is deterministic. A crate which is extracted
    later can then not implement the trait with a method which makes choices.
    The user declares the method of a trait by its name
    ([my_crate::MyTrait::my_method]): this applies to the traits declared in the
    crate (the type of the methods of a builtin trait is given by its model).

    We return the declared functions and methods, together with the patterns
    which we ignore because they match no opaque function and no method: they
    match nothing, or only functions which have a body or a model (we infer the
    effect of those). *)
let declared (crate : LlbcAst.crate) (trait_decls : trait_decl list)
    (decls : fun_decl list) :
    fun_decl list * (TraitDeclId.id * trait_method_id) list * string list =
  let mctx = Charon.NameMatcher.ctx_from_crate crate in
  let config : Charon.NameMatcher.match_config =
    {
      map_vars_to_vars = true;
      match_with_trait_decl_refs = Config.match_patterns_with_trait_decl_refs;
    }
  in
  let opaque (d : fun_decl) =
    d.body = None && d.builtin_info = None && d.loop_id = None
  in
  let all_methods =
    List.concat_map
      (fun (decl : trait_decl) ->
        if decl.builtin_info = None then
          List.map (fun (m : trait_method) -> (decl.def_id, m)) decl.methods
        else [])
      trait_decls
  in
  let funs = ref [] in
  let methods = ref [] in
  let ignored =
    List.filter
      (fun pat_str ->
        let pat = Charon.NameMatcher.parse_pattern pat_str in
        let matches (name : Types.name) =
          Charon.NameMatcher.match_name mctx config pat name
        in
        let matched_funs =
          List.filter
            (fun (d : fun_decl) -> opaque d && matches d.item_meta.name)
            decls
        in
        let matched_methods =
          List.filter_map
            (fun (decl_id, (m : trait_method)) ->
              if matches m.item_meta.name then Some (decl_id, m.method_id)
              else None)
            all_methods
        in
        funs := matched_funs @ !funs;
        methods := matched_methods @ !methods;
        matched_funs = [] && matched_methods = [])
      !Config.choice_funs
  in
  (!funs, !methods, ignored)

(** Compute the functions and the trait methods which may make choices. It is
    the least set such that:
    - a builtin function or a method of a builtin trait may make choices if its
      model does
    - an opaque function, or a method of a trait declared in the crate, may make
      choices if the user declares it
    - a function may make choices if it calls a function or a trait method which
      may
    - a method of a trait declared in the crate may make choices if its default
      implementation may, or if its implementation in one of the instances of
      the trait may.
    - an opaque implementation of a trait method which may make choices may make
      choices: we can not look at its body, and the type of the method allows
      it.

    The type of the methods of a builtin trait is given by its model: we return
    the implementations of such a method which may make choices while the model
    does not (the generated code is then not well-typed). *)
let compute ~(crate : LlbcAst.crate) ~(trait_decls : trait_decl list)
    ~(trait_impls : trait_impl list) (decls : fun_decl list) :
    t * (trait_impl * trait_item_name) list =
  let id (d : fun_decl) = (d.def_id, d.loop_id) in
  let funs =
    List.filter_map
      (fun (d : fun_decl) ->
        match d.builtin_info with
        | Some info when info.choice -> Some (id d)
        | _ -> None)
      decls
  in
  let declared_funs, declared_methods, _ =
    if !Config.choice_funs = [] then ([], [], [])
    else declared crate trait_decls decls
  in
  let funs = List.map id declared_funs @ funs in
  let builtin_decls = ref [] in
  let methods =
    List.concat_map
      (fun (decl : trait_decl) ->
        match decl.builtin_info with
        | None -> []
        | Some info ->
            builtin_decls := decl.def_id :: !builtin_decls;
            List.filter_map
              (fun (m : trait_method) ->
                match List.assoc_opt m.item_name info.methods with
                | Some minfo when minfo.choice -> Some (decl.def_id, m.method_id)
                | _ -> None)
              decl.methods)
      trait_decls
  in
  let user_decls =
    List.filter (fun (d : trait_decl) -> d.builtin_info = None) trait_decls
  in
  let user_decl_ids = List.map (fun (d : trait_decl) -> d.def_id) user_decls in
  let info =
    ref
      {
        funs = PureUtils.FunLoopIdSet.of_list funs;
        methods = MethodSet.of_list (declared_methods @ methods);
      }
  in
  let changed = ref true in
  (* The opaque functions: we can not look at their bodies *)
  let opaque_funs =
    PureUtils.FunLoopIdSet.of_list
      (List.filter_map
         (fun (d : fun_decl) ->
           if d.body = None && d.builtin_info = None && d.loop_id = None then
             Some (id d)
           else None)
         decls)
  in
  let is_opaque fid = PureUtils.FunLoopIdSet.mem fid opaque_funs in
  let add_fun fid =
    info := { !info with funs = PureUtils.FunLoopIdSet.add fid !info.funs };
    changed := true
  in
  let add_method m =
    if not (MethodSet.mem m !info.methods) then (
      info := { !info with methods = MethodSet.add m !info.methods };
      changed := true)
  in
  while !changed do
    changed := false;
    (* The functions *)
    List.iter
      (fun (d : fun_decl) ->
        match d.body with
        | Some body
          when (not (fun_may_choose !info (id d)))
               && texpr_may_choose !info body.body -> add_fun (id d)
        | _ -> ())
      decls;
    (* The default implementations of the methods *)
    List.iter
      (fun (decl : trait_decl) ->
        List.iter
          (fun (m : trait_method) ->
            match m.default.binder_value with
            | Some fn when fun_may_choose !info (fn.fun_id, None) ->
                add_method (decl.def_id, m.method_id)
            | _ -> ())
          decl.methods)
      user_decls;
    (* The opaque implementations of the methods which may make choices (the
       default implementations, and the implementations in the instances): they
       may make choices. We do this for the builtin traits too. *)
    let add_opaque_impl decl_id method_id fid =
      if
        trait_method_may_choose !info decl_id method_id
        && is_opaque (fid, None)
        && not (fun_may_choose !info (fid, None))
      then add_fun (fid, None)
    in
    List.iter
      (fun (decl : trait_decl) ->
        List.iter
          (fun (m : trait_method) ->
            match m.default.binder_value with
            | Some fn -> add_opaque_impl decl.def_id m.method_id fn.fun_id
            | None -> ())
          decl.methods)
      trait_decls;
    List.iter
      (fun (impl : trait_impl) ->
        List.iter
          (fun (method_id, _, (fn : fun_decl_ref binder)) ->
            add_opaque_impl impl.impl_trait.trait_decl_id method_id
              fn.binder_value.fun_id)
          impl.methods)
      trait_impls;
    (* The implementations of the methods *)
    List.iter
      (fun (impl : trait_impl) ->
        let decl_id = impl.impl_trait.trait_decl_id in
        if List.mem decl_id user_decl_ids then
          List.iter
            (fun (method_id, _, (fn : fun_decl_ref binder)) ->
              if fun_may_choose !info (fn.binder_value.fun_id, None) then
                add_method (decl_id, method_id))
            impl.methods)
      trait_impls
  done;
  let info = !info in
  (* The implementations of the methods of the builtin traits *)
  let ill_typed =
    List.concat_map
      (fun (impl : trait_impl) ->
        let decl_id = impl.impl_trait.trait_decl_id in
        if List.mem decl_id !builtin_decls then
          List.filter_map
            (fun (method_id, name, (fn : fun_decl_ref binder)) ->
              if
                fun_may_choose info (fn.binder_value.fun_id, None)
                && not (trait_method_may_choose info decl_id method_id)
              then Some (impl, name)
              else None)
            impl.methods
        else [])
      trait_impls
  in
  (info, ill_typed)
