(** Check the drops and the instantiations of type parameters: see
    {!DropsAnalysis}. *)

open Types
open Values
open Expressions
open Contexts
open Charon.GAstUtils

let mk_drops_ctx (ctx : eval_ctx) : DropsAnalysis.ctx =
  DropsAnalysis.mk_ctx ctx.crate (Print.EvalCtx.ty_to_string ctx)

(** Check whether dropping a value may run code with effects. Return
    [Some reason] if so.

    We look at the value rather than only at its type because the parts of a
    value which were moved out are not dropped. *)
let rec value_drop_code (span : Meta.span) (dctx : DropsAnalysis.ctx)
    (v : tvalue) : string option =
  match v.value with
  | VBottom | VLiteral _ -> None
  | VBorrow _ ->
      (* Dropping a borrow does nothing *)
      None
  | VAdt adt -> (
      match DropsAnalysis.ty_own_drop_code dctx v.ty with
      | Some reason -> Some reason
      | None -> List.find_map (value_drop_code span dctx) adt.fields)
  | VLoan (VSharedLoan (_, sv)) -> value_drop_code span dctx sv
  | VLoan (VMutLoan _) | VSymbolic _ ->
      DropsAnalysis.ty_drop_code span dctx v.ty

(** Raise an error if dropping the value at the given place may run code with
    effects. If we can not read the value at the place, we use its type. *)
let check_drop (span : Meta.span) (p : place) (ctx : eval_ctx) : unit =
  if not !Config.ignore_drop_code then
    let dctx = mk_drops_ctx ctx in
    let reason =
      match InterpPaths.try_read_place_opt span Read p ctx with
      | Some v -> value_drop_code span dctx v
      | None -> DropsAnalysis.ty_drop_code span dctx p.ty
    in
    match reason with
    | None -> ()
    | Some reason ->
        [%craise] span
          ("Can not drop `"
          ^ Print.EvalCtx.place_to_string ctx p
          ^ "` (of type `" ^ dctx.ty_to_string p.ty ^ "`): " ^ reason
          ^ ". Aeneas can not translate the code that this drop runs. Use the \
             option `-ignore-drop-code` to translate the drop as a no-op (this \
             is unsound if the drop code has effects).")

(** Raise an error if one of the types may have drop code with effects. *)
let check_type_args (span : Meta.span) (dctx : DropsAnalysis.ctx)
    (tys : ty list) : unit =
  List.iter
    (fun ty ->
      match DropsAnalysis.ty_drop_code span dctx ty with
      | None -> ()
      | Some reason ->
          [%craise] span
            ("Can not instantiate a type parameter with `"
           ^ dctx.ty_to_string ty ^ "`: " ^ reason
           ^ ". Aeneas translates the drops of values of generic types as \
              no-ops, which is sound only if the type parameters are \
              instantiated with types whose drop code has no effects. Use the \
              option `-ignore-drop-code` to disable this check (this is \
              unsound if the drop code has effects)."))
    tys

(** Check the type arguments of the functions and trait implementations that a
    statement uses: they must not have drop code with effects. See
    {!DropsAnalysis}.

    We do not explore the blocks nested in the statement: we check them when we
    evaluate them. *)
let check_instantiations (span : Meta.span) (ctx : eval_ctx)
    (st : LlbcAst.statement) : unit =
  if not !Config.ignore_drop_code then
    let dctx = mk_drops_ctx ctx in
    let check = check_type_args span dctx in
    (* If a method is the default method of its trait, its body is generic over
       the type [Self] and the parameters of the trait *)
    let method_is_default (impl_ref : trait_impl_ref) (mid : TraitMethodId.id) :
        bool =
      match TraitImpls.find_opt impl_ref.id ctx.crate.trait_impls with
      | None -> true
      | Some impl -> (
          match TraitMethodId.Map.find_opt mid impl.methods with
          | None -> true
          | Some fref -> (
              match
                FunDecls.find_opt fref.binder_value.id ctx.crate.fun_decls
              with
              | Some { src = TraitImplFun _; _ } -> false
              | _ -> true))
    in
    let check_trait_method (tref : trait_ref) (mid : TraitMethodId.id) : unit =
      match tref.kind with
      | TraitImpl impl_ref when not (method_is_default impl_ref mid) -> ()
      | _ -> check tref.trait_decl_ref.generics.types
    in
    let visitor =
      object
        inherit [_] LlbcAst.iter_statement as super

        method! visit_fn_ptr env (fp : fn_ptr) =
          check fp.generics.types;
          (match fp.kind with
          | TraitMethod (tref, mid) -> check_trait_method tref mid
          | Fun _ -> ());
          super#visit_fn_ptr env fp

        method! visit_trait_impl_ref env (iref : trait_impl_ref) =
          check iref.generics.types;
          super#visit_trait_impl_ref env iref

        method! visit_block _ _ = ()
      end
    in
    match st.kind with
    | Drop _ ->
        (* The function pointer of a drop refers to the drop code, which we
           check in [check_drop] *)
        ()
    | _ -> visitor#visit_statement () st
