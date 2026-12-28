(** Define base utilities for the extraction *)

open Contexts
open Pure
open StringUtils
open Config
module F = Format
open ExtractBuiltin
open TranslateCore

(** The local logger *)
let log = Logging.extract_log

type region_group_info = {
  id : RegionGroupId.id;
      (** The id of the region group. Note that a simple way of generating
          unique names for backward functions is to use the region group ids. *)
  region_names : string option list;
      (** The names of the region variables included in this group. Note that
          names are not always available... *)
}

module StringSet = Collections.StringSet
module StringMap = Collections.StringMap

(** Characterizes a declaration.

    Is in particular useful to derive the proper keywords to introduce the
    declarations/definitions. *)
type decl_kind =
  | SingleNonRec
      (** A single, non-recursive definition.

          F*: [let x = ...] Coq: [Definition x := ...] *)
  | SingleRec
      (** A single, recursive definition.

          F*: [let rec x = ...] Coq: [Fixpoint x := ...] *)
  | MutRecFirst
      (** The first definition of a group of mutually-recursive definitions.

          F*: [type x0 = ... and x1 = ...] Coq:
          [Fixpoint x0 := ... with x1 := ...] *)
  | MutRecInner
      (** An inner definition in a group of mutually-recursive definitions. *)
  | MutRecLast
      (** The last definition in a group of mutually-recursive definitions.

          We need this because in some theorem provers like Coq, we need to
          delimit group of mutually recursive definitions (in particular, we
          need to insert an end delimiter). *)
  | Builtin
      (** An builtin definition.

          F*: [assume val x] Coq: [Axiom x : Type.] *)
  | Declared
      (** Declare a type in an interface or a module signature.

          Rem.: for now, in Coq, we don't declare module signatures: we thus
          assume the corresponding declarations.

          F*: [val x : Type0] Coq: [Axiom x : Type.] *)
[@@deriving show]

(** Return [true] if the declaration is the last from its group of declarations.

    We need this because in some provers (e.g., Coq), we need to delimit the end
    of a (group of) definition(s) (in Coq: with a "."). *)
let decl_is_last_from_group (kind : decl_kind) : bool =
  match kind with
  | SingleNonRec | SingleRec | MutRecLast | Builtin | Declared -> true
  | MutRecFirst | MutRecInner -> false

let decl_is_from_rec_group (kind : decl_kind) : bool =
  match kind with
  | SingleNonRec | Builtin | Declared -> false
  | SingleRec | MutRecFirst | MutRecInner | MutRecLast -> true

let decl_is_from_mut_rec_group (kind : decl_kind) : bool =
  match kind with
  | SingleNonRec | SingleRec | Builtin | Declared -> false
  | MutRecFirst | MutRecInner | MutRecLast -> true

let decl_is_first_from_group (kind : decl_kind) : bool =
  match kind with
  | SingleNonRec | SingleRec | MutRecFirst | Builtin | Declared -> true
  | MutRecLast | MutRecInner -> false

(** Return [true] if the declaration is not the last from its group of
    declarations.

    We need this because in some provers (e.g., HOL4), we need to delimit the
    inner declarations (with `/\` for instance). *)
let decl_is_not_last_from_group (kind : decl_kind) : bool =
  not (decl_is_last_from_group kind)

type type_decl_kind = Enum | Struct | Tuple [@@deriving show]

(** Generics can be bound in two places: each item has its generics, and
    additionally within a trait decl or impl each method has its own generics
    (using `binder` above). We distinguish these two cases here. In charon, the
    distinction is made thanks to `de_bruijn_var`. Note that for the generics of
    a top-level `fun_decl` we always use `Item`; `Method` only refers to the
    inner binder found in the list of methods in a trait_decl/trait_impl. *)
type generic_origin = Item | Method [@@deriving show, ord]

(** We use identifiers to look for name clashes *)
and id =
  | GlobalId of A.GlobalDeclId.id
  | GlobalPureValueId of A.GlobalDeclId.id
      (** When global bodies are pure (i.e., of the shape [ok v]) we introduce
          an intermediate definition for the pure value.

          Example:
          {[
            def CONST.val := 32#u32
            def CONST : Result u32 := ok CONST.val
          ]} *)
  | FunId of fun_id
  | TerminationMeasureId of (A.fun_decl_id * (LoopId.id * bool) option)
      (** The definition which provides the decreases/termination measure. We
          insert calls to this clause to prove/reason about termination: the
          body of those clauses must be defined by the user, in the proper
          files.

          More specifically:
          {ul
           {- in F*, this is the content of the [decreases] clause. Example:
              ========
              {[
                let rec sum (ls : list nat) : Tot nat (decreases ls) = ...
              ]}
           }
           {- in Lean, this is the content of the [termination_by] clause. }
          } *)
  | DecreasesProofId of (A.fun_decl_id * (LoopId.id * bool) option)
      (** The definition which provides the decreases/termination proof. We
          insert calls to this clause to prove/reason about termination: the
          body of those clauses must be defined by the user, in the proper
          files.

          More specifically:
          - F* doesn't use this.
          - in Lean, this is the tactic used by the [decreases_by] annotations.
      *)
  | TypeId of type_id
  | StructId of type_id
      (** We use this when we manipulate the names of the structure
          constructors.

          For instance, in F*:
          {[
            type pair = { x: nat; y : nat }
            let p : pair = Mkpair 0 1
          ]} *)
  | VariantId of type_id * VariantId.id
      (** If often happens that variant names must be unique (it is the case in
          F* ) which is why we register them here. *)
  | FieldId of type_id * FieldId.id
      (** If often happens that in the case of structures, the field names must
          be unique (it is the case in F* ) which is why we register them here.
      *)
  | FVarId of FVarId.id
  | TraitDeclId of TraitDeclId.id
  | TraitImplId of TraitImplId.id
  | TypeVarId of generic_origin * TypeVarId.id
  | ConstGenericVarId of generic_origin * ConstGenericVarId.id
  | LocalTraitClauseId of generic_origin * TraitClauseId.id
  | TraitDeclConstructorId of TraitDeclId.id
  | TraitMethodId of TraitDeclId.id * trait_method_id
  | TraitTypeId of TraitDeclId.id * assoc_type_id
      (** A trait associated type *)
  | TraitConstId of TraitDeclId.id * assoc_const_id
      (** A trait associated constant *)
  | TraitParentClauseId of TraitDeclId.id * TraitClauseId.id
  | KeywordId
      (** Used for stored various strings like keywords, definitions which
          should always be in context, etc. and which can't be linked to one of
          the above. *)
[@@deriving show, ord]

module IdOrderedType = struct
  type t = id

  let compare = compare_id
  let to_string = show_id
  let pp_t = pp_id
  let show_t = show_id
end

module IdMap = Collections.MakeMap (IdOrderedType)
module IdSet = Collections.MakeSet (IdOrderedType)

(** The names map stores the mappings from names to identifiers and vice-versa.

    We use it for lookups (during the translation) and to check for name
    clashes.

    [id_to_name] is for debugging. *)
type names_map = {
  id_to_name : string IdMap.t;
  name_to_id : (id * Meta.span option) StringMap.t;
      (** The name to id map is used to look for name clashes, and generate nice
          debugging messages: if there is a name clash, it is useful to know
          precisely which identifiers are mapped to the same name... *)
  names_set : StringSet.t;
}

let empty_names_map : names_map =
  {
    id_to_name = IdMap.empty;
    name_to_id = StringMap.empty;
    names_set = StringSet.empty;
  }

(** Small helper to update an LLBC name by using a rename attribute *)
let rename_llbc_name (rename : string) (llbc_name : llbc_name) : llbc_name =
  let rname = List.rev llbc_name in
  let rname, target =
    match rname with
    | PeTarget tgt :: rest -> (rest, [ T.PeTarget tgt ])
    | _ -> (rname, [])
  in
  let name_prefix = List.tl rname in
  List.rev (target @ (T.PeIdent (rename, Disambiguator.zero) :: name_prefix))

(** Small helper to update an LLBC name if the rename attribute has been set *)
let opt_rename_llbc_name (attr_info : Meta.attr_info) (llbc_name : llbc_name) :
    llbc_name =
  match attr_info.rename with
  | Some rename -> rename_llbc_name rename llbc_name
  | None -> llbc_name

(** Small helper to report name collision *)
let report_name_collision (id_to_string : id -> string)
    ((id1, span1) : id * Meta.span option) (id2 : id) (span2 : Meta.span option)
    (name : string) : unit =
  let span_to_string (span : Meta.span option) =
    match span with
    | None -> ""
    | Some span -> "\n  " ^ Errors.span_to_string span
  in
  let id1 = "\n- " ^ id_to_string id1 ^ span_to_string span1 in
  let id2 = "\n- " ^ id_to_string id2 ^ span_to_string span2 in
  let err =
    "Name clash detected: the following identifiers are bound to the same name \
     \"" ^ name ^ "\" (the generated code will be incorrect):" ^ id1 ^ id2
    ^ "\n\n\
       You may want to rename some of your definitions, or report an issue.\n\
       Note that you can change the name used in the generated code by using \
       the attribute #[aeneas::rename(\"NAME\")] or \
       #[charon::rename(\"NAME\")]. For instance:\n\n\
       ```\n\
       #![feature(register_tool)]\n\
       #![register_tool(aeneas)]\n\n\
       #[aeneas::rename(\"Bar\")]\n\
       type Foo = i32;\n\
       ```\n\n\
       Those attributes can be applied to type definitions, functions, \
       methods, trait\n\
       declarations or trait implementations. For more examples, see:\n\
       https://github.com/AeneasVerif/aeneas/blob/main/tests/src/rename_attribute.rs\n\n\n"
  in
  (* Register the error.

     We don't link this error to any span information because we already put
     the span information about the two problematic definitions in the error
     message above. *)
  [%save_error_opt_span] None err

let names_map_get_id_from_name (name : string) (nm : names_map) :
    (id * Meta.span option) option =
  StringMap.find_opt name nm.name_to_id

let names_map_check_collision (id_to_string : id -> string) (id : id)
    (span : Meta.span option) (name : string) (nm : names_map) : unit =
  match names_map_get_id_from_name name nm with
  | None -> () (* Ok *)
  | Some clash ->
      (* There is a clash: print a nice debugging message for the user *)
      report_name_collision id_to_string clash id span name

(** Insert bindings in a names map without checking for collisions *)
let names_map_add_unchecked ((id, span) : id * Meta.span option) (name : string)
    (nm : names_map) : names_map =
  (* Insert *)
  let id_to_name = IdMap.add id name nm.id_to_name in
  let name_to_id = StringMap.add name (id, span) nm.name_to_id in
  let names_set = StringSet.add name nm.names_set in
  { id_to_name; name_to_id; names_set }

let names_map_add (id_to_string : id -> string) ((id, span) : id * span option)
    (name : string) (nm : names_map) : names_map =
  (* Check if there is a clash *)
  names_map_check_collision id_to_string id span name nm;
  (* Sanity check *)
  (if StringSet.mem name nm.names_set then
     let err =
       "Error when registering the name for id: " ^ id_to_string id
       ^ ":\nThe chosen name is already in the names set: " ^ name
     in
     (* If we fail hard on errors, raise an exception *)
     [%save_error_opt_span] span err);
  (* Insert *)
  names_map_add_unchecked (id, span) name nm

(** The unsafe names map stores mappings from identifiers to names which might
    collide. For some backends and some names, it might be acceptable to have
    collisions. For instance, in Lean, different records can have fields with
    the same name because Lean uses the typing information to resolve the
    ambiguities.

    This map complements the {!type:names_map}, which checks for collisions. *)
type unsafe_names_map = { id_to_name : string IdMap.t }

let empty_unsafe_names_map = { id_to_name = IdMap.empty }

let unsafe_names_map_add (id : id) (name : string) (nm : unsafe_names_map) :
    unsafe_names_map =
  { id_to_name = IdMap.add id name nm.id_to_name }

(** Make a (variable) basename unique (by adding an index).

    We do this in an inefficient manner (by testing all indices starting from 0)
    but it shouldn't be a bottleneck.

    Also note that at some point, we thought about trying to reuse names of
    variables which are not used anymore, like here:
    {[
      let x = ... in
      ...
      let x0 = ... in // We could use the name "x" if [x] is not used below
      ...
    ]}

    However it is a good idea to keep things as they are for F*: as F* is
    designed for extrinsic proofs, a proof about a function follows this
    function's structure. The consequence is that we often end up copy-pasting
    function bodies. As in the proofs (in assertions and when calling lemmas) we
    often need to talk about the "past" (i.e., previous values), it is very
    useful to generate code where all variable names are assigned at most once.

    [append]: function to append an index to a string *)
let basename_to_unique_aux (collision : string -> bool)
    (append : string -> int -> string) (basename : string) : string =
  let rec gen (i : int) : string =
    let s = append basename i in
    if collision s then gen (i + 1) else s
  in
  if collision basename then gen 1 else basename

(** Where a Lean declaration lives in the namespace hierarchy. *)
type lean_decl_home =
  | InNamespace
      (** Declared inside [namespace <ns>]; absolute Lean name is
          [_root_.<ns>.<name>]. *)
  | AtRoot
      (** Declared at the Lean root (outside [namespace <ns>], e.g. opaque
          declarations in [-split-files] mode); absolute Lean name is
          [_root_.<name>]. *)

type names_maps = {
  names_map : names_map;
      (** The map for id to names, where we forbid name collisions (ex.: we
          always forbid function name collisions). *)
  unsafe_names_map : unsafe_names_map;
      (** The map for id to names, where we allow name collisions (ex.: we might
          allow record field name collisions). *)
  strict_names_map : names_map;
      (** This map is a sub-map of [names_map]. For the ids in this map we also
          forbid collisions with names in the [unsafe_names_map].

          We do so for keywords for instance, but also for types (in a
          dependently typed language, we might have an issue if the field of a
          record has, say, the name "u32", and another field of the same record
          refers to "u32" (for instance in its type). *)
  adt_projectors : StringSet.t;
      (** For Lean, we store the set of fully qualifed field projectors to check
          if some names are shared between methods and fields. If this happens,
          we add an "impl" prefix to the method name.

          TODO: find a better, modular approach.

          Example:
          {[
            struct Struct { len : usize }

            impl Struct {
                // This will be named Struct.impl.len in Lean to prevent collision
                // with the field projector Struct.len
                fn len(&self) -> usize { self.len }

                // This will be named Struct.f as there is no collision
                fn f() {}
            }
          ]} *)
  lean_id_homes : lean_decl_home IdMap.t;
      (** For Lean, maps each crate-defined declaration id (excluding builtins
          and local binders) to whether it is declared inside the crate
          namespace or at Lean root. *)
  lean_decls : StringSet.t;
      (** For Lean, all absolute ([_root_]-anchored) declaration, projector,
          simp-lemma, and discriminant-reader names emitted by the crate (both
          inside [namespace <ns>] and at Lean root under [-split-files]), used
          to detect shadowing against Lean's single global environment. *)
  lean_inductive_names : StringSet.t;
      (** For Lean, all absolute ([_root_]-anchored) non-builtin [structure] and
          [inductive] declaration names (including trait declarations and opaque
          root-level types under [-split-files]), used to detect shadowing by
          Lean auto-generated auxiliary constants such as [rec] or [casesOn]. *)
  lean_ctor_names : StringSet.t;
      (** For Lean, all absolute ([_root_]-anchored) non-builtin constructor and
          enum variant names (e.g. [<ns>.MyStruct.mk], [<ns>.Color.Red],
          [<ns>.MyTrait.mk], and [<OpaqueT>.mk] at root), used to detect
          shadowing by Lean constructor auxiliary constants such as [inj] or
          [elim]. *)
}

(** Return [true] if we are strict on collisions for this id (i.e., we forbid
    collisions even with the ids in the unsafe names map) *)
let strict_collisions (id : id) : bool =
  match id with
  | KeywordId | TypeId _ -> true
  | _ -> false

(** We might not check for collisions for some specific ids (ex.: field names)
*)
let allow_collisions (id : id) : bool =
  match id with
  | FieldId _
  | TraitParentClauseId _
  | TraitTypeId _
  | TraitConstId _
  | TraitMethodId _ -> !Config.record_fields_short_names
  | FunId (Pure _) ->
      (* We map several builtin functions to the same id *)
      true
  | _ -> false

(** The [id_to_string] function to print nice debugging messages if there are
    collisions *)
let names_maps_add (id_to_string : id -> string) (id : id)
    (span : Meta.span option) (name : string) (nm : names_maps) : names_maps =
  (* We do not use the same name map if we allow/disallow collisions.
     We notably use it for field names: some backends like Lean can use the
     type information to disambiguate field projections.

     Remark: we still need to check that those "unsafe" ids don't collide with
     the ids that we mark as "strict on collision".

     For instance, we don't allow naming a field "let". We enforce this by
     not checking collision between ids for which we permit collisions (ex.:
     between fields), but still checking collisions between those ids and the
     others (ex.: fields and keywords).
  *)
  if allow_collisions id then (
    (* Check with the ids which are considered to be strict on collisions *)
    names_map_check_collision id_to_string id span name nm.strict_names_map;
    {
      nm with
      unsafe_names_map = unsafe_names_map_add id name nm.unsafe_names_map;
    })
  else
    (* Remark: if we are strict on collisions:
       - we add the id to the strict collisions map
       - we check that the id doesn't collide with the unsafe map
       TODO: we might not check that:
       - a user defined function doesn't collide with an builtin function
       - two trait decl items don't collide with each other
    *)
    let strict_names_map =
      if strict_collisions id then
        names_map_add id_to_string (id, span) name nm.strict_names_map
      else nm.strict_names_map
    in
    let names_map = names_map_add id_to_string (id, span) name nm.names_map in
    { nm with strict_names_map; names_map }

(** The [id_to_string] function to print nice debugging messages if there are
    collisions *)
let names_maps_get (span : Meta.span option) (id_to_string : id -> string)
    (id : id) (nm : names_maps) : string =
  (* We do not use the same name map if we allow/disallow collisions *)
  let _map_to_string (m : string IdMap.t) : string =
    "[\n"
    ^ String.concat ","
        (List.map
           (fun (id, n) -> "\n  " ^ id_to_string id ^ " -> " ^ n)
           (IdMap.bindings m))
    ^ "\n]"
  in
  if allow_collisions id then
    let m = nm.unsafe_names_map.id_to_name in
    match IdMap.find_opt id m with
    | Some s -> s
    | None -> (
        let err = "Could not find: " ^ id_to_string id in
        [%save_error_opt_span] span err;
        match backend () with
        | Lean ->
            "sorry /- ERROR: unknown identifier\": " ^ id_to_string id ^ "-/)"
        | _ -> "(%%%ERROR: unknown identifier\": " ^ id_to_string id ^ "\"%%%)")
  else
    let m = nm.names_map.id_to_name in
    match IdMap.find_opt id m with
    | Some s -> s
    | None -> (
        let err = "Could not find: " ^ id_to_string id in
        [%save_error_opt_span] span err;
        match backend () with
        | Lean -> "sorry /- " ^ err ^ "-/"
        | _ -> "(ERROR: " ^ id_to_string id ^ ")")

type names_map_init = {
  keywords : string list;
  builtin_adts : (builtin_ty * string) list;
  builtin_structs : (builtin_ty * string) list;
  builtin_variants : (builtin_ty * VariantId.id * string) list;
  builtin_pure_functions : (pure_builtin_fun_id * string) list;
}

let names_maps_add_builtin_type (id_to_string : id -> string) (id : builtin_ty)
    (name : string) (nm : names_maps) : names_maps =
  names_maps_add id_to_string (TypeId (TBuiltin id)) None name nm

let names_maps_add_builtin_struct (id_to_string : id -> string)
    (id : builtin_ty) (name : string) (nm : names_maps) : names_maps =
  names_maps_add id_to_string (StructId (TBuiltin id)) None name nm

let names_maps_add_builtin_variant (id_to_string : id -> string)
    (id : builtin_ty) (variant_id : VariantId.id) (name : string)
    (nm : names_maps) : names_maps =
  names_maps_add id_to_string (VariantId (TBuiltin id, variant_id)) None name nm

let names_maps_add_function (id_to_string : id -> string)
    ((fid, span) : fun_id * span option) (name : string) (nm : names_maps) :
    names_maps =
  names_maps_add id_to_string (FunId fid) span name nm

let bool_name () = if backend () = Lean then "Bool" else "bool"
let char_name () = if backend () = Lean then "Char" else "char"

(** Small helper to compute the name of an int type *)
let int_name (int_ty : integer_type) : string =
  let isize, usize, i_format, u_format =
    match backend () with
    | FStar | Coq | HOL4 ->
        ("isize", "usize", format_of_string "i%d", format_of_string "u%d")
    | Lean -> ("Isize", "Usize", format_of_string "I%d", format_of_string "U%d")
  in
  match int_ty with
  | Signed Isize -> isize
  | Signed I8 -> Printf.sprintf i_format 8
  | Signed I16 -> Printf.sprintf i_format 16
  | Signed I32 -> Printf.sprintf i_format 32
  | Signed I64 -> Printf.sprintf i_format 64
  | Signed I128 -> Printf.sprintf i_format 128
  | Unsigned Usize -> usize
  | Unsigned U8 -> Printf.sprintf u_format 8
  | Unsigned U16 -> Printf.sprintf u_format 16
  | Unsigned U32 -> Printf.sprintf u_format 32
  | Unsigned U64 -> Printf.sprintf u_format 64
  | Unsigned U128 -> Printf.sprintf u_format 128

let float_name (float_ty : float_type) : string =
  let format =
    match backend () with
    | FStar | Coq | HOL4 -> format_of_string "f%d"
    | Lean -> format_of_string "F%d"
  in
  match float_ty with
  | F16 -> Printf.sprintf format 16
  | F32 -> Printf.sprintf format 32
  | F64 -> Printf.sprintf format 64
  | F128 -> Printf.sprintf format 128

let scalar_name (ty : literal_type) : string =
  match ty with
  | TInt ty -> int_name (Signed ty)
  | TUInt ty -> int_name (Unsigned ty)
  | TFloat ty -> float_name ty
  | TBool -> (
      match backend () with
      | FStar | Coq | HOL4 -> "bool"
      | Lean -> "Bool")
  | TChar -> (
      match backend () with
      | FStar | Coq | HOL4 -> "char"
      | Lean -> "Char")
  | TPureNat -> (
      match backend () with
      | FStar | Coq | HOL4 -> "nat"
      | Lean -> "Nat")
  | TPureInt -> (
      match backend () with
      | FStar | Coq | HOL4 -> "int"
      | Lean -> "Int")
  | TPureString -> (
      match backend () with
      | FStar | Coq | HOL4 -> "string"
      | Lean -> "String")

(** Extraction context.

    Note that the extraction context contains information coming from the LLBC
    AST (not only the pure AST). This is useful for naming, for instance: we use
    the region information to generate the names of the backward functions, etc.
*)
type extraction_ctx = {
  crate : A.crate;
  trans_ctx : trans_ctx;
  names_maps : names_maps;
  indent_incr : int;
      (** The indent increment we insert whenever we need to indent more *)
  use_dep_ite : bool;
      (** For Lean: do we use dependent-if then else expressions?

          Example:
          {[
            if h: b then ... else ...
            -- ^^
            -- makes the if then else dependent
          ]} *)
  trait_decl_id : trait_decl_id option;
      (** If we are extracting a trait declaration, identifies it *)
  trans_types : Pure.type_decl Pure.TypeDeclId.Map.t;
  trans_funs : pure_fun_translation A.FunDeclId.Map.t;
  trans_globals : Pure.global_decl Pure.GlobalDeclId.Map.t;
  functions_with_decreases_clause : PureUtils.FunLoopIdSet.t;
  trans_trait_decls : Pure.trait_decl Pure.TraitDeclId.Map.t;
  trans_trait_impls : Pure.trait_impl Pure.TraitImplId.Map.t;
  types_filter_type_args_map : bool list TypeDeclId.TreeMap.t;
      (** The map to filter the type arguments for the builtin type definitions.

          We need this for type `Vec`, for instance, which takes a useless (in
          the context of the type translation) type argument for the allocator
          which is used, and which we want to remove.

          TODO: it would be cleaner to filter those types in a micro-pass,
          rather than at code generation time. *)
  funs_filter_type_args_map : bool list FunDeclId.TreeMap.t;
      (** Same as {!types_filter_type_args_map}, but for functions *)
  funs_filter_trait_clauses_map : bool list FunDeclId.TreeMap.t;
      (** Same as {!types_filter_type_args_map}, but for functions *)
  trait_impls_filter_type_args_map : bool list TraitImplId.TreeMap.t;
      (** Same as {!types_filter_type_args_map}, but for trait implementations
      *)
  trait_impls_filter_trait_clauses_map : bool list TraitImplId.TreeMap.t;
  extracted_opaque : bool ref;
      (** Set to true if at some point we extract a definition which is opaque,
          meaning we generate an axiom. If yes, and in case the user does not
          use the option [-split-files] we suggest it to the user. *)
  lean_namespace : string option;
      (** For Lean: the namespace name of the crate currently being extracted
          (set once before name registration and preserved across every Lean
          file, including root-level external templates). *)
  in_lean_namespace : bool;
      (** For Lean: [true] when the current file emits declarations inside
          [namespace <ns>], [false] when it emits declarations at Lean root. *)
  open_lean_namespace : bool;
      (** For Lean: [true] when the current file emits [open <ns>] (e.g.
          [FunsExternal_Template.lean] under [-split-files]). *)
  current_decl_prefixes : string list option;
      (** For Lean: [Some prefixes] when emitting references inside a Lean
          declaration or top-level command (absolute [_root_]-anchored enclosing
          namespace prefixes, innermost to outermost, e.g.
          [Some ["a.b.m"; "a.b"; "a"]] for [def m.f] inside [namespace a.b]);
          [None] outside Lean term emission (such as [EmitJson]), where
          [_root_.] qualification must not be applied. *)
  current_decl_group : IdSet.t;
      (** For Lean: identifiers belonging to the declaration or [mutual] group
          currently being extracted. References to these identifiers resolve via
          Lean's local recursive/inductive binders and must not be qualified
          with [_root_.]. *)
}

let extraction_ctx_to_fmt_env (ctx : extraction_ctx) : PrintPure.fmt_env =
  TranslateCore.trans_ctx_to_pure_fmt_env ctx.trans_ctx

let extraction_ctx_to_llbc_fmt_env (ctx : extraction_ctx) : Print.fmt_env =
  TranslateCore.trans_ctx_to_fmt_env ctx.trans_ctx

let name_to_string (ctx : extraction_ctx) =
  PrintPure.name_to_string (extraction_ctx_to_fmt_env ctx)

let ty_to_string (ctx : extraction_ctx) =
  PrintPure.ty_to_string (extraction_ctx_to_fmt_env ctx) false

let type_param_to_string = PrintPure.type_param_to_string

let trait_clause_to_string (ctx : extraction_ctx) =
  PrintPure.trait_clause_to_string (extraction_ctx_to_fmt_env ctx)

let trait_ref_to_string (ctx : extraction_ctx) =
  PrintPure.trait_ref_to_string (extraction_ctx_to_fmt_env ctx) false

let llbc_generic_params_to_strings (ctx : extraction_ctx) =
  Print.generic_params_to_strings (extraction_ctx_to_llbc_fmt_env ctx)

let llbc_generic_args_to_strings (ctx : extraction_ctx) =
  Print.generic_args_to_strings (extraction_ctx_to_llbc_fmt_env ctx)

let dyn_predicate_to_string (ctx : extraction_ctx) =
  PrintPure.dyn_predicate_to_string (extraction_ctx_to_fmt_env ctx)

let trait_decl_id_to_string (ctx : extraction_ctx) =
  PrintPure.trait_decl_id_to_string (extraction_ctx_to_fmt_env ctx)

let trait_decl_ref_to_string (ctx : extraction_ctx) =
  PrintPure.trait_decl_ref_to_string (extraction_ctx_to_fmt_env ctx) false

let type_id_to_string (ctx : extraction_ctx) =
  PrintPure.type_id_to_string (extraction_ctx_to_fmt_env ctx)

let global_decl_id_to_string (ctx : extraction_ctx) =
  PrintPure.global_decl_id_to_string (extraction_ctx_to_fmt_env ctx)

let fun_decl_id_to_string (ctx : extraction_ctx) =
  PrintPure.fun_decl_id_to_string (extraction_ctx_to_fmt_env ctx)

let fun_id_to_string (ctx : extraction_ctx) =
  PrintPure.regular_fun_id_to_string (extraction_ctx_to_fmt_env ctx)

let adt_variant_to_string (span : Meta.span option) (ctx : extraction_ctx) =
  PrintPure.adt_variant_to_string ~span (extraction_ctx_to_fmt_env ctx)

let adt_field_to_string (span : Meta.span option) (ctx : extraction_ctx) =
  PrintPure.adt_field_to_string ~span (extraction_ctx_to_fmt_env ctx)

(** Debugging function, used when communicating name collisions to the user, and
    also to print ids for internal debugging (in case of lookup miss for
    instance). *)
let id_to_string (span : Meta.span option) (id : id) (ctx : extraction_ctx) :
    string =
  let trait_decl_id_to_string (id : A.TraitDeclId.id) : string =
    let trait_name = trait_decl_id_to_string ctx id in
    "trait_decl: " ^ trait_name ^ " (id: " ^ A.TraitDeclId.to_string id ^ ")"
  in
  match id with
  | GlobalId gid -> global_decl_id_to_string ctx gid
  | GlobalPureValueId gid ->
      "@pureGlobalValue(" ^ global_decl_id_to_string ctx gid ^ ")"
  | FunId fid -> fun_id_to_string ctx fid
  | DecreasesProofId (fid, lid) ->
      let fun_name = fun_decl_id_to_string ctx fid in
      let loop =
        match lid with
        | None -> ""
        | Some (lid, is_body) ->
            ", loop: " ^ LoopId.to_string lid
            ^ if is_body then " (body)" else ""
      in
      "decreases proof for function: " ^ fun_name ^ loop
  | TerminationMeasureId (fid, lid) ->
      let fun_name = fun_decl_id_to_string ctx fid in
      let loop =
        match lid with
        | None -> ""
        | Some (lid, is_body) ->
            ", loop: " ^ LoopId.to_string lid
            ^ if is_body then " (body)" else ""
      in
      "termination measure for function: " ^ fun_name ^ loop
  | TypeId id -> "type name: " ^ type_id_to_string ctx id
  | StructId id -> "struct constructor of: " ^ type_id_to_string ctx id
  | VariantId (id, variant_id) ->
      let type_name = type_id_to_string ctx id in
      let variant_name = adt_variant_to_string span ctx id (Some variant_id) in
      "type name: " ^ type_name ^ ", variant name: " ^ variant_name
  | FieldId (id, field_id) ->
      let type_name = type_id_to_string ctx id in
      let field_name = adt_field_to_string span ctx id field_id in
      "type name: " ^ type_name ^ ", field name: " ^ field_name
  | KeywordId -> "keyword"
  | FVarId id -> "var_id: " ^ FVarId.to_string id
  | TraitDeclId id -> "trait_decl_id: " ^ TraitDeclId.to_string id
  | TraitImplId id -> "trait_impl_id: " ^ TraitImplId.to_string id
  | TypeVarId (origin, id) ->
      "type_var_id: " ^ TypeVarId.to_string id ^ " from "
      ^ show_generic_origin origin
  | ConstGenericVarId (origin, id) ->
      "const_generic_var_id: "
      ^ ConstGenericVarId.to_string id
      ^ " from " ^ show_generic_origin origin
  | LocalTraitClauseId (origin, id) ->
      "local_trait_clause_id: " ^ TraitClauseId.to_string id ^ " from "
      ^ show_generic_origin origin
  | TraitDeclConstructorId id ->
      "trait_decl_constructor: " ^ trait_decl_id_to_string id
  | TraitParentClauseId (id, clause_id) ->
      "trait_parent_clause_id: " ^ trait_decl_id_to_string id ^ ", clause_id: "
      ^ TraitClauseId.to_string clause_id
  | TraitTypeId (id, type_id) ->
      let type_name =
        Charon.GAstUtils.get_assoc_type_name ctx.crate id type_id
      in
      "trait_type_id: " ^ trait_decl_id_to_string id ^ ", type name: "
      ^ type_name
  | TraitConstId (id, const_id) ->
      let const_name =
        Charon.GAstUtils.get_assoc_const_name ctx.crate id const_id
      in
      "trait_const_id: " ^ trait_decl_id_to_string id ^ ", const name: "
      ^ const_name
  | TraitMethodId (trait_decl_id, method_id) ->
      let method_name =
        Charon.GAstUtils.get_method_name ctx.crate trait_decl_id method_id
      in
      trait_decl_id_to_string trait_decl_id ^ ", method name: " ^ method_name

let lean_keywords_set : StringSet.t Lazy.t =
  lazy (StringSet.of_list LeanKeywords.lean_keywords)

(** [true] if [s] is a Lean keyword. These need to be escaped with [«...»]. *)
let is_lean_keyword (s : string) : bool =
  StringSet.mem s (Lazy.force lean_keywords_set)

(** [true] if [s] is a name escaped with French quotes ([«...»]). *)
let is_quoted_name (s : string) : bool =
  let len = String.length s in
  len >= 4 && String.sub s 0 2 = "«" && String.sub s (len - 2) 2 = "»"

(** Escape a name so that it is a valid identifier for the current backend.

    In Lean, we escape a dot-separated component with French quotes («...») if:
    - it contains a ['-'], which is not a legal character in a Lean identifier;
    - or it is a keyword *used as a full name*: a keyword is illegal only when
      it is the whole identifier, so we escape [end] but not [Foo.end].

    [qualified] must be [true] when the name is printed as a component of a
    qualified name, that is, right after a ['.'] (for instance, the [end] in
    [x.end] or in [def Foo.end]). In this position a keyword is legal, so we
    don't escape it. *)
let escape_name ?(qualified : bool = false) (name : string) : string =
  match backend () with
  | Lean ->
      let parts = String.split_on_char '.' name in
      let escape_keywords = (not qualified) && List.length parts = 1 in
      let escape_part (s : string) : string =
        if is_quoted_name s then s
        else if String.contains s '-' || (escape_keywords && is_lean_keyword s)
        then "«" ^ s ^ "»"
        else s
      in
      String.concat "." (List.map escape_part parts)
  | FStar | Coq | HOL4 -> name

let ctx_add (span : Meta.span) (id : id) (name : string) (ctx : extraction_ctx)
    : extraction_ctx =
  let id_to_string (id : id) : string = id_to_string (Some span) id ctx in
  let names_maps =
    names_maps_add id_to_string id (Some span) name ctx.names_maps
  in
  { ctx with names_maps }

(** Retrieve a name from the names maps, unescaped. Use {!ctx_get} instead if
    you want to print the string into a Lean file. *)
let ctx_get_raw (span : Meta.span option) (id : id) (ctx : extraction_ctx) :
    string =
  let id_to_string (id : id) : string = id_to_string span id ctx in
  names_maps_get span id_to_string id ctx.names_maps

(* Reference: leanprover/lean4:v4.36.0 name resolution and reserved/auxiliary
   name generators:
   - Lean/ResolveName.lean (resolveUsingNamespace, resolveExact, resolveOpenDecls)
   - Lean/Meta/Constructions.lean, Lean/Meta/CtorIdxHInj.lean,
     Lean/Meta/Injective.lean, Lean/Meta/SizeOf.lean, Lean/Meta/IndPredBelow.lean
   - Lean/Meta/Eqns.lean, Lean/Meta/CongrTheorems.lean,
     Lean/Meta/Tactic/FunInd.lean, Lean/Meta/Match/MatchEqs.lean,
     Lean/Elab/PreDefinition/PartialFixpoint/Induction.lean
   Note: Lean also has environment-dependent reserved-name predicates; these
   tables conservatively approximate the fixed and indexed families generated
   for extracted declarations and should be reviewed when upgrading Lean. *)

(** Auxiliary constants automatically generated by Lean directly under a
    [structure] or [inductive] declaration namespace. *)
let lean_inductive_auto_suffixes : StringSet.t =
  StringSet.of_list
    [
      "rec";
      "recOn";
      "casesOn";
      "noConfusion";
      "noConfusionType";
      "ctorIdx";
      "toCtorIdx";
      "ctorElim";
      "ctorElimType";
      "below";
      "brecOn";
      "binductionOn";
      "ibelow";
      "ibrecOn";
      "_sizeOf_inst";
    ]

(** Auxiliary constants automatically generated or reserved by Lean under a
    constructor or enum variant name (e.g. [S.mk.inj], [E.A.elim]). *)
let lean_ctor_auto_suffixes : StringSet.t =
  StringSet.of_list
    [
      "inj"; "injEq"; "hinj"; "noConfusion"; "sizeOf_spec"; "elim"; "_flat_ctor";
    ]

(** Auxiliary constants automatically generated or reserved by Lean under any
    declaration name (e.g. equation, congruence, and functional induction
    theorems). *)
let lean_decl_auto_suffixes : StringSet.t =
  StringSet.of_list
    [
      "eq_def";
      "eq_unfold";
      "congr_simp";
      "fun_cases";
      "fun_cases_unfolding";
      "induct";
      "induct_unfolding";
      "mutual_induct";
      "mutual_induct_unfolding";
      "fixpoint_induct";
      "mutual_fixpoint_induct";
      "coinduct";
      "strong_coinduct";
      "strong_induct";
      "strong_mutual_induct";
      "partial_correctness";
      "mutual_partial_correctness";
      "_unsafe_rec";
    ]

let split_last_dot (s : string) : (string * string) option =
  match String.rindex_opt s '.' with
  | None -> None
  | Some idx ->
      Some
        (String.sub s 0 idx, String.sub s (idx + 1) (String.length s - idx - 1))

let is_nonempty_digits (s : string) (start : int) (len : int) : bool =
  if len <= 0 then false
  else
    let rec loop i =
      if i >= start + len then true
      else
        let c = String.get s i in
        c >= '0' && c <= '9' && loop (i + 1)
    in
    loop start

let has_nat_suffix ~(prefix : string) ?(suffix : string = "") (s : string) :
    bool =
  let plen = String.length prefix in
  let slen = String.length suffix in
  let len = String.length s in
  len > plen + slen
  && String.starts_with ~prefix s
  && String.ends_with ~suffix s
  && is_nonempty_digits s plen (len - plen - slen)

let is_lean_inductive_auto_suffix (leaf : string) : bool =
  StringSet.mem leaf lean_inductive_auto_suffixes
  || has_nat_suffix ~prefix:"rec_" leaf
  || has_nat_suffix ~prefix:"below_" leaf
  || has_nat_suffix ~prefix:"brecOn_" leaf
  || has_nat_suffix ~prefix:"_sizeOf_" leaf
  || has_nat_suffix ~prefix:"_sizeOf_" ~suffix:"_eq" leaf

let is_lean_decl_auto_suffix (leaf : string) : bool =
  StringSet.mem leaf lean_decl_auto_suffixes
  || has_nat_suffix ~prefix:"eq_" leaf
  || has_nat_suffix ~prefix:"hcongr_" leaf
  || has_nat_suffix ~prefix:"match_" leaf
  || has_nat_suffix ~prefix:"_proof_" leaf

(** Compute the absolute ([_root_]-anchored) Lean name of a declaration given
    its home ([InNamespace] vs [AtRoot]). *)
let lean_full_name (home : lean_decl_home) (name : string)
    (ctx : extraction_ctx) : string =
  match (home, ctx.lean_namespace) with
  | InNamespace, Some ns -> ns ^ "." ^ name
  | InNamespace, None | AtRoot, _ -> name

(** Check whether an absolute ([_root_]-anchored) candidate name resolves to an
    emitted crate declaration or a Lean auto-generated/reserved auxiliary
    constant in the crate's global Lean environment. *)
let is_captured_globally (full_cand : string) (nm : names_maps) : bool =
  StringSet.mem full_cand nm.lean_decls
  ||
  match split_last_dot full_cand with
  | None -> false
  | Some (parent, leaf) -> (
      StringSet.mem parent nm.lean_inductive_names
      && is_lean_inductive_auto_suffix leaf
      || StringSet.mem parent nm.lean_ctor_names
         && StringSet.mem leaf lean_ctor_auto_suffixes
      || (StringSet.mem parent nm.lean_decls && is_lean_decl_auto_suffix leaf)
      ||
      match split_last_dot parent with
      | None -> false
      | Some (grandparent, mid) ->
          StringSet.mem grandparent nm.lean_inductive_names
          && ((mid = "ctorIdx" && (leaf = "_impl" || leaf = "hinj"))
             || (mid = "brecOn" || has_nat_suffix ~prefix:"brecOn_" mid)
                && (leaf = "eq" || leaf = "go")))

(** Compute the strict dot-separated prefixes of a Lean declaration name,
    ordered from innermost to outermost (e.g. ["a.b.c"] -> [["a.b"; "a"]]). *)
let lean_decl_strict_prefixes (name : string) : string list =
  let parts = String.split_on_char '.' name in
  let rec aux acc prefix = function
    | [] | [ _ ] -> acc
    | seg :: rest ->
        let prefix = if prefix = "" then seg else prefix ^ "." ^ seg in
        aux (prefix :: acc) prefix rest
  in
  aux [] "" parts

(** Record a Lean crate declaration for namespace-shadowing detection. *)
let ctx_register_lean_decl ?(home : lean_decl_home = InNamespace) (id : id)
    (name : string) (ctx : extraction_ctx) : extraction_ctx =
  if backend () <> Lean then ctx
  else
    let nm = ctx.names_maps in
    let lean_id_homes = IdMap.add id home nm.lean_id_homes in
    let lean_decls =
      StringSet.add (lean_full_name home name ctx) nm.lean_decls
    in
    { ctx with names_maps = { nm with lean_id_homes; lean_decls } }

(** Record additional Lean declarations (such as structure and trait field
    projectors, recursive struct simp lemmas, enum discriminant readers, or
    root-level default constructors) that can shadow references in Lean. *)
let ctx_add_lean_decls ?(home : lean_decl_home = InNamespace)
    (names : string list) (ctx : extraction_ctx) : extraction_ctx =
  if backend () <> Lean then ctx
  else
    let nm = ctx.names_maps in
    let full_names =
      List.map (fun name -> lean_full_name home name ctx) names
    in
    let lean_decls = StringSet.add_list full_names nm.lean_decls in
    { ctx with names_maps = { nm with lean_decls } }

(** Record a non-builtin Lean [structure]/[inductive] declaration name. *)
let ctx_add_lean_inductive_name ?(home : lean_decl_home = InNamespace)
    (name : string) (ctx : extraction_ctx) : extraction_ctx =
  if backend () <> Lean then ctx
  else
    let nm = ctx.names_maps in
    let lean_inductive_names =
      StringSet.add (lean_full_name home name ctx) nm.lean_inductive_names
    in
    { ctx with names_maps = { nm with lean_inductive_names } }

(** Record a non-builtin Lean constructor or enum variant name. *)
let ctx_add_lean_ctor_name ?(home : lean_decl_home = InNamespace)
    (name : string) (ctx : extraction_ctx) : extraction_ctx =
  if backend () <> Lean then ctx
  else
    let nm = ctx.names_maps in
    let lean_ctor_names =
      StringSet.add (lean_full_name home name ctx) nm.lean_ctor_names
    in
    { ctx with names_maps = { nm with lean_ctor_names } }

(** Enter a Lean file-level command scope (e.g. [#guard]) so references are
    qualified against the active file namespace without affecting metadata
    consumers like [EmitJson]. *)
let ctx_enter_lean_file_scope (ctx : extraction_ctx) : extraction_ctx =
  if backend () <> Lean then ctx
  else
    let prefixes =
      if ctx.in_lean_namespace then
        match ctx.lean_namespace with
        | Some ns -> ns :: lean_decl_strict_prefixes ns
        | None -> []
      else []
    in
    {
      ctx with
      current_decl_prefixes = Some prefixes;
      current_decl_group = IdSet.empty;
    }

(** Enter a Lean declaration scope so references shadowed by the active
    enclosing namespace chain are qualified with [_root_.]. *)
let ctx_enter_lean_decl ?(decl_group : IdSet.t = IdSet.empty)
    (decl_name : string) (ctx : extraction_ctx) : extraction_ctx =
  if backend () <> Lean then ctx
  else
    let home = if ctx.in_lean_namespace then InNamespace else AtRoot in
    let full_decl_name = lean_full_name home decl_name ctx in
    {
      ctx with
      current_decl_prefixes = Some (lean_decl_strict_prefixes full_decl_name);
      current_decl_group = decl_group;
    }

(** Qualify a Lean reference with [_root_.] when Lean's global name resolution
    ([Lean.ResolveName.resolveGlobalName]) would match a distinct crate
    declaration or auxiliary constant in a higher-priority or co-priority scope.
*)
let ctx_lean_qualify_if_shadowed (id : id) (raw_name : string)
    (ctx : extraction_ctx) : string =
  if backend () <> Lean || IdSet.mem id ctx.current_decl_group then raw_name
  else
    match
      ( ctx.current_decl_prefixes,
        IdMap.find_opt id ctx.names_maps.lean_id_homes,
        ctx.lean_namespace )
    with
    | None, _, _ | _, None, _ | _, Some InNamespace, None -> raw_name
    | Some decl_prefixes, Some home, _ ->
        let nm = ctx.names_maps in
        let target_full_name = lean_full_name home raw_name ctx in
        let open_namespaces =
          if ctx.open_lean_namespace then
            match ctx.lean_namespace with
            | Some ns -> [ ns ]
            | None -> []
          else []
        in
        (* Mirror Lean.ResolveName.resolveGlobalName (Lean v4.36.0):
           1. resolveUsingNamespace: walks active namespace prefixes from
              innermost to outermost and stops at the first matching scope.
           2. resolveExact (non-atomic names only): checks [_root_.<raw_name>]
              before [open] declarations.
           3. Atomic root lookup + resolveOpenDecls: collected together, so any
              distinct match causes capture or ambiguity. *)
        let rec check_using_namespace = function
          | [] -> `NotReachedTarget
          | ns_prefix :: rest ->
              let cand = ns_prefix ^ "." ^ raw_name in
              if cand = target_full_name then `ResolvedTarget
              else if is_captured_globally cand nm then `Captured
              else check_using_namespace rest
        in
        let is_shadowed =
          match check_using_namespace decl_prefixes with
          | `Captured -> true
          | `ResolvedTarget -> false
          | `NotReachedTarget ->
              let is_atomic = not (String.contains raw_name '.') in
              if (not is_atomic) && raw_name = target_full_name then false
              else if (not is_atomic) && is_captured_globally raw_name nm then
                true
              else
                let step3_cands =
                  (if is_atomic then [ raw_name ] else [])
                  @ List.map
                      (fun open_ns -> open_ns ^ "." ^ raw_name)
                      open_namespaces
                in
                (not (List.mem target_full_name step3_cands))
                || List.exists
                     (fun cand ->
                       cand <> target_full_name && is_captured_globally cand nm)
                     step3_cands
        in
        if is_shadowed then "_root_." ^ target_full_name else raw_name

(** Retrieve a name from the names maps, escaped if needed: the result is meant
    to be printed. See {!escape_name} for the meaning of [qualified]. *)
let ctx_get ?(qualified : bool = false) (span : Meta.span option) (id : id)
    (ctx : extraction_ctx) : string =
  let raw_name = ctx_get_raw span id ctx in
  let name =
    if qualified then raw_name else ctx_lean_qualify_if_shadowed id raw_name ctx
  in
  escape_name ~qualified name

let ctx_get_global (span : Meta.span) (id : A.GlobalDeclId.id)
    (ctx : extraction_ctx) : string =
  ctx_get (Some span) (GlobalId id) ctx

let ctx_get_function (span : Meta.span) (id : fun_id) (ctx : extraction_ctx) :
    string =
  ctx_get (Some span) (FunId id) ctx

let ctx_get_local_function (span : Meta.span) (id : A.FunDeclId.id)
    (lp : (LoopId.id * bool) option) (ctx : extraction_ctx) : string =
  ctx_get_function span (FromLlbc (Pure.FunId id, lp)) ctx

let ctx_get_type (span : Meta.span option) (id : type_id) (ctx : extraction_ctx)
    : string =
  [%sanity_check_opt_span] span (id <> TTuple);
  ctx_get span (TypeId id) ctx

let ctx_get_local_type (span : Meta.span) (id : TypeDeclId.id)
    (ctx : extraction_ctx) : string =
  ctx_get_type (Some span) (TAdtId id) ctx

let ctx_get_builtin_type (span : Meta.span option) (id : builtin_ty)
    (ctx : extraction_ctx) : string =
  ctx_get_type span (TBuiltin id) ctx

let ctx_get_trait_constructor (span : Meta.span) (id : trait_decl_id)
    (ctx : extraction_ctx) : string =
  ctx_get (Some span) (TraitDeclConstructorId id) ctx

let ctx_get_trait_decl (span : Meta.span) (id : trait_decl_id)
    (ctx : extraction_ctx) : string =
  ctx_get (Some span) (TraitDeclId id) ctx

let ctx_get_trait_impl (span : Meta.span) (id : trait_impl_id)
    (ctx : extraction_ctx) : string =
  ctx_get (Some span) (TraitImplId id) ctx

let ctx_get_trait_const (span : Meta.span) (id : trait_decl_id)
    (const_id : assoc_const_id) (ctx : extraction_ctx) : string =
  ctx_get (Some span) (TraitConstId (id, const_id)) ctx

let ctx_get_trait_type (span : Meta.span) (id : trait_decl_id)
    (type_id : assoc_type_id) (ctx : extraction_ctx) : string =
  ctx_get (Some span) (TraitTypeId (id, type_id)) ctx

let ctx_get_trait_method (span : Meta.span) (id : trait_decl_id)
    (method_id : trait_method_id) (ctx : extraction_ctx) : string =
  ctx_get (Some span) (TraitMethodId (id, method_id)) ctx

let ctx_get_trait_parent_clause (span : Meta.span) (id : trait_decl_id)
    (clause : trait_clause_id) (ctx : extraction_ctx) : string =
  ctx_get (Some span) (TraitParentClauseId (id, clause)) ctx

let ctx_get_var (span : Meta.span) (id : FVarId.id) (ctx : extraction_ctx) :
    string =
  ctx_get (Some span) (FVarId id) ctx

(** This warrants explanations. Charon supports several levels of nested
    binders; however there are currently only two cases where we bind
    non-lifetime variables: at the top-level of each item, and for each method
    inside a trait_decl/trait_impl. Moreover, we use `Free` vars to identify
    item-bound vars. This means that we can identify which binder a variable
    comes from without rigorously tracking binder levels, which is what this
    function does. Note that the `de_bruijn_id`s are wrong anyway because we
    kept charon's binding levels but forgot all the region binders. *)
let origin_from_de_bruijn_var (var : 'a de_bruijn_var) : generic_origin * 'a =
  match var with
  | Bound (_, id) -> (Method, id)
  | Free id -> (Item, id)

let ctx_get_type_var (span : Meta.span) (origin : generic_origin)
    (id : TypeVarId.id) (ctx : extraction_ctx) : string =
  ctx_get (Some span) (TypeVarId (origin, id)) ctx

let ctx_get_const_generic_var (span : Meta.span) (origin : generic_origin)
    (id : ConstGenericVarId.id) (ctx : extraction_ctx) : string =
  ctx_get (Some span) (ConstGenericVarId (origin, id)) ctx

let ctx_get_local_trait_clause (span : Meta.span) (origin : generic_origin)
    (id : TraitClauseId.id) (ctx : extraction_ctx) : string =
  ctx_get (Some span) (LocalTraitClauseId (origin, id)) ctx

let ctx_get_field ?(qualified : bool = false) (span : Meta.span)
    (type_id : type_id) (field_id : FieldId.id) (ctx : extraction_ctx) : string
    =
  ctx_get ~qualified (Some span) (FieldId (type_id, field_id)) ctx

let ctx_get_struct (span : Meta.span) (def_id : type_id) (ctx : extraction_ctx)
    : string =
  ctx_get (Some span) (StructId def_id) ctx

let ctx_get_variant (span : Meta.span) (def_id : type_id)
    (variant_id : VariantId.id) (ctx : extraction_ctx) : string =
  ctx_get (Some span) (VariantId (def_id, variant_id)) ctx

let ctx_get_decreases_proof (span : Meta.span) (def_id : A.FunDeclId.id)
    (loop_id : (LoopId.id * bool) option) (ctx : extraction_ctx) : string =
  ctx_get (Some span) (DecreasesProofId (def_id, loop_id)) ctx

let ctx_get_termination_measure (span : Meta.span) (def_id : A.FunDeclId.id)
    (loop_id : (LoopId.id * bool) option) (ctx : extraction_ctx) : string =
  ctx_get (Some span) (TerminationMeasureId (def_id, loop_id)) ctx

let ctx_lookup_fun_decl_info (ctx : extraction_ctx) (id : A.FunDeclId.id) :
    pure_fun_translation option =
  A.FunDeclId.Map.find_opt id ctx.trans_funs

(** Small helper to compute the name of a unary operation *)
let unop_name (unop : unop) : string =
  match unop with
  | Not ty -> (
      match backend () with
      | FStar -> (
          match ty with
          | None -> "not"
          | Some int_ty -> int_name int_ty ^ "_not")
      | Lean -> begin
          match ty with
          | None -> "¬"
          | Some _ -> "~~~"
        end
      | Coq -> if Option.is_none ty then "negb" else "scalar_not"
      | HOL4 -> "~")
  | Neg (int_ty : integer_type) -> (
      match backend () with
      | Lean -> "-."
      | _ -> int_name int_ty ^ "_neg")
  | ArrayToSlice -> (
      match backend () with
      | Lean -> "Std.Array.to_slice"
      | _ -> "array_to_slice")
  | Cast _ ->
      (* We never directly use the unop name in this case *)
      raise (Failure "Unsupported")

(** Small helper to compute the name of a binary operation (note that many
    binary operations like "less than" are extracted to primitive operations,
    like [<]). *)
let named_binop_name (binop : binop) : string =
  let add_int_name int_ty =
    (* Remark: the Lean case is actually not used *)
    match backend () with
    | Lean -> int_name int_ty ^ "."
    | FStar | Coq | HOL4 -> int_name int_ty ^ "_"
  in
  match binop with
  | Div (_, ty) -> add_int_name ty ^ "div"
  | Rem (_, ty) -> add_int_name ty ^ "rem"
  | Add (_, ty) -> add_int_name ty ^ "add"
  | Sub (_, ty) -> add_int_name ty ^ "sub"
  | Mul (_, ty) -> add_int_name ty ^ "mul"
  | Lt ty -> add_int_name (PureUtils.literal_as_integer ty) ^ "lt"
  | Le ty -> add_int_name (PureUtils.literal_as_integer ty) ^ "le"
  | Ge ty -> add_int_name (PureUtils.literal_as_integer ty) ^ "ge"
  | Gt ty -> add_int_name (PureUtils.literal_as_integer ty) ^ "gt"
  | BitXor ty -> add_int_name ty ^ "xor"
  | BitAnd ty -> add_int_name ty ^ "and"
  | BitOr ty -> add_int_name ty ^ "or"
  | Shl (_, ty, _) -> add_int_name ty ^ "shl"
  | Shr (_, ty, _) -> add_int_name ty ^ "shr"
  | BoolAnd -> "bool_and"
  | BoolOr -> "bool_or"
  | BoolXor -> "bool_xor"
  | _ -> raise (Failure "Unreachable")

let dyn_constructor () = "Dyn.mk" (* TODO: backends other than Lean *)
let dyn_ty = "Dyn"

(** A list of keywords/identifiers used by the backend and with which we want to
    check collision.

    Remark: this is useful mostly to look for collisions when generating names
    for *variables*. *)
let keywords () =
  let named_unops =
    unop_name (Not None)
    :: List.map
         (fun it -> unop_name (Not (Some (Signed it))))
         T.all_signed_int_types
    @ List.map (fun it -> unop_name (Neg (Signed it))) T.all_signed_int_types
  in
  let mk_binops (ty : integer_type) =
    let lit_ty : literal_type =
      match ty with
      | Signed it -> TInt it
      | Unsigned it -> TUInt it
    in
    [
      Div (OPanic, ty);
      Rem (OPanic, ty);
      Add (OPanic, ty);
      Sub (OPanic, ty);
      Mul (OPanic, ty);
      Lt lit_ty;
      Le lit_ty;
      Ge lit_ty;
      Gt lit_ty;
      BitXor ty;
      BitAnd ty;
      BitOr ty;
      Shl (OPanic, ty, ty);
      Shr (OPanic, ty, ty);
    ]
  in
  let named_binops =
    List.map named_binop_name
      (List.flatten (List.map mk_binops T.all_int_types))
  in
  let misc =
    match backend () with
    | FStar ->
        [
          "assert";
          "assert_norm";
          "assume";
          "else";
          "end";
          "fun";
          "fn";
          "FStar";
          "FStar.Mul";
          "if";
          "in";
          "include";
          "int";
          "let";
          "list";
          "match";
          "open";
          "rec";
          "scalar_cast";
          "then";
          "type";
          "Type0";
          "Type";
          "unit";
          "val";
          "with";
        ]
    | Coq ->
        [
          "assert";
          "Arguments";
          "Axiom";
          "char_of_byte";
          "Check";
          "Declare";
          "Definition";
          "else";
          "end";
          "End";
          "fun";
          "Fixpoint";
          "if";
          "in";
          "int";
          "Inductive";
          "Import";
          "let";
          "Lemma";
          "match";
          "Module";
          "not";
          "Notation";
          "Proof";
          "Qed";
          "rec";
          "Record";
          "Require";
          "Scope";
          "Search";
          "SearchPattern";
          "Set";
          "then";
          (* [tt] is unit *)
          "tt";
          "type";
          "Type";
          "unit";
          "with";
        ]
    | Lean ->
        (* Identifiers defined by Aeneas' Lean library which translated
           identifiers must not collide with. Genuine Lean keywords are handled
           separately, by escaping them (see [is_lean_keyword]). *)
        [
          "BuiltinFn";
          "BuiltinFnMut";
          "BuiltinFnOnce";
          "Pi";
          "Std.Array.empty";
          "opaque_defs";
          "toStr";
          dyn_constructor ();
        ]
    | HOL4 ->
        [
          "Axiom";
          "case";
          "Definition";
          "else";
          "End";
          "fix";
          "fix_exec";
          "fn";
          "fun";
          "if";
          "in";
          "int";
          "Inductive";
          "let";
          "of";
          "Proof";
          "QED";
          "then";
          "Theorem";
        ]
  in
  List.concat [ named_unops; named_binops; misc ]

let builtin_adts () : (builtin_ty * string) list =
  (* We voluntarily omit the type [Error]: it is never directly
     referenced in the generated translation, and easily collides
     with user-defined types *)
  match backend () with
  | Lean ->
      [
        (TResult, "Result");
        (TLoopResult, "ControlFlow");
        (TFuel, "Nat");
        (TArray, "Array");
        (TSlice, "Slice");
        (TStr, "Str");
        (TRawPtr Mut, "MutRawPtr");
        (TRawPtr Const, "ConstRawPtr");
      ]
  | Coq | FStar | HOL4 ->
      [
        (TResult, "result");
        (TLoopResult, "control_flow");
        (TFuel, if backend () = HOL4 then "num" else "nat");
        (TArray, "array");
        (TSlice, "slice");
        (TStr, "str");
        (TRawPtr Mut, "mut_raw_ptr");
        (TRawPtr Const, "const_raw_ptr");
      ]

let builtin_struct_constructors () : (builtin_ty * string) list =
  match backend () with
  | Lean -> [ (TArray, "Array.make") ]
  | Coq -> [ (TArray, "mk_array") ]
  | FStar -> [ (TArray, "mk_array") ]
  | HOL4 -> [ (TArray, "mk_array") ]

let builtin_variants () : (builtin_ty * VariantId.id * string) list =
  match backend () with
  | FStar ->
      [
        (TResult, result_ok_id, "Ok");
        (TResult, result_fail_id, "Fail");
        (TLoopResult, loop_result_continue_id, "Cont");
        (TLoopResult, loop_result_break_id, "Done");
        (TError, error_failure_id, "Failure");
        (TError, error_out_of_fuel_id, "OutOfFuel");
        (* No Fuel::Zero on purpose *)
        (* No Fuel::Succ on purpose *)
      ]
  | Coq ->
      [
        (TResult, result_ok_id, "Ok");
        (TResult, result_fail_id, "Fail_");
        (TLoopResult, loop_result_continue_id, "Cont");
        (TLoopResult, loop_result_break_id, "Done");
        (TError, error_failure_id, "Failure");
        (TError, error_out_of_fuel_id, "OutOfFuel");
        (TFuel, fuel_zero_id, "O");
        (TFuel, fuel_succ_id, "S");
      ]
  | Lean ->
      [
        (TResult, result_ok_id, "ok");
        (TResult, result_fail_id, "fail");
        (TError, error_failure_id, "panic");
        (TLoopResult, loop_result_continue_id, "cont");
        (TLoopResult, loop_result_break_id, "done");
        (* No Fuel::Zero on purpose *)
        (* No Fuel::Succ on purpose *)
      ]
  | HOL4 ->
      [
        (TResult, result_ok_id, "Ok");
        (TResult, result_fail_id, "Fail");
        (TLoopResult, loop_result_continue_id, "Cont");
        (TLoopResult, loop_result_break_id, "Done");
        (TError, error_failure_id, "Failure");
        (* No Fuel::Zero on purpose *)
        (* No Fuel::Succ on purpose *)
      ]

let builtin_pure_functions () : (pure_builtin_fun_id * string) list =
  match backend () with
  | FStar ->
      [
        (Return, "return");
        (Fail, "fail");
        (Assert, "massert");
        (FuelDecrease, "decrease");
        (FuelEqZero, "is_zero");
        (UpdateAtIndex Slice, "slice_update_usize");
        (UpdateAtIndex Array, "array_update_usize");
        (IndexAtIndex Slice, "slice_index_usize");
        (IndexAtIndex Array, "array_index_usize");
        (IndexMutAtIndex Slice, "slice_index_mut_usize");
        (IndexMutAtIndex Array, "array_index_mut_usize");
        (ToResult, "return");
      ]
  | Coq ->
      (* We don't provide [FuelDecrease] and [FuelEqZero] on purpose *)
      [
        (Return, "return_");
        (Fail, "fail_");
        (Assert, "massert");
        (UpdateAtIndex Slice, "slice_update_usize");
        (UpdateAtIndex Array, "array_update_usize");
        (IndexAtIndex Slice, "slice_index_usize");
        (IndexAtIndex Array, "array_index_usize");
        (IndexMutAtIndex Slice, "slice_index_mut_usize");
        (IndexMutAtIndex Array, "array_index_mut_usize");
        (ToResult, "return_");
      ]
  | Lean ->
      (* We don't provide [FuelDecrease] and [FuelEqZero] on purpose *)
      [
        (Return, "return");
        (Fail, "fail_");
        (Assert, "massert");
        (Discriminant, "read_discriminant");
        (UpdateAtIndex Slice, "Slice.update");
        (UpdateAtIndex Array, "Array.update");
        (IndexAtIndex Slice, "Slice.index_usize");
        (IndexAtIndex Array, "Array.index_usize");
        (IndexMutAtIndex Slice, "Slice.index_mut_usize");
        (IndexMutAtIndex Array, "Array.index_mut_usize");
        (ToResult, "lift");
        (ResultUnwrapMut, "core.result.Result.unwrap.mut");
        (GetTarget, "get_target");
        (TargetFeatureEnabled, "target_feature_enabled");
      ]
  | HOL4 ->
      (* We don't provide [FuelDecrease] and [FuelEqZero] on purpose *)
      [
        (Return, "return");
        (Fail, "fail");
        (Assert, "massert");
        (UpdateAtIndex Slice, "slice_update_usize");
        (UpdateAtIndex Array, "array_update_usize");
        (IndexAtIndex Slice, "slice_index_usize");
        (IndexAtIndex Array, "array_index_usize");
        (IndexMutAtIndex Slice, "slice_index_mut_usize");
        (IndexMutAtIndex Array, "array_index_mut_usize");
        (ToResult, "return");
      ]

let names_map_init () : names_map_init =
  {
    keywords = keywords ();
    builtin_adts = builtin_adts ();
    builtin_structs = builtin_struct_constructors ();
    builtin_variants = builtin_variants ();
    builtin_pure_functions = builtin_pure_functions ();
  }

(** Initialize names maps with a proper set of keywords/names coming from the
    target language/prover. *)
let initialize_names_maps () : names_maps =
  let init = names_map_init () in
  let prefix = if backend () = Lean then "Std." else "" in
  let mk_int_name s = prefix ^ int_name s in
  let int_names = List.map mk_int_name T.all_int_types in
  let keywords =
    List.concat [ [ bool_name (); char_name () ]; int_names; init.keywords ]
  in
  let names_set = StringSet.empty in
  let name_to_id = StringMap.empty in
  (* We fist initialize [id_to_name] as empty, because the id of a keyword is [KeywordId].
   * Also note that we don't need this mapping for keywords: we insert keywords only
   * to check collisions. *)
  let id_to_name = IdMap.empty in
  let names_map = { id_to_name; name_to_id; names_set } in
  let unsafe_names_map = empty_unsafe_names_map in
  let strict_names_map = empty_names_map in
  (* For debugging - we are creating bindings for builtin types and functions, so
   * it is ok if we simply use the "show" function (those aren't simply identified
   * by numbers) *)
  let id_to_string = show_id in
  (* Add the keywords as strict collisions *)
  let strict_names_map =
    List.fold_left
      (fun nm name ->
        (* There is duplication in the keywords so we don't check the collisions
           while registering them (what is important is that there are no collisions
           between keywords and user-defined identifiers) *)
        names_map_add_unchecked (KeywordId, None) name nm)
      strict_names_map keywords
  in
  let nm =
    {
      names_map;
      unsafe_names_map;
      strict_names_map;
      adt_projectors = StringSet.empty;
      lean_id_homes = IdMap.empty;
      lean_decls = StringSet.empty;
      lean_inductive_names = StringSet.empty;
      lean_ctor_names = StringSet.empty;
    }
  in
  (* Then we add:
   * - the builtin types
   * - the builtin struct constructors
   * - the builtin variants
   * - the builtin functions
   *)
  let nm =
    List.fold_left
      (fun nm (type_id, name) ->
        names_maps_add_builtin_type id_to_string type_id name nm)
      nm init.builtin_adts
  in
  let nm =
    List.fold_left
      (fun nm (type_id, name) ->
        names_maps_add_builtin_struct id_to_string type_id name nm)
      nm init.builtin_structs
  in
  let nm =
    List.fold_left
      (fun nm (type_id, variant_id, name) ->
        names_maps_add_builtin_variant id_to_string type_id variant_id name nm)
      nm init.builtin_variants
  in
  let builtin_functions =
    List.map
      (fun (fid, name) -> ((Pure fid, None), name))
      init.builtin_pure_functions
  in
  let nm =
    List.fold_left
      (fun nm (fid, name) -> names_maps_add_function id_to_string fid name nm)
      nm builtin_functions
  in
  (* Return *)
  nm

(** Compute the qualified for a type definition/declaration.

    For instance: "type", "and", etc.

    Remark: can return [None] for some backends like HOL4. *)
let type_decl_kind_to_qualif (span : Meta.span) (kind : decl_kind)
    (type_kind : type_decl_kind option) : string option =
  match backend () with
  | FStar -> (
      match kind with
      | SingleNonRec -> Some "type"
      | SingleRec -> Some "type"
      | MutRecFirst -> Some "type"
      | MutRecInner -> Some "and"
      | MutRecLast -> Some "and"
      | Builtin -> Some "assume type"
      | Declared -> Some "val")
  | Coq -> (
      match (kind, type_kind) with
      | SingleNonRec, Some Tuple -> Some "Definition"
      | SingleNonRec, Some Enum -> Some "Inductive"
      | SingleNonRec, Some Struct -> Some "Record"
      | (SingleRec | MutRecFirst), Some _ -> Some "Inductive"
      | (MutRecInner | MutRecLast), Some _ ->
          (* Coq doesn't support groups of mutually recursive definitions which mix
           * records and inductives: we convert everything to records if this happens
           *)
          Some "with"
      | (Builtin | Declared), None -> Some "Axiom"
      | SingleNonRec, None ->
          (* This is for traits *)
          Some "Record"
      | _ ->
          [%craise] span
            ("Unexpected: (" ^ show_decl_kind kind ^ ", "
            ^ Print.option_to_string show_type_decl_kind type_kind
            ^ ")"))
  | Lean -> (
      match kind with
      | SingleNonRec -> (
          match type_kind with
          | Some Tuple -> Some "def"
          | Some Struct -> Some "structure"
          | _ -> Some "inductive")
      | SingleRec | MutRecFirst | MutRecInner | MutRecLast -> Some "inductive"
      | Builtin -> Some "axiom"
      | Declared -> Some "axiom")
  | HOL4 -> None

(** Compute the qualified for a function definition/declaration.

    For instance: "let", "let rec", "and", etc.

    Remark: can return [None] for some backends like HOL4. *)
let fun_decl_kind_to_qualif (kind : decl_kind) : string option =
  match backend () with
  | FStar -> (
      match kind with
      | SingleNonRec -> Some "let"
      | SingleRec -> Some "let rec"
      | MutRecFirst -> Some "let rec"
      | MutRecInner -> Some "and"
      | MutRecLast -> Some "and"
      | Builtin -> Some "assume val"
      | Declared -> Some "val")
  | Coq -> (
      match kind with
      | SingleNonRec -> Some "Definition"
      | SingleRec -> Some "Fixpoint"
      | MutRecFirst -> Some "Fixpoint"
      | MutRecInner -> Some "with"
      | MutRecLast -> Some "with"
      | Builtin -> Some "Axiom"
      | Declared -> Some "Axiom")
  | Lean -> (
      match kind with
      | SingleNonRec -> Some "def"
      | SingleRec -> Some "def"
      | MutRecFirst -> Some "def"
      | MutRecInner -> Some "def"
      | MutRecLast -> Some "def"
      | Builtin -> Some "axiom"
      | Declared -> Some "axiom")
  | HOL4 -> None

(** Compute the qualifier to add after the definition. *)
let fun_decl_kind_to_post_qualif (kind : decl_kind) : string option =
  match backend () with
  | FStar | Coq | HOL4 -> None
  | Lean -> (
      match kind with
      | SingleNonRec | Builtin | Declared -> None
      | SingleRec | MutRecFirst | MutRecInner | MutRecLast ->
          Some "partial_fixpoint")

(** The type of types.

    In Lean, [~poly:true] prints [Type _] so that generic type parameters are
    universe-polymorphic: generic code sometimes needs to manipulate types which
    live in universes higher than [Type]. For instance, adding effects to
    [Result] can push it to a higher universe: an effect which
    nondeterministically picks a value of any [Type] puts [Result] in [Type 1],
    so a function type [A -> Result B] lives at least in [Type 1].

    Use [~poly:false] where Lean can't infer the level.

    TODO: move inside the formatter? *)
let type_keyword ~(poly : bool) (span : Meta.span) =
  match backend () with
  | FStar -> "Type0"
  | Coq -> "Type"
  | Lean -> if poly then "Type _" else "Type"
  | HOL4 -> [%craise] span "Unexpected"

(** Helper *)
let name_last_elem_as_ident (span : Meta.span) (n : llbc_name) : string =
  let n = LlbcAstUtils.strip_target_suffix n in
  match Collections.List.last n with
  | PeIdent (s, _) -> s
  | _ -> [%craise] span "Unexpected"

(** Append the target suffix (if any) to a name string. *)
let append_target_suffix (name : string) (target_suffix : string option) :
    string =
  match target_suffix with
  | None -> name
  | Some target -> name ^ "_" ^ target

(** Helper

    Prepare a name. The first id elem is always the crate: if it is the local
    crate, we remove it. We ignore disambiguators (there may be collisions, but
    we check if there are). *)
let ctx_prepare_name (meta : T.item_meta) (ctx : extraction_ctx)
    (name : llbc_name) : llbc_name =
  (* Rmk.: initially we only filtered the disambiguators equal to 0 *)
  match name with
  | [ _ ] -> name
  | (PeIdent (crate, _) as id) :: name ->
      if crate = ctx.crate.name then name else id :: name
  | _ ->
      [%craise] meta.span
        ("Unexpected name shape: "
        ^ TranslateCore.name_to_string ctx.trans_ctx name)

let opt_ctx_prepare_name (meta : T.item_meta) (ctx : extraction_ctx)
    (name : llbc_name) : llbc_name =
  if meta.is_local then ctx_prepare_name meta ctx name else name

(** Helper *)
let ctx_compute_simple_name (meta : T.item_meta) (ctx : extraction_ctx)
    (name : llbc_name) : string list =
  (* Rmk.: initially we only filtered the disambiguators equal to 0 *)
  let name = opt_ctx_prepare_name meta ctx name in
  name_to_simple_name ctx.trans_ctx name

(** Helper *)
let ctx_compute_simple_type_name = ctx_compute_simple_name

(** Helper *)
let ctx_compute_type_name_no_suffix (ctx : extraction_ctx)
    (item_meta : Types.item_meta) (name : llbc_name) : string =
  let name = opt_rename_llbc_name item_meta.attr_info name in
  flatten_name (ctx_compute_simple_type_name item_meta ctx name)

(** Provided a basename, compute a type name.

    This is an auxiliary helper that we use to compute type declaration names,
    but also for instance field and variant names when we need to add the name
    of the type as a prefix. *)
let ctx_compute_type_name (item_meta : Types.item_meta) (ctx : extraction_ctx)
    (name : llbc_name) =
  let name = ctx_compute_type_name_no_suffix ctx item_meta name in
  match backend () with
  | FStar -> StringUtils.lowercase_first_letter (name ^ "_t")
  | Coq | HOL4 -> name ^ "_t"
  | Lean -> name

(** Inputs:
    - type name
    - field id
    - field name

    Note that fields don't always have names, but we still need to generate some
    names if we want to extract the structures to records. For nameless fields,
    we generate a name based on the index.

    Note that in most situations we extract structures with nameless fields to
    tuples, meaning generating names by using indices shouldn't be too much of a
    problem. *)
let ctx_compute_field_name (def : type_decl) (field_meta : Meta.attr_info)
    (ctx : extraction_ctx) (def_name : llbc_name) (field_id : FieldId.id)
    (field_name : string option) : string =
  (* If the user did not provide a name, use the field index. *)
  let field_name_s =
    Option.value field_name ~default:(FieldId.to_string field_id)
  in
  (* Replace the name of the field if the user annotated it with the [rename] attribute. *)
  let field_name_s = Option.value field_meta.rename ~default:field_name_s in
  (* Prefix the name with the name of the type, if necessary (some backends don't
     support field name collisions) *)
  let def_name = opt_rename_llbc_name def.item_meta.attr_info def_name in
  let name =
    if !Config.record_fields_short_names then
      if field_name = None then (* TODO: this is a bit ugly *)
        "_" ^ field_name_s
      else field_name_s
    else
      ctx_compute_type_name_no_suffix ctx def.item_meta def_name
      ^ "_" ^ field_name_s
  in
  match backend () with
  | Lean | HOL4 -> name
  | Coq | FStar -> StringUtils.lowercase_first_letter name

(** Inputs:
    - type name
    - variant name *)
let ctx_compute_variant_name (ctx : extraction_ctx) (def : type_decl)
    (variant : variant) : string =
  (* Replace the name of the variant if the user annotated it with the [rename] attribute. *)
  let variant =
    Option.value variant.variant_attr_info.rename ~default:variant.variant_name
  in
  match backend () with
  | FStar | Coq | HOL4 ->
      let variant = to_camel_case variant in
      (* Prefix the name of the variant with the name of the type, if necessary
         (some backends don't support collision of variant names) *)
      if !variant_concatenate_type_name then
        StringUtils.capitalize_first_letter
          (ctx_compute_type_name_no_suffix ctx def.item_meta def.item_meta.name
          ^ "_" ^ variant)
      else variant
  | Lean -> variant

(** Structure constructors are used when constructing structure values.

    For instance, in F*:
    {[
      type pair = { x : nat; y : nat }
      let p : pair = Mkpair 0 1
    ]}

    Inputs:
    - type name *)
let ctx_compute_struct_constructor (def : type_decl) (ctx : extraction_ctx)
    (basename : llbc_name) : string =
  let tname = ctx_compute_type_name def.item_meta ctx basename in
  ExtractBuiltin.mk_struct_constructor tname

(** Small helper to convert a function/const name to a name used at extraction.

    In practice we need to preprocess the name *before* giving it to this
    function. *)
let ctx_fun_global_name_to_extract_string (meta : T.item_meta)
    (ctx : extraction_ctx) (fname : llbc_name) : string =
  (* Check if the function is a method implementation for a blanket impl.
     If it is the case, add a path element to avoid name collisions *)
  let rec is_blanket_method (name : llbc_name) : bool =
    match name with
    | [] | [ _ ] -> false
    | [ PeImpl (ImplElemTrait (_, impl_trait, _)); _ ] ->
        (* This is a trait impl method: check if the impl is a blanket impl *)
        let args = impl_trait.binder_value.generics in
        begin
          match args.types with
          | TVar _ :: _ -> true
          | _ -> false
        end
    | _ :: name -> is_blanket_method name
  in
  let is_blanket = is_blanket_method (LlbcAstUtils.strip_target_suffix fname) in
  [%ldebug "fname: " ^ name_to_string ctx fname];
  let fname = ctx_compute_simple_name meta ctx fname in
  (* Add the blanket path elem if the method is a blanket method *)
  let fname =
    if is_blanket then
      let fname, last = Collections.List.pop_last fname in
      fname @ [ "Blanket"; last ]
    else fname
  in
  let fname = flatten_name fname in
  match backend () with
  | FStar | Coq | HOL4 -> StringUtils.lowercase_first_letter fname
  | Lean -> fname

(** Helper function: generate a suffix for a function name, i.e., generates a
    suffix like "_loop", "loop1", etc. to append to a function name.

    Note that this function does not take into account the fact that the
    function may be a loop body (i.e., the continuation used by a loop
    fixed-point): this is done by [default_fun_suffix]. *)
let default_fun_loop_suffix (num_loops : int)
    (loop_id : (LoopId.id * bool) option) (loop_pos : int list) : string =
  match loop_id with
  | None -> ""
  | Some _ ->
      (* If this is for a loop, generally speaking, we append the loop index.
         If this function admits only one loop, we omit it. *)
      if num_loops = 1 then "_loop"
      else
        String.concat ""
          (List.map (fun id -> "_loop" ^ string_of_int id) loop_pos)

(** A helper function: generates a function suffix, including the body suffix
    when the boolean in [loop_id] is [true]. *)
let default_fun_suffix (num_loops : int) (loop_id : (LoopId.id * bool) option)
    (loop_pos : int list) : string =
  let loop_suffix = default_fun_loop_suffix num_loops loop_id loop_pos in
  let body_suffix =
    match loop_id with
    | Some (_, true) -> (
        match Config.backend () with
        | Lean -> ".body"
        | _ -> "_body")
    | _ -> ""
  in
  loop_suffix ^ body_suffix

(** Compute the name of a regular (non-builtin) function.

    In practice we need to preprocess the name *before* giving it to this
    function.

    Inputs:
    - function basename (TODO: shouldn't appear for builtin functions?...)
    - number of loops in the function (useful to check if we need to use indices
      to derive unique names for the loops for instance - if there is exactly
      one loop, we don't need to use indices)
    - loop id (if pertinent) TODO: use the fun id for the builtin functions. *)
let ctx_compute_fun_name_base (meta : T.item_meta) (ctx : extraction_ctx)
    (fname : llbc_name) (num_loops : int) (loop_id : (LoopId.id * bool) option)
    (loop_pos : int list) : string =
  let fname = ctx_fun_global_name_to_extract_string meta ctx fname in
  (* Compute the suffix *)
  let suffix = default_fun_suffix num_loops loop_id loop_pos in
  (* Concatenate *)
  fname ^ suffix

let ctx_compute_trait_decl_name (ctx : extraction_ctx) (trait_decl : trait_decl)
    : string =
  let llbc_name =
    opt_rename_llbc_name trait_decl.item_meta.attr_info
      trait_decl.item_meta.name
  in
  ctx_compute_type_name trait_decl.item_meta ctx llbc_name

let ctx_compute_trait_impl_name_raw (ctx : extraction_ctx)
    (trait_impl_id : trait_impl_id) : string =
  let trait_impl =
    [%unwrap_opt_span] None
      (Charon.GAstUtils.TraitImpls.find_opt trait_impl_id ctx.crate.trait_impls)
      "Missing trait impl, probably because of an error which happened before"
  in
  [%ldebug "trait_impl: " ^ name_to_string ctx trait_impl.item_meta.name];
  let span = trait_impl.item_meta.span in
  let trait_decl =
    [%unwrap_with_span] span
      (Charon.GAstUtils.TraitDecls.find_opt trait_impl.impl_trait.id
         ctx.crate.trait_decls)
      "Missing trait declaration, probably because of an error which happened \
       before"
  in
  (* We derive the trait impl name from the implemented trait.

     For instance, if this implementation is an instance of `trait::Trait`
     for `<foo::Foo, u32>` (i.e., `impl trait::Trait<u32> for foo::Foo` in the
     source code) we generate the name: "foo.FooTraitU32".

     Importantly, we make sure the generated name is independent of the place
     where the instance has been defined (it is indepedent of the file, etc.).

     Note that if the user provided a [rename] attribute, we simply use that.
  *)
  match trait_impl.item_meta.attr_info.rename with
  | None -> (
      let params = trait_impl.generics in
      let args = trait_impl.impl_trait.generics in
      let name =
        ctx_prepare_name trait_impl.item_meta ctx trait_decl.item_meta.name
      in
      (* Check if the impl is a blanket impl and add a suffix to avoid name
             clashes if it is the case *)
      let is_blanket =
        match args.types with
        | TVar _ :: _ -> true
        | _ -> false
      in
      let add_blanket_suffix n = if is_blanket then n @ [ "Blanket" ] else n in
      (* Check if the user provided a rename attribute: if it is the case we
             simply use it *)
      match trait_impl.item_meta.attr_info.rename with
      | Some rename ->
          let name = rename_llbc_name rename name in
          let name =
            trait_name_with_generics_to_simple_name ctx.trans_ctx name params
              args
          in
          let name = add_blanket_suffix name in
          flatten_name name
      | _ ->
          (* No renaming.

             Check if it is a blanket impl, in which case we use the trait name. *)
          if is_blanket then
            let params = trait_impl.generics in
            let args = trait_impl.impl_trait.generics in
            let name =
              ctx_prepare_name trait_impl.item_meta ctx
                trait_decl.item_meta.name
            in
            let name =
              opt_rename_llbc_name trait_impl.item_meta.attr_info name
            in
            trait_name_with_generics_to_simple_name ctx.trans_ctx name params
              args
            |> add_blanket_suffix |> flatten_name
          else
            (* Retrieve the self type *)
            let self, args =
              match args.types with
              | self :: types -> (self, { args with types })
              | _ ->
                  (* A trait reference has at least one type parameter, for Self *)
                  [%internal_error] span
            in
            [%ldebug
              let fmt = Print.crate_to_fmt_env ctx.crate in
              "- self type:\n"
              ^ Print.ty_to_string fmt self
              ^ "\n- args without self type:\n"
              ^ Print.generic_args_to_string fmt args];
            (* Generate the name for the self type *)
            let nm_ctx = Charon.NameMatcher.ctx_from_crate ctx.crate in
            let self_name =
              match self with
              | TAdt { id; generics; builtin = None } -> (
                  (* Lookup the ADT *)
                  match
                    Charon.GAstUtils.TypeDecls.find_opt id ctx.crate.type_decls
                  with
                  | None ->
                      [%save_error] span
                        "Missing type declaration, probably because of an \
                         error which happened before";
                      "__UNKNOWN__" ^ TypeDeclId.to_string id
                  | Some decl ->
                      let name =
                        opt_ctx_prepare_name decl.item_meta ctx
                          decl.item_meta.name
                      in
                      name_with_generics_to_simple_name ctx.trans_ctx name
                        params generics
                      |> flatten_name)
              | _ ->
                  let name =
                    NameMatcher.ty_to_pattern nm_ctx
                      ExtractName.default_to_pat_config trait_impl.generics self
                  in
                  name_matcher_expr_to_simple_name (Some span) name
            in

            (* Generate the name for the trait *)
            let trait_name =
              name_with_generics_to_simple_name ctx.trans_ctx
                trait_decl.item_meta.name params args
              |> flatten_name_no_sep
            in
            [%ldebug "trait_name: " ^ trait_name];

            (* Put together *)
            let name = flatten_name [ self_name; "Insts"; trait_name ] in
            [%ldebug "Final name: " ^ name];
            name)
  | Some name -> name

let ctx_compute_trait_impl_name_aux (ctx : extraction_ctx)
    (trait_impl_id : trait_impl_id) : string =
  let name = ctx_compute_trait_impl_name_raw ctx trait_impl_id in
  (* Additional modifications to make sure we comply with the backends restrictions *)
  match backend () with
  | FStar -> StringUtils.lowercase_first_letter name
  | Coq | HOL4 | Lean -> name

let ctx_compute_trait_impl_name (ctx : extraction_ctx) (trait_impl : trait_impl)
    : string =
  ctx_compute_trait_impl_name_aux ctx trait_impl.def_id

let ctx_compute_trait_decl_constructor (ctx : extraction_ctx)
    (trait_decl : trait_decl) : string =
  let name = ctx_compute_trait_decl_name ctx trait_decl in
  ExtractBuiltin.mk_struct_constructor name

(** Helper to derive names for parent trait clauses and for variables for trait
    instances.

    We derive the name from the type of the clause (i.e., the trait ref the
    clause implements). For instance, if a trait clause is for the trait ref
    "Trait<Box<usize>", we generate a name like "traitBoxUsizeInst". This is
    more meaningful that giving it a generic name with an index (such as
    "parent_clause_1" or "inst3").

    Because we want to be precise when deriving the name, we use the original
    LLBC types, that is the types from before the translation to pure, which
    simplifies types like boxes and references. *)
let ctx_compute_trait_clause_name (ctx : extraction_ctx)
    (current_def_name : Types.name) (params : Types.generic_params)
    (clauses : Types.trait_param list) (clause_id : trait_clause_id) : string =
  (* We derive the name of the clause from the trait instance.
     For instance, if the clause gives us an instance of `Foo<u32>`,
     we generate a name along the lines of "fooU32Inst".
  *)
  let clause =
    (* If the current def and the trait decl referenced by the clause
       are in the same namespace, we try to simplify the names. We do so by
       removing the common prefixes in their names.

       For instance, if we have:
       {[
         // This is file traits.rs
         trait Parent {}

         trait Child : Parent {}
       ]}
       For the parent clause of trait [Child] we would like to generate
       the name: "ParentInst", rather than "traitParentInst".
    *)
    let prefix = Some current_def_name in
    let clause =
      List.find (fun (c : Types.trait_param) -> c.clause_id = clause_id) clauses
    in
    (* Note that we ignore the binder *)
    let clause_trait = clause.trait.binder_value in
    (* *)
    let trait_id = clause_trait.id in
    (* The declaration may be missing because of an error *)
    match
      Charon.GAstUtils.TraitDecls.find_opt trait_id ctx.crate.trait_decls
    with
    | None -> [ "clause" ]
    | Some impl_trait_decl ->
        let args = clause_trait.generics in
        trait_name_with_generics_to_simple_name ctx.trans_ctx ~prefix
          impl_trait_decl.item_meta.name params args
  in
  String.concat "" clause

let ctx_compute_trait_parent_clause_name (ctx : extraction_ctx)
    (trait_decl : trait_decl) (clause : trait_param) : string =
  (* We derive the name of the clause from the trait instance.
     For instance, if the clause gives us an instance of `Foo<u32>`,
     we generate a name along the lines of "fooU32Inst".
  *)
  (* We need to lookup the LLBC definitions, to have the original instantiation *)
  let clause =
    let current_def_name = trait_decl.item_meta.name in
    let params = trait_decl.llbc_generics in
    ctx_compute_trait_clause_name ctx current_def_name params
      trait_decl.llbc_parent_clauses clause.clause_id
  in
  let clause =
    if !Config.record_fields_short_names then clause
    else ctx_compute_trait_decl_name ctx trait_decl ^ "_" ^ clause
  in
  let clause = clause ^ "Inst" in
  match backend () with
  | FStar -> StringUtils.lowercase_first_letter clause
  | Coq | HOL4 | Lean -> clause

let ctx_compute_trait_type_name (ctx : extraction_ctx) (trait_decl : trait_decl)
    (item : string) : string =
  let name =
    if !Config.record_fields_short_names then item
    else ctx_compute_trait_decl_name ctx trait_decl ^ "_" ^ item
  in
  (* Constants are usually all capital letters.
     Some backends do not support field names starting with a capital letter,
     and it may be weird to lowercase everything (especially as it may lead
     to more name collisions): we add a prefix when necessary.
     For instance, it gives: "U" -> "tU"
     Note that for some backends we prepend the type name (because those backends
     can't disambiguate fields coming from different ADTs if they have the same
     names), and thus don't need to add a prefix starting with a lowercase.
  *)
  match backend () with
  | FStar -> "t" ^ name
  | Coq | Lean | HOL4 -> name

let ctx_compute_trait_const_name (ctx : extraction_ctx)
    (trait_decl : trait_decl) (item : string) : string =
  let name =
    if !Config.record_fields_short_names then item
    else ctx_compute_trait_decl_name ctx trait_decl ^ "_" ^ item
  in
  (* See [trait_type_name] *)
  match backend () with
  | FStar -> "c" ^ name
  | Coq | Lean | HOL4 -> name

let ctx_compute_trait_method_name (ctx : extraction_ctx)
    (trait_decl : trait_decl) (item_name : string) : string =
  if !Config.record_fields_short_names then item_name
  else ctx_compute_trait_decl_name ctx trait_decl ^ "_" ^ item_name

let ctx_compute_trait_type_clause_name (ctx : extraction_ctx)
    (trait_decl : trait_decl) (item : string) (clause : trait_param) : string =
  (* TODO: improve - it would be better to not use indices *)
  ctx_compute_trait_type_name ctx trait_decl item
  ^ "_clause_"
  ^ TraitClauseId.to_string clause.clause_id

(** Generates a variable basename.

    Inputs:
    - the set of names used in the context so far
    - the basename we got from the symbolic execution, if we have one
    - the type of the variable (can be useful for heuristics, in order not to
      always use "x" for instance, whenever naming anonymous variables)

    Note that once the formatter generated a basename, we add an index if
    necessary to prevent name clashes: the burden of name clashes checks is thus
    on the caller's side. *)
let ctx_compute_var_basename (span : Meta.span) (ctx : extraction_ctx)
    (basename : string option) (ty : ty) : string =
  (* Small helper to derive var names from ADT type names.

     We do the following:
     - convert the type name to snake case
     - take the first letter of every "letter group"
     Ex.: "HashMap" -> "hash_map" -> "hm"
  *)
  let name_from_type_ident (name : string) : string =
    let cl = to_snake_case name in
    let cl = String.split_on_char '_' cl in
    let cl = List.filter (fun s -> String.length s > 0) cl in
    [%sanity_check] span (List.length cl > 0);
    let cl = List.map (fun s -> s.[0]) cl in
    StringUtils.string_of_chars cl
  in
  (* If there is a basename, we use it *)
  match basename with
  | Some basename -> (
      (* This should be a no-op *)
      match Config.backend () with
      | Lean -> basename
      | FStar | Coq | HOL4 -> to_snake_case basename)
  | None -> (
      (* No basename: we use the first letter of the type *)
      match ty with
      | TAdt (type_id, generics) -> (
          match type_id with
          | TTuple ->
              (* The "pair" case is frequent enough to have its special treatment *)
              if List.length generics.types = 2 then "p" else "t"
          | TBuiltin TResult -> "r"
          | TBuiltin TError -> ConstStrings.error_basename
          | TBuiltin TFuel -> ConstStrings.fuel_basename
          | TBuiltin TSum -> "s"
          | TBuiltin TLoopResult -> "r"
          | TBuiltin TArray -> "a"
          | TBuiltin TSlice -> "s"
          | TBuiltin TStr -> "s"
          | TBuiltin (TRawPtr _) -> "p"
          | TAdtId adt_id ->
              let def =
                Charon.GAstUtils.TypeDecls.find adt_id
                  ctx.trans_ctx.type_ctx.type_decls
              in
              (* Derive the var name from the last ident of the type name
                 Ex.: ["hashmap"; "HashMap"] ~~> "HashMap" -> "hash_map" -> "hm"
              *)
              (* The name shouldn't be empty, and its last element (after we remove
                 the target architecture suffix) should be an ident *)
              let name = LlbcAstUtils.strip_target_suffix def.item_meta.name in
              let cl = Collections.List.last name in
              name_from_type_ident (TypesUtils.as_ident cl))
      | TVar _ -> (
          (* TODO: use "t" also for F* *)
          match backend () with
          | FStar -> "x" (* lacking inspiration here... *)
          | Coq | Lean | HOL4 -> "t" (* lacking inspiration here... *))
      | TLiteral lty -> (
          match lty with
          | TBool -> "b"
          | TChar -> "c"
          | TInt _ | TUInt _ -> "i"
          | TFloat _ -> "fl"
          | TPureNat -> "n"
          | TPureInt -> "i"
          | TPureString -> "s")
      | TArrow _ -> "f"
      | TTraitType (trait_ref, type_id) ->
          let name =
            Charon.GAstUtils.get_assoc_type_name ctx.crate
              trait_ref.trait_decl_ref.trait_decl_id type_id
          in
          name_from_type_ident name
      | TNever | TError -> "x"
      | TDynTrait _ -> "dyn")

(** Generates a type variable basename. *)
let ctx_compute_type_var_basename (_ctx : extraction_ctx) (basename : string) :
    string =
  (* Rust type variables are snake-case and start with a capital letter *)
  match backend () with
  | FStar ->
      (* This is *not* a no-op: this removes the capital letter *)
      to_snake_case basename
  | HOL4 ->
      (* In HOL4, type variable names must start with "'" *)
      "'" ^ to_snake_case basename
  | Coq | Lean -> basename

(** Generates a const generic variable basename. *)
let ctx_compute_const_generic_var_basename (_ctx : extraction_ctx)
    (basename : string) : string =
  (* Rust type variables are snake-case and start with a capital letter *)
  match backend () with
  | FStar | HOL4 ->
      (* This is *not* a no-op: this removes the capital letter *)
      to_snake_case basename
  | Coq | Lean -> basename

(** Return a base name for a trait clause. We might add a suffix to prevent
    collisions.

    In the traduction we explicitely manipulate the trait clause instances, that
    is we introduce one input variable for each trait clause. *)
let ctx_compute_trait_clause_basename (ctx : extraction_ctx)
    (current_def_name : Types.name) (params : Types.generic_params)
    (clause_id : trait_clause_id) : string =
  (* This is similar to {!ctx_compute_trait_parent_clause_name}: we
     derive the name from the trait reference (i.e., from the type) *)
  let clause =
    ctx_compute_trait_clause_name ctx current_def_name params
      params.trait_clauses clause_id
  in
  let clause = clause ^ "Inst" in
  match backend () with
  | FStar | Coq | HOL4 -> StringUtils.lowercase_first_letter clause
  | Lean -> clause

let trait_self_clause_basename = "self_clause"

(** Appends an index to a name - we use this to generate unique names: when
    doing so, the role of the formatter is just to concatenate indices to names,
    the responsability of finding a proper index is delegated to helper
    functions. *)
let name_append_index (basename : string) (i : int) : string =
  basename ^ string_of_int i

let basename_to_unique (ctx : extraction_ctx) (name : string) =
  let collision s =
    (* Note that we ignore the "unsafe" names which contain in particular
       field names: we want to allow using field names for variables if
       the backend allows such collisions *)
    StringSet.mem s ctx.names_maps.names_map.names_set
    || StringSet.mem s ctx.names_maps.strict_names_map.names_set
  in
  basename_to_unique_aux collision name_append_index name

(** Generate a unique type variable name and add it to the context *)
let ctx_add_type_var (span : Meta.span) (origin : generic_origin)
    (basename : string) (id : TypeVarId.id) (ctx : extraction_ctx) :
    extraction_ctx * string =
  let name = ctx_compute_type_var_basename ctx basename in
  let name = basename_to_unique ctx name in
  let ctx = ctx_add span (TypeVarId (origin, id)) name ctx in
  (ctx, escape_name name)

(** Generate a unique const generic variable name and add it to the context *)
let ctx_add_const_generic_var (span : Meta.span) (origin : generic_origin)
    (basename : string) (id : ConstGenericVarId.id) (ctx : extraction_ctx) :
    extraction_ctx * string =
  let name = ctx_compute_const_generic_var_basename ctx basename in
  let name = basename_to_unique ctx name in
  let ctx = ctx_add span (ConstGenericVarId (origin, id)) name ctx in
  (ctx, escape_name name)

(** See {!ctx_add_type_var} *)
let ctx_add_type_vars (span : Meta.span) (origin : generic_origin)
    (vars : (string * TypeVarId.id) list) (ctx : extraction_ctx) :
    extraction_ctx * string list =
  List.fold_left_map
    (fun ctx (name, id) -> ctx_add_type_var span origin name id ctx)
    ctx vars

(** Generate a unique variable name and add it to the context *)
let ctx_add_var (span : Meta.span) (basename : string) (id : FVarId.id)
    (ctx : extraction_ctx) : extraction_ctx * string =
  let name = basename_to_unique ctx basename in
  let ctx = ctx_add span (FVarId id) name ctx in
  (ctx, escape_name name)

(** Generate a unique trait clause name and add it to the context *)
let ctx_add_local_trait_clause (span : Meta.span) (origin : generic_origin)
    (basename : string) (id : TraitClauseId.id) (ctx : extraction_ctx) :
    extraction_ctx * string =
  let name = basename_to_unique ctx basename in
  let ctx = ctx_add span (LocalTraitClauseId (origin, id)) name ctx in
  (ctx, escape_name name)

(** See {!ctx_add_var} *)
let ctx_add_vars (span : Meta.span) (vars : fvar list) (ctx : extraction_ctx) :
    extraction_ctx * string list =
  List.fold_left_map
    (fun ctx (v : fvar) ->
      let name = ctx_compute_var_basename span ctx v.basename v.ty in
      ctx_add_var span name v.id ctx)
    ctx vars

let ctx_add_type_params (span : Meta.span) (origin : generic_origin)
    (vars : type_param list) (ctx : extraction_ctx) :
    extraction_ctx * string list =
  List.fold_left_map
    (fun ctx (var : type_param) ->
      ctx_add_type_var span origin var.name var.index ctx)
    ctx vars

let ctx_add_const_generic_params (span : Meta.span) (origin : generic_origin)
    (vars : const_generic_param list) (ctx : extraction_ctx) :
    extraction_ctx * string list =
  List.fold_left_map
    (fun ctx (var : const_generic_param) ->
      ctx_add_const_generic_var span origin var.name var.index ctx)
    ctx vars

(** Returns the lists of names for:
    - the type variables
    - the const generic variables
    - the trait clauses

    For the [current_name_def] and the [llbc_generics]: we use them to derive
    pretty names for the trait clauses. See {!ctx_compute_trait_clause_name} for
    additional information. *)
let ctx_add_local_trait_clauses (span : Meta.span)
    (current_def_name : Types.name) (origin : generic_origin)
    (llbc_generics : Types.generic_params) (clauses : trait_param list)
    (ctx : extraction_ctx) : extraction_ctx * string list =
  List.fold_left_map
    (fun ctx (c : trait_param) ->
      let basename =
        ctx_compute_trait_clause_basename ctx current_def_name llbc_generics
          c.clause_id
      in
      ctx_add_local_trait_clause span origin basename c.clause_id ctx)
    ctx clauses

(** Returns the lists of names for:
    - the type variables
    - the const generic variables
    - the trait clauses

    For the [current_name_def] and the [llbc_generics]: we use them to derive
    pretty names for the trait clauses. See {!ctx_compute_trait_clause_name} for
    additional information. *)
let ctx_add_generic_params (span : Meta.span) (current_def_name : Types.name)
    (origin : generic_origin) (llbc_generics : Types.generic_params)
    (generics : generic_params) (ctx : extraction_ctx) :
    extraction_ctx * string list * string list * string list =
  let { types; const_generics; trait_clauses } = generics in
  let ctx, tys = ctx_add_type_params span origin types ctx in
  let ctx, cgs = ctx_add_const_generic_params span origin const_generics ctx in
  let ctx, tcs =
    ctx_add_local_trait_clauses span current_def_name origin llbc_generics
      trait_clauses ctx
  in
  (ctx, tys, cgs, tcs)

(** Reserve a set of names in the names map so that {!basename_to_unique} will
    avoid them when generating fresh names.

    This is used to prevent generic parameter names from clashing with trait
    field names: we reserve the field names before generating parameter names.
*)
let ctx_reserve_names (names : string list) (ctx : extraction_ctx) :
    extraction_ctx =
  let names_map = ctx.names_maps.names_map in
  let names_set =
    List.fold_left
      (fun s name -> StringSet.add name s)
      names_map.names_set names
  in
  let names_map = { names_map with names_set } in
  { ctx with names_maps = { ctx.names_maps with names_map } }

let ctx_add_adt_projector_names (decl_name : string) (field_names : string list)
    (ctx : extraction_ctx) : extraction_ctx =
  let names_maps = ctx.names_maps in
  let names_maps =
    {
      names_maps with
      adt_projectors =
        StringSet.add_list
          (List.map (fun f -> decl_name ^ "." ^ f) field_names)
          names_maps.adt_projectors;
    }
  in
  { ctx with names_maps }

(** The part of a function or global's provenance that affects its extracted
    name. *)
type extractable_item_source =
  | AdtConstructorSource
  | TraitImplSource of T.trait_impl_ref * T.trait_decl_ref * T.assoc_item_id
  | TraitDefaultSource
  | OtherSource

let extractable_global_source (src : global_source) : extractable_item_source =
  match src with
  | TraitImplGlobal (impl_ref, trait_ref, const_id, _) ->
      TraitImplSource (impl_ref, trait_ref, T.AssocIdConst const_id)
  | TraitDefaultGlobal _ -> TraitDefaultSource
  | _ -> OtherSource

let extractable_fun_source (ctx : extraction_ctx) (src : fun_source) :
    extractable_item_source =
  match src with
  | AdtConstructorFun -> AdtConstructorSource
  | TraitImplFun (impl_ref, trait_ref, method_id, _) ->
      TraitImplSource (impl_ref, trait_ref, T.AssocIdMethod method_id)
  | TraitDefaultFun _ -> TraitDefaultSource
  | GlobalInitializerFun global -> (
      match GlobalDeclId.Map.find_opt global.id ctx.trans_globals with
      | Some global -> extractable_global_source global.src
      | None -> OtherSource)
  | _ -> OtherSource

let fun_source_is_trait_default (ctx : extraction_ctx) (src : fun_source) : bool
    =
  match extractable_fun_source ctx src with
  | TraitDefaultSource -> true
  | _ -> false

(** This helper factors out the logic to generate global decls and function
    names. The subtlety comes from trait implementations: if the declaration
    comes from a trait implementation, we want to prefix the name with the name
    of the trait impl, which is not the name of the impl block (as we do for
    declarations that live in regular impl blocks).

    - [is_trait_decl_field]: [true] if we are computing the name of a field in a
      trait declaration, [false] if we are computing the name of a function
      declaration. *)
let ctx_compute_fun_global_name_no_suffix (item_meta : T.item_meta)
    (src : extractable_item_source) ~(is_trait_decl_field : bool)
    (ctx : extraction_ctx) : string =
  let span = item_meta.span in
  (* Extract target suffix from the function's own name before any overriding *)
  let _, target_suffix = LlbcAstUtils.extract_target_suffix item_meta.name in
  (* Rename the declaration if the user added a [rename] attribute.

     We have to do something peculiar for the implementation of trait
     methods/const:
     - we look up the meta information of the method/const *declaration*
       because this is where the attribute is.
     - we prefix the method/const name with the trait impl name, which is computed
       in a specific manner

     Note that if the user also added an attribute for the *implementation*,
     we keep this one.
  *)
  match src with
  | TraitImplSource (trait_impl_ref, trait_decl_ref, item_id) ->
      let item_meta =
        if Option.is_some item_meta.attr_info.rename then item_meta
        else
          (* Lookup the trait declaration to find the method/const declaration's
             meta info (where the [rename] attribute lives). *)
          Option.value
            (match
               TraitDeclId.Map.find_opt trait_decl_ref.id ctx.trans_trait_decls
             with
            | None -> None
            | Some trait_decl -> (
                match item_id with
                | T.AssocIdMethod method_id -> (
                    match
                      List.find_opt
                        (fun meth -> meth.method_id = method_id)
                        trait_decl.methods
                    with
                    | None -> None
                    | Some meth -> Some meth.item_meta)
                | T.AssocIdConst _ ->
                    (* TODO: missing item meta information *)
                    None
                | T.AssocIdType _ -> None))
            (* We use the decl meta info as a default value *)
            ~default:item_meta
      in
      let rename = item_meta.attr_info.rename in
      let item_name =
        match rename with
        | Some name -> name
        | None ->
            Charon.GAstUtils.get_assoc_item_name ctx.crate trait_decl_ref.id
              item_id
      in

      (* Use the trait impl name *)
      let trait_impl_name =
        ctx_compute_trait_impl_name_aux ctx trait_impl_ref.id
      in
      let name = flatten_name [ trait_impl_name; item_name ] in
      (* Append target suffix if this is a per-target method *)
      append_target_suffix name target_suffix
  | _ ->
      let llbc_name = opt_rename_llbc_name item_meta.attr_info item_meta.name in
      [%ldebug "llbc_name after renaming: " ^ name_to_string ctx llbc_name];
      (* We add the suffix "constructor" if the function was synthesized by rustc
         from an ADT constructor used as a function *)
      let llbc_name =
        match src with
        | AdtConstructorSource ->
            llbc_name @ [ PeIdent ("constructor", Disambiguator.zero) ]
        | _ -> llbc_name
      in
      (* When a trait method/const has a default implementation, this becomes a [fun_decl]
         that we may want to extract. By default, its name is [Trait::method], which
         for lean creates a name clash with the method name as a field in the trait
         struct. We therefore rename these function items to avoid the name clash by
         adding the "default" suffix.
      *)
      let llbc_name =
        (* A default implementation is a declaration that does not define a trait decl field
           (remember that we use opaque fun declarations for the method of trait declarations)
           and yet belongs to a trait *decl* block. *)
        if is_trait_decl_field then llbc_name
        else
          match src with
          | TraitDefaultSource ->
              llbc_name @ [ PeIdent ("default", Disambiguator.zero) ]
          | _ -> llbc_name
      in
      [%ldebug
        "llbc_name after adding 'default' suffix (for default methods): "
        ^ name_to_string ctx llbc_name];

      (* If the option is on, always put the method in the [impl] subnamespace
         to prevent collision with field projectors. *)
      if !Config.method_names_in_impl_namespace then
        let llbc_name =
          match List.rev llbc_name with
          | e :: (PeImpl _ :: _ as name) ->
              List.rev (e :: PeIdent ("impl", Disambiguator.of_int 0) :: name)
          | _ -> llbc_name
        in
        ctx_fun_global_name_to_extract_string item_meta ctx llbc_name
      else
        (* Generate a name and check whether it collides with a field projector *)
        let name =
          ctx_fun_global_name_to_extract_string item_meta ctx llbc_name
        in
        if StringSet.mem name ctx.names_maps.adt_projectors then
          (* Add an name elem "impl" just before the last *)
          let llbc_name =
            match List.rev llbc_name with
            | e :: name ->
                List.rev (e :: PeIdent ("impl", Disambiguator.of_int 0) :: name)
            | _ -> [%internal_error] span
          in
          ctx_fun_global_name_to_extract_string item_meta ctx llbc_name
        else name

let ctx_compute_fun_name_no_suffix (item_meta : T.item_meta) (src : fun_source)
    ~(is_trait_decl_field : bool) (ctx : extraction_ctx) : string =
  ctx_compute_fun_global_name_no_suffix item_meta
    (extractable_fun_source ctx src)
    ~is_trait_decl_field ctx

let ctx_compute_global_name_no_suffix (item_meta : T.item_meta)
    (src : global_source) (ctx : extraction_ctx) : string =
  ctx_compute_fun_global_name_no_suffix item_meta
    (extractable_global_source src)
    ~is_trait_decl_field:false ctx

(** Register the name of a global declaration.

    Note that we only register the name of the global itself, not the name of
    its initializer body: the body is inlined into the global definition at
    extraction time, so it is never referred to by name. The loops the body may
    contain, on the other hand, are extracted as ordinary functions and get
    their names registered through {!ctx_add_fun_decl}. *)
let ctx_add_global_decl (def : global_decl) (ctx : extraction_ctx) :
    extraction_ctx =
  let name = ctx_compute_global_name_no_suffix def.item_meta def.src ctx in
  let id = GlobalId def.def_id in
  let ctx = ctx_add def.item_meta.span id name ctx in
  let is_anon_const =
    match GlobalDeclId.Map.find_opt def.def_id ctx.crate.global_decls with
    | Some g -> LlbcAstUtils.global_decl_is_anon_const g
    | None -> false
  in
  if Option.is_none def.builtin_info && not is_anon_const then
    let is_opaque =
      match FunDeclId.Map.find_opt def.body_id ctx.trans_funs with
      | Some trans -> Option.is_none trans.f.body
      | None -> false
    in
    let home =
      if !Config.split_files && is_opaque then AtRoot else InNamespace
    in
    ctx_register_lean_decl ~home id name ctx
  else ctx

let ctx_compute_fun_name (def : fun_decl) (is_trait_decl_field : bool)
    (ctx : extraction_ctx) : string =
  let fname =
    ctx_compute_fun_name_no_suffix def.item_meta def.src ~is_trait_decl_field
      ctx
  in
  (* Compute the suffix *)
  let suffix = default_fun_suffix def.num_loops def.loop_id def.loop_pos in
  (* Concatenate *)
  fname ^ suffix

(** Generates the name of the termination measure used to prove/reason about
    termination. The generated code uses this clause where needed, but its body
    must be defined by the user.

    F* and Lean only.

    Inputs:
    - function id: this is especially useful to identify whether the function is
      an builtin function or a local function
    - function basename
    - the number of loops in the parent function. This is used for the same
      purpose as in [llbc_name].
    - loop identifier, if this is for a loop *)
let ctx_compute_termination_measure_name (decl : fun_decl)
    (ctx : extraction_ctx) : string =
  let fname =
    ctx_compute_fun_name_no_suffix decl.item_meta decl.src
      ~is_trait_decl_field:false ctx
  in
  let lp_suffix =
    default_fun_suffix decl.num_loops decl.loop_id decl.loop_pos
  in
  (* Compute the suffix *)
  let suffix =
    match Config.backend () with
    | FStar -> "_decreases"
    | Lean -> "_terminates"
    | Coq | HOL4 -> [%craise] decl.item_meta.span "Unexpected"
  in
  (* Concatenate *)
  fname ^ lp_suffix ^ suffix

(** Generates the name of the proof used to prove/reason about termination. The
    generated code uses this clause where needed, but its body must be defined
    by the user.

    Lean only.

    Inputs:
    - function id: this is especially useful to identify whether the function is
      an builtin function or a local function
    - function basename
    - the number of loops in the parent function. This is used for the same
      purpose as in [llbc_name].
    - loop identifier, if this is for a loop *)
let ctx_compute_decreases_proof_name (decl : fun_decl) (ctx : extraction_ctx) :
    string =
  let fname =
    ctx_compute_fun_name_no_suffix decl.item_meta decl.src
      ~is_trait_decl_field:false ctx
  in
  let lp_suffix =
    default_fun_suffix decl.num_loops decl.loop_id decl.loop_pos
  in
  (* Compute the suffix *)
  let suffix =
    match Config.backend () with
    | Lean -> "_decreases"
    | FStar | Coq | HOL4 -> [%craise] decl.item_meta.span "Unexpected"
  in
  (* Concatenate *)
  fname ^ lp_suffix ^ suffix

let ctx_add_decreases_proof (def : fun_decl) (ctx : extraction_ctx) :
    extraction_ctx =
  let name = ctx_compute_decreases_proof_name def ctx in
  ctx_add def.item_meta.span
    (DecreasesProofId (def.def_id, def.loop_id))
    name ctx

let ctx_add_termination_measure (def : fun_decl) (ctx : extraction_ctx) :
    extraction_ctx =
  let name = ctx_compute_termination_measure_name def ctx in
  let id = TerminationMeasureId (def.def_id, def.loop_id) in
  let ctx = ctx_add def.item_meta.span id name ctx in
  if Option.is_none def.builtin_info then
    ctx_register_lean_decl ~home:InNamespace id name ctx
  else ctx

(* TODO: move to Extract *)
let ctx_add_fun_decl (def : fun_decl) (ctx : extraction_ctx) : extraction_ctx =
  (* A global initializer body is not a function: it is registered as a global
     (see [ctx_add_global_decl]) and inlined into the global definition, so it
     has no function name of its own (and reusing the global's name would clash).
     We thus skip it here. Note that the loops it may contain are *not* global
     bodies (they are ordinary auxiliary functions) and are registered normally. *)
  if def.is_global_decl_body then ctx
  else
    let def_id = def.def_id in
    (* Add the function name *)
    let def_name = ctx_compute_fun_name def false ctx in
    let fun_id = (Pure.FunId def_id, def.loop_id) in
    let id = FunId (FromLlbc fun_id) in
    let ctx = ctx_add def.item_meta.span id def_name ctx in
    if Option.is_none def.builtin_info then
      let is_opaque = Option.is_none def.body in
      let home =
        if !Config.split_files && is_opaque then AtRoot else InNamespace
      in
      ctx_register_lean_decl ~home id def_name ctx
    else ctx

let ctx_compute_type_decl_name (ctx : extraction_ctx) (def : type_decl) : string
    =
  ctx_compute_type_name def.item_meta ctx def.item_meta.name
