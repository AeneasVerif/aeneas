(** This file declares external identifiers that we catch to map them to
    definitions coming from the standard libraries in our backends.

    TODO: there misses trait **implementations** *)

open Config
include ExtractBuiltinCore
include ExtractBuiltinLean
open NameMatcher (* TODO: include? *)
include ExtractName (* TODO: only open? *)

let log = Logging.builtin_log

let builtin_globals () : Pure.builtin_global_info list =
  let mk_int_global (ty : string) (name : string) : Pure.builtin_global_info =
    let rust_name = "core::num::{" ^ ty ^ "}::" ^ name in
    let extract_name =
      let sep = if backend () = Lean then "." else "_" in
      "core" ^ sep ^ "num" ^ sep
      ^ StringUtils.capitalize_first_letter ty
      ^ sep ^ name
    in
    { rust_name; extract_name; can_fail = false }
  in
  let mk_ints_globals name =
    List.map (fun ty -> mk_int_global ty name) all_int_names
  in
  let unit_metadata : Pure.builtin_global_info =
    {
      rust_name = "UNIT_METADATA";
      extract_name = "UNIT_METADATA";
      can_fail = false;
    }
  in
  List.concat
    ([
       mk_ints_globals "MIN";
       mk_ints_globals "MAX";
       mk_ints_globals "BITS";
       [
         (* UNIT_METADATA should be eliminated through a micro-pass and should
            never appear in the code. *)
         unit_metadata;
       ];
     ]
    @ mk_lean_only lean_builtin_consts)

(** A crate may depend on several versions of a third-party crate. Charon then
    disambiguates the name of this crate: if a crate depends on [rand_core] 0.9
    and 0.10, the items of one of them are named [rand_core#1::...]. Which one
    depends on the crate we extract.

    The patterns of the builtin definitions do not mention this disambiguator.
    So that a model applies whichever copy of the crate it is, we register every
    pattern about a third-party crate for the first disambiguators too. The
    disambiguator is set on all the occurrences of the crate in the pattern (a
    pattern like [rand_core::{rand_core::RngCore<rand_core::UnwrapErr<@R>>}] is
    about a single crate).

    Remark: a model is then used for all the versions of the crate. If a version
    has an item with the same name and a different signature, the generated code
    does not type-check. *)
let max_crate_disambiguator = 3

let rec pattern_set_crate_disambiguator (crate : string) (d : int) (p : pattern)
    : pattern =
  let map_elem (e : pattern_elem) : pattern_elem =
    match e with
    | PIdent (id, d', g) ->
        PIdent (id, d', generic_args_set_crate_disambiguator crate d g)
    | PImpl e -> PImpl (expr_set_crate_disambiguator crate d e)
    | PWild -> PWild
  in
  match List.map map_elem p with
  | PIdent (id, 0, g) :: p when id = crate -> PIdent (id, d, g) :: p
  | p -> p

and expr_set_crate_disambiguator (crate : string) (d : int) (e : expr) : expr =
  let fe = expr_set_crate_disambiguator crate d in
  match e with
  | EComp p -> EComp (pattern_set_crate_disambiguator crate d p)
  | EPrimAdt (adt, g) ->
      EPrimAdt (adt, generic_args_set_crate_disambiguator crate d g)
  | ERef (r, e, k) -> ERef (r, fe e, k)
  | EArrow (inputs, output) -> EArrow (List.map fe inputs, Option.map fe output)
  | ERawPtr (m, e) -> ERawPtr (m, fe e)
  | EVar _ | ENever -> e

and generic_args_set_crate_disambiguator (crate : string) (d : int)
    (g : generic_args) : generic_args =
  List.map
    (fun (a : generic_arg) ->
      match a with
      | GExpr e -> GExpr (expr_set_crate_disambiguator crate d e)
      | GValue _ | GRegion _ -> a)
    g

(** See {!max_crate_disambiguator} *)
let expand_crate_disambiguators (ls : (pattern * 'a) list) : (pattern * 'a) list
    =
  List.concat_map
    (fun ((pat, info) : pattern * 'a) ->
      match pat with
      | PIdent (crate, 0, _) :: _ :: _
        when not (List.mem crate [ "core"; "alloc"; "std" ]) ->
          (pat, info)
          :: List.init max_crate_disambiguator (fun d ->
                 (pattern_set_crate_disambiguator crate (d + 1) pat, info))
      | _ -> [ (pat, info) ])
    ls

(** The versions of the third-party crates for which the models were written:
    for every crate, the prefixes of the versions which the models describe.

    The name of an item does not mention the version of its crate (see
    {!max_crate_disambiguator}), so a model is used for all the versions of the
    crate: see {!check_builtin_crate_version}. *)
let builtin_crate_versions : (string * string list) list =
  [ ("rand_core", [ "0.9." ]) ]

(** The version of a crate, read from the path of one of its source files: in
    the registry of Cargo, the sources of the version 0.9.5 of [rand_core] are
    in a directory named [rand_core-0.9.5].

    We return [None] if the path is not of this form (the crate is a git or a
    path dependency, the sources are vendored in a directory without version,
    etc.). *)
let crate_version_of_path (crate : string) (path : string) : string option =
  let names =
    [ crate; String.map (fun c -> if c = '_' then '-' else c) crate ]
  in
  List.find_map
    (fun dir ->
      List.find_map
        (fun name ->
          let prefix = name ^ "-" in
          let n = String.length prefix in
          if
            String.length dir > n
            && String.starts_with ~prefix dir
            && dir.[n] >= '0'
            && dir.[n] <= '9'
          then Some (String.sub dir n (String.length dir - n))
          else None)
        names)
    (String.split_on_char '/' path)

(** Check that an item which has a model comes from a version of its crate which
    the model describes.

    If it does not we return the name of the crate, its version, and the
    versions which the models describe. The model may still be the right one
    (the item may be the same in the two versions), but it may also be wrong: we
    can not tell, so the user has to check.

    This is a heuristic: we read the version from the path of the source file,
    and we do not complain if we do not find it there. *)
let check_builtin_crate_version (item_meta : Types.item_meta) :
    (string * string * string list) option =
  match item_meta.name with
  | PeIdent (crate, _) :: _ -> begin
      match List.assoc_opt crate builtin_crate_versions with
      | None -> None
      | Some supported -> (
          let path =
            match item_meta.span.data.file.name with
            | Virtual path | Local path -> Some path
            | NotReal _ -> None
          in
          match Option.bind path (crate_version_of_path crate) with
          | Some version
            when not
                   (List.exists
                      (fun prefix -> String.starts_with ~prefix version)
                      supported) -> Some (crate, version, supported)
          | _ -> None)
    end
  | _ -> None

let mk_builtin_globals_map () : Pure.builtin_global_info NameMatcherMap.t =
  NameMatcherMap.of_list
    (expand_crate_disambiguators
       (List.map
          (fun (info : Pure.builtin_global_info) ->
            (parse_pattern info.rust_name, info))
          (builtin_globals ())))

let builtin_globals_map = mk_memoized mk_builtin_globals_map

(** The assumed types.

    The optional list of booleans is filtering information for the type
    parameters. For instance, in the case of the `Vec` functions, there is a
    type parameter for the allocator to use, which we want to filter. *)
let builtin_types () : Pure.builtin_type_info list =
  (let mk_type (rust_name : string) ?(custom_name : string option = None)
       ?(keep_params : bool list option = None) ?(mut_regions : int list = [])
       ?(kind : type_variant_kind = KOpaque) () : Pure.builtin_type_info =
     let rust_name = parse_pattern rust_name in
     let extract_name =
       match custom_name with
       | None -> flatten_name (pattern_to_type_extract_name rust_name)
       | Some name -> flatten_name (split_on_separator name)
     in
     let body_info : Pure.builtin_type_body_info option =
       match kind with
       | KOpaque -> None
       | KStruct fields ->
           let fields =
             List.map
               (fun (rname, name) ->
                 ( rname,
                   let name =
                     match name with
                     | None -> rname
                     | Some name -> name
                   in
                   match backend () with
                   | FStar | Lean -> name
                   | Coq | HOL4 -> extract_name ^ "_" ^ name ))
               fields
           in
           let constructor = mk_struct_constructor extract_name in
           Some (Struct (constructor, fields))
       | KEnum variants ->
           let variants =
             List.map
               (fun (variant, evariant) ->
                 let evariant =
                   match evariant with
                   | Some variant -> variant
                   | None -> variant
                 in
                 let extract_variant_name =
                   match backend () with
                   | FStar | Coq -> extract_name ^ "_" ^ evariant
                   | Lean -> extract_name ^ "." ^ evariant
                   | HOL4 -> extract_name ^ evariant
                 in
                 ({
                    rust_variant_name = variant;
                    extract_variant_name;
                    fields = None;
                  }
                   : Pure.builtin_enum_variant_info))
               variants
           in
           Some (Enum variants)
     in
     { rust_name; extract_name; keep_params; mut_regions; body_info }
   in
   []
   @ mk_not_lean
       [
         (* Alloc *)
         mk_type "alloc::alloc::Global" ();
         (* String *)
         mk_type "alloc::string::String" ~custom_name:(Some "string") ();
         (* Vec *)
         mk_type "alloc::vec::Vec" ();
         (* Range *)
         mk_type "core::ops::range::Range"
           ~kind:(KStruct [ ("start", None); ("end", Some "end_") ])
           ();
         (* RangeTo *)
         mk_type "core::ops::range::RangeTo"
           ~kind:(KStruct [ ("end", Some "end_") ])
           ();
         (* Option

            This one is more custom because we use the standard "option" type
            from the target backend. *)
         {
           rust_name = parse_pattern "core::option::Option";
           extract_name =
             (match backend () with
             | Lean -> "Option"
             | Coq | FStar | HOL4 -> "option");
           keep_params = None;
           mut_regions = [];
           body_info =
             Some
               (Enum
                  [
                    {
                      rust_variant_name = "None";
                      extract_variant_name =
                        (match backend () with
                        | FStar | Coq -> "None"
                        | Lean -> "none"
                        | HOL4 -> "NONE");
                      fields = None;
                    };
                    {
                      rust_variant_name = "Some";
                      extract_variant_name =
                        (match backend () with
                        | FStar | Coq -> "Some"
                        | Lean -> "some"
                        | HOL4 -> "SOME");
                      fields = None;
                    };
                  ]);
         };
       ])
  @ mk_lean_only lean_builtin_types

let mk_builtin_types_map () =
  NameMatcherMap.of_list
    (expand_crate_disambiguators
       (List.map
          (fun (info : Pure.builtin_type_info) -> (info.rust_name, info))
          (builtin_types ())))

let builtin_types_map = mk_memoized mk_builtin_types_map

let int_and_smaller_list : (string * string) list =
  let uint_names = List.rev [ "u8"; "u16"; "u32"; "u64"; "u128" ] in
  let int_names = List.rev [ "i8"; "i16"; "i32"; "i64"; "i128" ] in
  let rec compute_pairs l =
    match l with
    | [] -> []
    | x :: l -> List.map (fun y -> (x, y)) (x :: l) @ compute_pairs l
  in
  [
    (* Usize *)
    ("usize", "u8");
    ("usize", "u16");
    ("usize", "u32");
    ("usize", "usize");
    (* Isize *)
    ("isize", "i8");
    ("isize", "i16");
    ("isize", "i32");
    ("isize", "isize");
  ]
  @ compute_pairs uint_names @ compute_pairs int_names

let builtin_trait_decls_info () =
  let mk_trait (rust_name : string) ?(extract_name : string option = None)
      ?(parent_clauses : string list = []) ?(types : string list = [])
      ?(methods : string list = []) ?(default_methods : string list = [])
      ?(methods_with_extract : (string * string) list option = None) () :
      Pure.builtin_trait_decl_info =
    let rust_name = parse_pattern rust_name in
    let extract_name =
      match extract_name with
      | Some n -> n
      | None ->
          let rust_name = pattern_to_fun_extract_name rust_name in
          flatten_name rust_name
    in
    let constructor = mk_struct_constructor extract_name in
    let consts = [] in
    let types =
      let mk_type item_name =
        let type_name =
          if !record_fields_short_names then item_name
          else extract_name ^ "_" ^ item_name
        in
        let type_name =
          match backend () with
          | FStar | Coq | HOL4 -> StringUtils.lowercase_first_letter type_name
          | Lean -> type_name
        in
        (item_name, type_name)
      in
      List.map mk_type types
    in
    let methods =
      List.map (fun x -> (false, x)) methods
      @ List.map (fun x -> (true, x)) default_methods
    in
    let methods =
      match methods_with_extract with
      | None ->
          let mk_method (has_default, item_name) =
            (* TODO: factor out with builtin_funs_info *)
            let basename =
              if !record_fields_short_names then item_name
              else extract_name ^ "_" ^ item_name
            in
            let fwd : Pure.builtin_fun_info =
              {
                keep_params = None;
                keep_trait_clauses = None;
                extract_name = basename;
                can_fail = true;
                stateful = false;
                lift = true;
                has_default;
                choice = false;
              }
            in

            (item_name, fwd)
          in
          List.map mk_method methods
      | Some methods ->
          List.map
            (fun (item_name, extract_name) ->
              ( item_name,
                ({
                   keep_params = None;
                   keep_trait_clauses = None;
                   extract_name;
                   can_fail = true;
                   stateful = false;
                   lift = true;
                   has_default = false;
                   choice = false;
                 }
                  : Pure.builtin_fun_info) ))
            methods
    in
    {
      rust_name;
      extract_name;
      constructor;
      parent_clauses;
      consts;
      types;
      methods;
    }
  in
  mk_not_lean
    [
      (* Deref *)
      mk_trait "core::ops::deref::Deref" ~types:[] ~methods:[ "deref" ] ();
      (* DerefMut *)
      mk_trait "core::ops::deref::DerefMut" ~parent_clauses:[ "derefInst" ]
        ~methods:[ "deref_mut" ] ();
      (* Index *)
      mk_trait "core::ops::index::Index" ~types:[] ~methods:[ "index" ] ();
      (* IndexMut *)
      mk_trait "core::ops::index::IndexMut" ~parent_clauses:[ "indexInst" ]
        ~methods:[ "index_mut" ] ();
      (* SliceIndex *)
      mk_trait "core::slice::index::SliceIndex" ~types:[ "Output" ]
        ~methods:
          [
            "get";
            "get_mut";
            "get_unchecked";
            "get_unchecked_mut";
            "index";
            "index_mut";
          ]
        ();
      (* From *)
      mk_trait "core::convert::From"
        ~methods_with_extract:(Some [ ("from", "from_") ])
        ();
      (* Clone *)
      mk_trait "core::clone::Clone" ~methods:[ "clone" ]
        ~default_methods:[ "clone_from" ] ();
      (* Copy *)
      mk_trait "core::marker::Copy" ~parent_clauses:[ "cloneInst" ] ();
    ]
  @ mk_lean_only lean_builtin_trait_decls

let mk_builtin_trait_decls_map () =
  NameMatcherMap.of_list
    (expand_crate_disambiguators
       (List.map
          (fun (info : Pure.builtin_trait_decl_info) -> (info.rust_name, info))
          (builtin_trait_decls_info ())))

let builtin_trait_decls_map = mk_memoized mk_builtin_trait_decls_map

let builtin_trait_impls_info () : (pattern * Pure.builtin_trait_impl_info) list
    =
  let fmt (rust_name : string) ?(extract_name : string option = None)
      ?(keep_params : bool list option = None) () :
      pattern * Pure.builtin_trait_impl_info =
    let rust_name = parse_pattern rust_name in
    let name =
      let name =
        match extract_name with
        | None -> pattern_to_trait_impl_extract_name rust_name
        | Some name -> split_on_separator name
      in
      flatten_name name
    in
    (rust_name, { keep_params; keep_trait_clauses = None; extract_name = name })
  in
  mk_not_lean
    [
      (* core::ops::Deref<alloc::boxed::Box<T>> *)
      fmt "core::ops::deref::Deref<Box<@T>, @T>"
        ~extract_name:(Some "core::ops::deref::DerefBoxInst") ();
      (* Core::ops::DerefMut<alloc::boxed::Box<T>> *)
      fmt "core::ops::deref::DerefMut<Box<@T>, @T>"
        ~extract_name:(Some "core::ops::deref::DerefBoxMutInst") ();
      (* core::ops::Deref<alloc::vec::Vec<T>> *)
      fmt "core::ops::deref::Deref<alloc::vec::Vec<@T>, [@T]>"
        ~extract_name:(Some "core::ops::deref::DerefVecInst")
        ~keep_params:(Some [ true; false ])
        ();
      (* core::ops::DerefMut<alloc::vec::Vec<T>> *)
      fmt "core::ops::deref::DerefMut<alloc::vec::Vec<@T>, [@T]>"
        ~extract_name:(Some "core::ops::deref::DerefMutVecInst")
        ~keep_params:(Some [ true; false ])
        ();
      (* core::ops::index::Index<[T], I> *)
      fmt "core::ops::index::Index<[@T], @I, @O>"
        ~extract_name:(Some "core::ops::index::IndexSliceInst") ();
      (* core::ops::index::IndexMut<[T], I> *)
      fmt "core::ops::index::IndexMut<[@T], @I, @O>"
        ~extract_name:(Some "core::ops::index::IndexMutSliceInst") ();
      (* core::slice::index::SliceIndex<Range<usize>, [T]> *)
      fmt
        "core::slice::index::SliceIndex<core::ops::range::Range<usize>, [@T], \
         [@T]>"
        ~extract_name:(Some "core::slice::index::SliceIndexRangeUsizeSliceInst")
        ();
      (* core::ops::index::Index<[T; N], I> *)
      fmt "core::ops::index::Index<[@T; @N], @I, @O>"
        ~extract_name:(Some "core::ops::index::IndexArrayInst") ();
      (* core::ops::index::IndexMut<[T; N], I> *)
      fmt "core::ops::index::IndexMut<[@T; @N], @I, @O>"
        ~extract_name:(Some "core::ops::index::IndexMutArrayInst") ();
      (* core::slice::index::SliceIndex<usize, [T]> *)
      fmt "core::slice::index::SliceIndex<usize, [@T], @T>"
        ~extract_name:(Some "core::slice::index::SliceIndexUsizeSliceInst") ();
      (* core::ops::index::Index<alloc::vec::Vec<T>, T> *)
      fmt "core::ops::index::Index<alloc::vec::Vec<@T>, @T, @O>"
        ~extract_name:(Some "alloc::vec::Vec::IndexInst")
        ~keep_params:(Some [ true; true; false; true ])
        ();
      (* core::ops::index::IndexMut<alloc::vec::Vec<T>, T> *)
      fmt "core::ops::index::IndexMut<alloc::vec::Vec<@T>, @T, @O>"
        ~extract_name:(Some "alloc::vec::Vec::IndexMutInst")
        ~keep_params:(Some [ true; true; false; true ])
        ();
      fmt "core::ops::deref::Deref<alloc::vec::Vec<@Self>>"
        ~extract_name:(Some "alloc.vec.DerefVec")
        ~keep_params:(Some [ true; false ])
        ();
      fmt "core::ops::deref::DerefMut<alloc::vec::Vec<@Self>>"
        ~extract_name:(Some "alloc.vec.DerefMutVec")
        ~keep_params:(Some [ true; false ])
        ();
      (* core::clone::impls::{core::clone::Clone for bool} *)
      fmt "core::clone::Clone<bool>"
        ~extract_name:(Some "core::clone::CloneBool") ();
    ]
  @ mk_lean_only lean_builtin_trait_impls
  (* From<INT, bool> *)
  @ List.map
      (fun ty ->
        fmt
          ("core::convert::From<" ^ ty ^ ", bool>")
          ~extract_name:
            (Some
               ("core.convert.From"
               ^ StringUtils.capitalize_first_letter ty
               ^ "Bool"))
          ())
      all_int_names
  (* From<INT, INT> *)
  @ List.map
      (fun (big, small) ->
        fmt
          ("core::convert::From<" ^ big ^ ", " ^ small ^ ">")
          ~extract_name:
            (Some
               ("core.convert.From"
               ^ StringUtils.capitalize_first_letter big
               ^ StringUtils.capitalize_first_letter small))
          ())
      int_and_smaller_list
  (* Clone<INT> *)
  @ List.map
      (fun ty ->
        fmt
          ("core::clone::Clone<" ^ ty ^ ">")
          ~extract_name:
            (Some ("core.clone.Clone" ^ StringUtils.capitalize_first_letter ty))
          ())
      all_int_names
  (* Copy<INT> *)
  @ List.map
      (fun ty ->
        fmt
          ("core::marker::Copy<" ^ ty ^ ">")
          ~extract_name:
            (Some ("core.marker.Copy" ^ StringUtils.capitalize_first_letter ty))
          ())
      all_int_names
  (* PartialEq<INT, INT> *)
  @ List.map
      (fun ty ->
        fmt
          ("core::cmp::PartialEq<" ^ ty ^ "," ^ ty ^ ">")
          ~extract_name:
            (Some ("core.cmp.PartialEq" ^ StringUtils.capitalize_first_letter ty))
          ())
      all_int_names
  (* Eq<INT> *)
  @ List.map
      (fun ty ->
        fmt
          ("core::cmp::Eq<" ^ ty ^ ">")
          ~extract_name:
            (Some ("core.cmp.Eq" ^ StringUtils.capitalize_first_letter ty))
          ())
      all_int_names
  (* PartialOrd<INT, INT> *)
  @ List.map
      (fun ty ->
        fmt
          ("core::cmp::PartialOrd<" ^ ty ^ "," ^ ty ^ ">")
          ~extract_name:
            (Some
               ("core.cmp.PartialOrd" ^ StringUtils.capitalize_first_letter ty))
          ())
      all_int_names
  (* Ord<INT> *)
  @ List.map
      (fun ty ->
        fmt
          ("core::cmp::Ord<" ^ ty ^ ">")
          ~extract_name:
            (Some ("core.cmp.Ord" ^ StringUtils.capitalize_first_letter ty))
          ())
      all_int_names
  (* Default<INT> *)
  @ List.map
      (fun ty -> fmt ("core::default::Default<" ^ ty ^ ">") ())
      all_int_names

let mk_builtin_trait_impls_map () =
  let m =
    NameMatcherMap.of_list
      (expand_crate_disambiguators (builtin_trait_impls_info ()))
  in
  [%ltrace NameMatcherMap.to_string (fun _ -> "...") m];
  m

let builtin_trait_impls_map = mk_memoized mk_builtin_trait_impls_map

(** The builtin functions.

    The optional list of booleans is filtering information for the type
    parameters. For instance, in the case of the `Vec` functions, there is a
    type parameter for the allocator to use, which we want to filter. *)
let mk_builtin_funs () : (pattern * Pure.builtin_fun_info) list =
  (* Small utility. *)
  let mk_fun (rust_name : string) ?(keep_params : bool list option = None)
      ?(keep_trait_clauses : bool list option = None) ?(can_fail = true)
      ?(stateful = false) ?(lift = true) ?(extract_name : string option = None)
      () : pattern * Pure.builtin_fun_info =
    let rust_name =
      [%ldebug "About to parse pattern: " ^ rust_name];
      try
        let pat = parse_pattern rust_name in
        [%ldebug "Successfully parsed the pattern"];
        pat
      with Failure _ ->
        raise (Failure ("Could not parse pattern: " ^ rust_name))
    in
    let extract_name =
      match extract_name with
      | None -> pattern_to_fun_extract_name rust_name
      | Some name -> split_on_separator name
    in
    let basename = flatten_name extract_name in
    let f : Pure.builtin_fun_info =
      {
        keep_params;
        keep_trait_clauses;
        extract_name = basename;
        can_fail;
        stateful;
        lift;
        has_default = false;
        choice = false;
      }
    in
    (rust_name, f)
  in
  let mk_funs (rust_name : string -> string) (extract_name : string -> string)
      (funs : (bool * string) list) : (pattern * Pure.builtin_fun_info) list =
    List.map
      (fun (can_fail, name) ->
        let extract_name = Some (extract_name name) in
        mk_fun (rust_name name) ~can_fail ~extract_name ())
      funs
  in
  let mk_scalar_fun (rust_name : string -> string)
      (extract_name : string -> string) ?(can_fail = true) () :
      (pattern * Pure.builtin_fun_info) list =
    List.map
      (fun ty ->
        mk_fun (rust_name ty)
          ~extract_name:(Some (extract_name ty))
          ~can_fail ())
      all_int_names
  in
  let mk_scalar_funs (rust_name : string -> string -> string)
      (extract_name : string -> string -> string) (funs : (bool * string) list)
      : (pattern * Pure.builtin_fun_info) list =
    List.flatten
      (List.map
         (fun ty ->
           List.map
             (fun (can_fail, fun_name) ->
               mk_fun (rust_name ty fun_name)
                 ~extract_name:(Some (extract_name ty fun_name))
                 ~can_fail ())
             funs)
         all_int_names)
  in
  List.flatten
    (List.map
       (fun op ->
         mk_scalar_fun
           (fun ty -> "core::num::{" ^ ty ^ "}::checked_" ^ op)
           (fun ty -> StringUtils.capitalize_first_letter ty ^ ".checked_" ^ op)
           ~can_fail:false ())
       [ "add"; "sub"; "mul"; "div"; "rem" ])
  (* From<INT, bool> *)
  @ mk_scalar_fun
      (fun ty ->
        "core::convert::num::{core::convert::From<" ^ ty ^ ", bool>}::from")
      (fun ty ->
        "core.convert.num.From"
        ^ StringUtils.capitalize_first_letter ty
        ^ "Bool.from")
      ~can_fail:false ()
  (* From<INT, INT> *)
  @ List.map
      (fun (big, small) ->
        mk_fun
          ("core::convert::num::{core::convert::From<" ^ big ^ ", " ^ small
         ^ ">}::from")
          ~extract_name:
            (Some
               ("core.convert.num.From"
               ^ StringUtils.capitalize_first_letter big
               ^ StringUtils.capitalize_first_letter small
               ^ ".from"))
          ~can_fail:false ())
      int_and_smaller_list
  (* Leading zeros *)
  @ mk_scalar_fun
      (fun ty -> "core::num::{" ^ ty ^ "}::leading_zeros")
      (fun ty ->
        "core.num." ^ StringUtils.capitalize_first_letter ty ^ ".leading_zeros")
      ~can_fail:false ()
  (* to_le_bytes *)
  @ mk_scalar_fun
      (fun ty -> "core::num::{" ^ ty ^ "}::to_le_bytes")
      (fun ty ->
        "core.num." ^ StringUtils.capitalize_first_letter ty ^ ".to_le_bytes")
      ~can_fail:false ()
  (* to_be_bytes *)
  @ mk_scalar_fun
      (fun ty -> "core::num::{" ^ ty ^ "}::to_be_bytes")
      (fun ty ->
        "core.num." ^ StringUtils.capitalize_first_letter ty ^ ".to_be_bytes")
      ~can_fail:false ()
  (* from_le_bytes *)
  @ mk_scalar_fun
      (fun ty -> "core::num::{" ^ ty ^ "}::from_le_bytes")
      (fun ty ->
        "core.num." ^ StringUtils.capitalize_first_letter ty ^ ".from_le_bytes")
      ~can_fail:false ()
  (* from_be_bytes *)
  @ mk_scalar_fun
      (fun ty -> "core::num::{" ^ ty ^ "}::from_be_bytes")
      (fun ty ->
        "core.num." ^ StringUtils.capitalize_first_letter ty ^ ".from_be_bytes")
      ~can_fail:false ()
  (* Box::new is erased together with the builtin Box type. *)
  @ [
      mk_fun "alloc::boxed::{Box<@T>}::new"
        ~extract_name:(Some "alloc.boxed.Box.new") ~can_fail:false ~lift:false
        ();
    ]
  (* Clone<bool> *)
  @ mk_funs
      (fun fn -> "core::clone::impls::{core::clone::Clone<bool>}::" ^ fn)
      (fun fn -> "core.clone.impls.CloneBool." ^ fn)
      [ (false, "clone"); (false, "clone_from") ]
  (* Clone<INT> *)
  @ mk_scalar_funs
      (fun ty fn ->
        "core::clone::impls::{core::clone::Clone<" ^ ty ^ ">}::" ^ fn)
      (fun ty fn ->
        "core.clone.impls.Clone"
        ^ StringUtils.capitalize_first_letter ty
        ^ "." ^ fn)
      [ (false, "clone"); (false, "clone_from") ]
  (* Definitions not for Lean *)
  @ mk_not_lean
      [
        mk_fun "core::array::repeat" ~extract_name:(Some "array_repeat")
          ~keep_trait_clauses:(Some [ false ]) ~can_fail:false ~lift:false ();
        mk_fun "core::array::{[@T; @N]}::as_slice"
          ~extract_name:(Some "array_to_slice") ~can_fail:false ();
        mk_fun "core::array::{[@T; @N]}::as_mut_slice"
          ~extract_name:(Some "array_to_slice_mut") ~can_fail:false ();
        mk_fun "core::mem::replace" ~can_fail:false ~lift:false ();
        mk_fun "core::mem::take" ~can_fail:false ~lift:false ();
        mk_fun "core::option::{core::option::Option<@T>}::unwrap"
          ~extract_name:(Some "core.option.Option.unwrap") ();
        mk_fun
          "core::slice::index::{core::ops::index::Index<[@T], @I, @O>}::index"
          ~extract_name:(Some "core.slice.index.Slice.index") ();
        mk_fun
          "core::slice::index::{core::ops::index::IndexMut<[@T], @I, \
           @O>}::index_mut"
          ~extract_name:(Some "core.slice.index.Slice.index_mut") ();
        mk_fun "core::slice::{[@T]}::get"
          ~extract_name:(Some "core.slice.Slice.get") ();
        mk_fun "core::slice::{[@T]}::get_mut"
          ~extract_name:(Some "core.slice.Slice.get_mut") ();
        mk_fun
          "core::slice::index::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, \
           [@T], [@T]>}::get"
          ~extract_name:
            (Some "core::slice::index::SliceIndexRangeUsizeSlice::get") ();
        mk_fun
          "core::slice::index::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, \
           [@T], [@T]>}::get_mut"
          ~extract_name:
            (Some "core::slice::index::SliceIndexRangeUsizeSlice::get_mut") ();
        mk_fun
          "core::slice::index::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, \
           [@T], [@T]>}::index"
          ~extract_name:
            (Some "core::slice::index::SliceIndexRangeUsizeSlice::index") ();
        mk_fun
          "core::slice::index::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, \
           [@T], [@T]>}::index_mut"
          ~extract_name:
            (Some "core::slice::index::SliceIndexRangeUsizeSlice::index_mut") ();
        mk_fun
          "core::slice::index::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, \
           [@T], [@T]>}::get_unchecked"
          ~extract_name:
            (Some "core::slice::index::SliceIndexRangeUsizeSlice::get_unchecked")
          ();
        mk_fun
          "core::slice::index::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, \
           [@T], [@T]>}::get_unchecked_mut"
          ~extract_name:
            (Some
               "core::slice::index::SliceIndexRangeUsizeSlice::get_unchecked_mut")
          ();
        mk_fun
          "alloc::vec::{core::ops::index::Index<alloc::vec::Vec<@T>, @I, \
           @O>}::index"
          ~extract_name:(Some "alloc.vec.Vec.index")
          ~keep_params:(Some [ true; true; false; true ])
          ();
        mk_fun
          "alloc::vec::{core::ops::index::IndexMut<alloc::vec::Vec<@T>, @I, \
           @O>}::index_mut"
          ~extract_name:(Some "alloc.vec.Vec.index_mut")
          ~keep_params:(Some [ true; true; false; true ])
          ();
        mk_fun "core::slice::{[@T]}::len" ~extract_name:(Some "slice::len")
          ~can_fail:false ~lift:false ();
        mk_fun "alloc::vec::{alloc::vec::Vec<@T>}::new"
          ~extract_name:(Some "alloc::vec::Vec::new") ~can_fail:false
          ~lift:false ();
        mk_fun "alloc::vec::{alloc::vec::Vec<@T>}::push"
          ~keep_params:(Some [ true; false ])
          ();
        mk_fun "alloc::vec::{alloc::vec::Vec<@T>}::insert"
          ~keep_params:(Some [ true; false ])
          ();
        mk_fun "alloc::vec::{alloc::vec::Vec<@T>}::len"
          ~keep_params:(Some [ true; false ])
          ~can_fail:false ~lift:false ();
        mk_fun "alloc::boxed::{core::ops::deref::Deref<Box<@T>, @T>}::deref"
          ~can_fail:false ~extract_name:(Some "alloc.boxed.Box.deref")
          ~keep_params:(Some [ true; false ])
          ();
        mk_fun
          "alloc::boxed::{core::ops::deref::DerefMut<Box<@T>, @T>}::deref_mut"
          ~can_fail:false ~extract_name:(Some "alloc.boxed.Box.deref_mut")
          ~keep_params:(Some [ true; false ])
          ();
        mk_fun "core::array::{core::ops::index::Index<[@T; @N], @I, @O>}::index"
          ~extract_name:(Some "core.array.Array.index") ();
        mk_fun
          "core::array::{core::ops::index::IndexMut<[@T; @N], @I, \
           @O>}::index_mut"
          ~extract_name:(Some "core.array.Array.index_mut") ();
        mk_fun
          "core::slice::index::{core::slice::index::SliceIndex<usize, [@T], \
           @T>}::get"
          ();
        mk_fun
          "core::slice::index::{core::slice::index::SliceIndex<usize, [@T], \
           @T>}::get_mut"
          ();
        mk_fun
          "core::slice::index::{core::slice::index::SliceIndex<usize, [@T], \
           @T>}::get_unchecked"
          ();
        mk_fun
          "core::slice::index::{core::slice::index::SliceIndex<usize, [@T], \
           @T>}::get_unchecked_mut"
          ();
        (* Remark: contrary to [Index<[@T], @I, @O>::index] above, those two
           index a slice with a [usize], and take the index as their first
           argument: they must thus not be given the same name. Note that the
           micro-pass [recover_builtin_index_functions] systematically turns
           the calls to
           those functions into calls to
           [slice_index_usize]/[slice_index_mut_usize], meaning those names
           should not appear in the generated code. *)
        mk_fun
          "core::slice::index::{core::slice::index::SliceIndex<usize, [@T], \
           @T>}::index"
          ~extract_name:(Some "core.slice.index.SliceIndexUsize.index") ();
        mk_fun
          "core::slice::index::{core::slice::index::SliceIndex<usize, [@T], \
           @T>}::index_mut"
          ~extract_name:(Some "core.slice.index.SliceIndexUsize.index_mut") ();
        mk_fun "alloc::slice::{[@T]}::to_vec"
          ~extract_name:(Some "alloc.slice.Slice.to_vec") ();
        mk_fun "alloc::vec::{alloc::vec::Vec<@T>}::with_capacity"
          ~extract_name:(Some "alloc.vec.Vec.with_capacity") ~can_fail:false
          ~lift:false ();
        mk_fun "core::slice::{[@T]}::reverse"
          ~extract_name:(Some "core.slice.Slice.reverse") ~can_fail:false ();
        mk_fun
          "alloc::vec::{core::ops::deref::Deref<alloc::vec::Vec<@T>, \
           [@T]>}::deref"
          ~extract_name:(Some "alloc::vec::Vec::deref")
          ~keep_params:(Some [ true; false ])
          ~can_fail:false ~lift:false ();
        mk_fun
          "alloc::vec::{core::ops::deref::DerefMut<alloc::vec::Vec<@T>, \
           [@T]>}::deref_mut"
          ~extract_name:(Some "alloc::vec::Vec::deref_mut") ~can_fail:false
          ~keep_params:(Some [ true; false ])
          ();
      ]
  (* Lean-only definitions *)
  @ mk_lean_only
      ((* PartialEq, Eq, PartialOrd, Ord *)
       mk_scalar_funs
         (fun ty fun_name ->
           "core::cmp::impls::{core::cmp::PartialEq<" ^ ty ^ "," ^ ty ^ ">}::"
           ^ fun_name)
         (fun ty fun_name ->
           "core.cmp.impls.PartialEq"
           ^ StringUtils.capitalize_first_letter ty
           ^ "." ^ fun_name)
         [ (false, "eq"); (false, "ne") ]
      (* Eq: no methods *)
      (* PartialOrd *)
      @ mk_scalar_funs
          (fun ty fun_name ->
            "core::cmp::impls::{core::cmp::PartialOrd<" ^ ty ^ "," ^ ty ^ ">}::"
            ^ fun_name)
          (fun ty fun_name ->
            "core.cmp.impls.PartialOrd"
            ^ StringUtils.capitalize_first_letter ty
            ^ "." ^ fun_name)
          [
            (false, "partial_cmp");
            (false, "lt");
            (false, "le");
            (false, "gt");
            (false, "ge");
          ]
      (* Ord *)
      @ mk_scalar_fun
          (fun ty ->
            "core::default::{core::default::Default<" ^ ty ^ ">}::default")
          (fun ty ->
            "core.default.Default"
            ^ StringUtils.capitalize_first_letter ty
            ^ ".default")
          ~can_fail:false ()
      (* Default::default *)
      @ mk_scalar_funs
          (fun ty fun_name ->
            "core::cmp::impls::{core::cmp::Ord<" ^ ty ^ ">}::" ^ fun_name)
          (fun ty fun_name ->
            "core.cmp.impls.Ord"
            ^ StringUtils.capitalize_first_letter ty
            ^ "." ^ fun_name)
          [ (false, "cmp"); (false, "max"); (false, "min"); (true, "clamp") ]
      (* Binops *)
      @ List.flatten
          (List.map
             (fun int_name ->
               List.map
                 (fun (can_fail, op) ->
                   mk_fun
                     ("core::num::" ^ "{" ^ int_name ^ "}::" ^ op)
                     ~extract_name:
                       (Some
                          ("core.num."
                          ^ StringUtils.capitalize_first_letter int_name
                          ^ "." ^ op))
                     ~can_fail ())
                 [
                   (false, "saturating_add");
                   (false, "saturating_sub");
                   (false, "wrapping_add");
                   (false, "wrapping_sub");
                   (false, "wrapping_mul");
                   (false, "overflowing_add");
                   (false, "overflowing_sub");
                   (false, "overflowing_mul");
                   (true, "overflowing_div");
                   (false, "rotate_left");
                   (false, "rotate_right");
                 ])
             all_int_names)
      @ lean_builtin_funs)

let builtin_funs : unit -> (pattern * Pure.builtin_fun_info) list =
  (* We need to take into account the default trait methods *)
  let mk () =
    let funs = mk_builtin_funs () in
    let trait_decls = builtin_trait_decls_info () in
    let default_methods =
      List.map
        (fun (d : Pure.builtin_trait_decl_info) ->
          List.filter_map
            (fun ((fpat, f) : string * Pure.builtin_fun_info) ->
              if f.has_default then
                let sep =
                  match backend () with
                  | Lean -> "."
                  | _ -> "_"
                in
                let pattern = d.rust_name @ [ PIdent (fpat, 0, []) ] in
                let info =
                  {
                    f with
                    extract_name =
                      d.extract_name ^ sep ^ f.extract_name ^ sep ^ "default";
                  }
                in
                Some (pattern, info)
              else None)
            d.methods)
        trait_decls
    in
    funs @ List.concat default_methods
  in
  mk_memoized mk

let name_matcher_map_of_list (ls : (pattern * 'a) list) : 'a NameMatcherMap.t =
  let config : print_config = { tgt = TkPattern } in
  List.fold_left
    (fun m (pat, info) ->
      [%ldebug "About to add pattern: " ^ pattern_to_string config pat];
      (* [replace] inserts and checks whether we replaced a pattern *)
      let m, old = NameMatcherMap.replace pat info m in
      [%cassert_opt_span] None (old = None)
        ("Pattern registered twice for a builtin definition: "
        ^ pattern_to_string config pat);
      m)
    NameMatcherMap.empty ls

let mk_builtin_funs_map () =
  [%ldebug "Builting the builtin funs map"];
  let m =
    name_matcher_map_of_list
      (expand_crate_disambiguators
         (List.map (fun (name, info) -> (name, info)) (builtin_funs ())))
  in
  [%ltrace NameMatcherMap.to_string (fun _ -> "...") m];
  m

let builtin_funs_map = mk_memoized mk_builtin_funs_map

type effect_info = { can_fail : bool }

let mk_builtin_fun_effects () : (pattern * effect_info) list =
  let builtin_funs : (pattern * Pure.builtin_fun_info) list = builtin_funs () in
  List.map
    (fun ((pattern, info) : _ * Pure.builtin_fun_info) ->
      let info = { can_fail = info.can_fail } in
      (pattern, info))
    builtin_funs

let mk_builtin_fun_effects_map () =
  [%ldebug "Builting the builtin funs effects map"];
  name_matcher_map_of_list
    (expand_crate_disambiguators (if_backend mk_builtin_fun_effects []))

let builtin_fun_effects_map = mk_memoized mk_builtin_fun_effects_map
