(** Dump the whole builtin table of the selected backend as JSON (the
    [-dump-builtins] option).

    Unlike {!EmitJson}, which reports the builtins a translated crate refers to,
    this lists *every* builtin registered for the backend, and needs no [.llbc]
    input. Tools use it to know which std items have a model at all. *)

let pattern_to_string (pat : NameMatcher.pattern) : string =
  NameMatcher.pattern_to_string { tgt = TkPattern } pat

(** A builtin function, including default trait methods. *)
type function_entry = {
  pattern : string;  (** The name pattern, in [NameMatcher] syntax. *)
  lean_name : string;
      (** The Lean name. It resolves when the [Aeneas] and [Aeneas.Std]
          namespaces are open. *)
  can_fail : bool;  (** [true] when the Lean definition returns a [Result]. *)
  lift : bool;
      (** When [can_fail] is [false]: [true] when call sites still lift the
          result to [Result]. *)
  keep_params : bool list option;
      (** Which type parameters the Lean definition keeps. [None]: all. *)
  keep_trait_clauses : bool list option;
      (** Which trait clauses the Lean definition keeps. [None]: all. *)
  has_default : bool;
      (** [true] when this is a trait method with a default implementation. *)
}
[@@deriving to_yojson]

type type_entry = {
  pattern : string;
  lean_name : string;
  keep_params : bool list option;
}
[@@deriving to_yojson]

type trait_decl_entry = { pattern : string; lean_name : string }
[@@deriving to_yojson]

type trait_impl_entry = {
  pattern : string;
  lean_name : string;
  keep_params : bool list option;
  keep_trait_clauses : bool list option;
}
[@@deriving to_yojson]

type global_entry = { pattern : string; lean_name : string; can_fail : bool }
[@@deriving to_yojson]

type envelope = {
  aeneas_version : string;
  backend : string;
  functions : function_entry list;
  types : type_entry list;
  trait_decls : trait_decl_entry list;
  trait_impls : trait_impl_entry list;
  globals : global_entry list;
}
[@@deriving to_yojson]

let function_entry_of_info
    ((pattern, info) : NameMatcher.pattern * Pure.builtin_fun_info) :
    function_entry =
  {
    pattern = pattern_to_string pattern;
    lean_name = info.extract_name;
    can_fail = info.can_fail;
    lift = info.lift;
    keep_params = info.keep_params;
    keep_trait_clauses = info.keep_trait_clauses;
    has_default = info.has_default;
  }

let type_entry_of_info (info : Pure.builtin_type_info) : type_entry =
  {
    pattern = pattern_to_string info.rust_name;
    lean_name = info.extract_name;
    keep_params = info.keep_params;
  }

let trait_decl_entry_of_info (info : Pure.builtin_trait_decl_info) :
    trait_decl_entry =
  { pattern = pattern_to_string info.rust_name; lean_name = info.extract_name }

let trait_impl_entry_of_info
    ((pattern, info) : NameMatcher.pattern * Pure.builtin_trait_impl_info) :
    trait_impl_entry =
  {
    pattern = pattern_to_string pattern;
    lean_name = info.extract_name;
    keep_params = info.keep_params;
    keep_trait_clauses = info.keep_trait_clauses;
  }

let global_entry_of_info (info : Pure.builtin_global_info) : global_entry =
  {
    (* Globals store their name as a string rather than a parsed pattern; parse
       and reprint it so the output is uniform with the other entries. *)
    pattern = pattern_to_string (NameMatcher.parse_pattern info.rust_name);
    lean_name = info.extract_name;
    can_fail = info.can_fail;
  }

(** Build the envelope from the (backend-dependent) builtin tables. *)
let envelope () : envelope =
  {
    aeneas_version = Option.value GitVersion.commit ~default:"unknown";
    backend = Config.backend_name ();
    functions = List.map function_entry_of_info (ExtractBuiltin.builtin_funs ());
    types = List.map type_entry_of_info (ExtractBuiltin.builtin_types ());
    trait_decls =
      List.map trait_decl_entry_of_info
        (ExtractBuiltin.builtin_trait_decls_info ());
    trait_impls =
      List.map trait_impl_entry_of_info
        (ExtractBuiltin.builtin_trait_impls_info ());
    globals = List.map global_entry_of_info (ExtractBuiltin.builtin_globals ());
  }

(** Write the builtin table to [path]. *)
let write (path : string) : unit =
  let out = open_out path in
  Fun.protect
    ~finally:(fun () -> close_out out)
    (fun () ->
      Yojson.Safe.pretty_to_channel out (envelope_to_yojson (envelope ()));
      output_char out '\n')
