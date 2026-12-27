# `translation.json` produced by `-emit-json`

When Aeneas is invoked with `-emit-json` (Lean backend only) it writes a `translation.json` file alongside the generated Lean files.

## Purpose

The manifest describes **what Aeneas did**: the Lean declarations it produced and their connection to the original Rust source. Most fields record data that exists only after translation and is not present in the `.llbc` input. Consumers can join the two artefacts via `def_id` to obtain the full data.

## Location

`translation.json` is written to the top-level output directory passed via `-dest`. 

## Schema

```json
{
  "aeneas_version": "abc1234",
  "charon_version": "xyz5678",
  "crate": "my_crate",
  "functions": [...],
  "types": [...],
  "globals": [...],
  "trait_decls": [...],
  "trait_impls": [...],
  "builtin_functions": [...],
  "builtin_trait_impls": [...]
}
```

### Function entries

| Field | Always present | Meaning |
|---|---|---|
| `def_id` | yes | `FunDeclId` (join key into `.llbc`) |
| `lean_name` | yes | Full Lean name (`Namespace.Name`) |
| `lean_file` | yes | The Lean file this is in, relative to translate.json |
| `rust_name` | yes | Full Rust name |
| `is_local` | yes | `true` if defined in the current crate, `false` if external |
| `source` | yes | Rust source location: `{ "file": "...", "begin_line": N, "end_line": M }` |
| `is_opaque` | yes | Extracted as an axiom |
| `can_fail` | yes | Return type wrapped in `Result` (function can panic) |
| `can_diverge` | yes | May not terminate |
| `is_rec` | yes | Part of a mutually recursive group |
| `reducible` | yes | Marked as reducible by Aeneas |
| `loop` | loop entries only | `{ "id": N, "pos": [...], "is_body": bool }` |
| `parent_lean_name` | loop entries only | `lean_name` of the enclosing Rust function |

`loop` and `parent_lean_name` appear together or not at all.

**Loop position** (`loop.pos`): nesting path of the loop in the source function. `[0]` is the first top-level loop, `[0, 1]` is the second loop nested inside it, etc. Matches `Pure.fun_decl.loop_pos`.

**One Rust function, many entries**: a function with several loops produces multiple entries all sharing the same `def_id`.

### Type and global entries

Type and global entries carry `def_id`, `lean_name`, `lean_file`, `rust_name`, `is_local`, and `source`; global entries additionally carry `can_fail`. Note that `def_id` is `TypeDeclId` or `GlobalDeclId` respectively. 

### Trait entries

`trait_decls` entries carry the same standard fields as type entries: `def_id` (a `TraitDeclId`), `lean_name`, `lean_file`, `rust_name`, `is_local`, and `source`. Builtin traits are not included in the outputted json.

`trait_impls` entries carry the same standard fields (`def_id` is a `TraitImplId`) plus a link to the trait they implement:

| Field | Meaning |
|---|---|
| `impl_trait_def_id` | `TraitDeclId` of the implemented trait. |
| `impl_trait_rust_name` | Full Rust path of the implemented trait. |
| `impl_trait_is_builtin` | `true` when the implemented trait is builtin. |

**Note:** `impl_trait_def_id` is always a valid LLBC trait decl. However it has a matching entry in this manifest's `trait_decls` for local traits but not for builtin traits. Equivalently, `impl_trait_is_builtin` iff there is no entry for `impl_trait_def_id` in this manifest's `trait_decls`.

### Builtin entries

Aeneas does not translate a *builtin* definition: it maps it to a definition of its Lean library.
The entries above do not include builtins. The arrays `builtin_functions` and `builtin_trait_impls`
list the builtins which the crate refers to, sorted by `def_id`. Each builtin appears once.

`builtin_functions` entries:

| Field | Meaning |
|---|---|
| `def_id` | `FunDeclId` (join key into `.llbc`) |
| `rust_name` | Full Rust name |
| `pattern` | The name pattern of the builtin which matched (`NameMatcher` syntax) |
| `lean_name` | The Lean name used at call sites. It resolves under `open Aeneas Aeneas.Std` |
| `can_fail` | The Lean definition returns a `Result` |
| `lift` | If `can_fail` is `false`: call sites still lift the result to `Result` |
| `keep_params` | Which type parameters the Lean definition keeps; `null` if it keeps all of them |
| `keep_trait_clauses` | Which trait clauses the Lean definition keeps; `null` if it keeps all of them |

`builtin_trait_impls` entries carry `def_id` (a `TraitImplId`), `rust_name`, `pattern`, `lean_name`,
`keep_params` and `keep_trait_clauses`, with the same meanings.

Example:

```json
{
  "def_id": 5,
  "rust_name": "alloc::vec::{alloc::vec::Vec<T>}::push",
  "pattern": "alloc::vec::{alloc::vec::Vec<@T>}::push",
  "lean_name": "alloc.vec.Vec.push",
  "can_fail": true,
  "lift": true,
  "keep_params": [true, false],
  "keep_trait_clauses": null
}
```

Here `keep_params` shows that the Lean model of `Vec` drops the allocator parameter.

## Dumping the full builtin table (`-dump-builtins`)

When invoked with `-backend lean -dump-builtins <path>`, Aeneas writes the full table of registered Lean builtins to `<path>` and exits without requiring an `.llbc` input file.

```json
{
  "aeneas_version": "abc1234",
  "backend": "Lean",
  "functions": [...],
  "types": [...],
  "trait_decls": [...],
  "trait_impls": [...],
  "globals": [...]
}
```

Every entry carries `pattern` (`NameMatcher` syntax) and `lean_name` (resolving under `open Aeneas Aeneas.Std`), plus section-specific fields:

- `functions` (including default trait methods): `can_fail`, `lift`, `keep_params`, `keep_trait_clauses`, `has_default`
- `types`: `keep_params`
- `trait_decls`: *(no extra fields)*
- `trait_impls`: `keep_params`, `keep_trait_clauses`
- `globals`: `can_fail`
