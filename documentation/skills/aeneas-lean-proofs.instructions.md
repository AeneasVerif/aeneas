---
name: aeneas-lean-proofs
description: Concise reference for writing Aeneas Lean 4 proofs — step theorem syntax, go-to idioms, tactics, #decompose, banned tactics, and lean-beam MCP workflow.
---

# Aeneas Lean 4 Reference

## Step Theorem Syntax
Monadic specifications use weakest-precondition notation `⦃ ... ⦄` and the `@[step]` attribute:
```lean
@[step]
theorem my_fn.spec (x : U32) (h : x.val < 100) :
    my_fn x ⦃ r => r.val = x.val + 1 ⦄ := by ...
```
- Pure-function step specs: `@[step_pure <term>]` / `@[step_pure_def]`
- Loops (`-loops-to-rec`): translated as recursive `*_loop` (`partial_fixpoint`) functions; prove specs recursively with `termination_by` + `decreasing_by scalar_decr_tac_preprocess <;> agrind`. Inside a recursive `*_loop` proof, `unfold f; step` can self-apply `f.spec` (termination error) — `split` or `cases` before `step` avoids it.
- Loops (fixed-point `loop` combinator): `loop.spec_decr_nat` (Nat measure) or `loop.spec` (general well-founded measure).
- Constant array indexing step spec command:
  `[local|scoped] step_array_spec (name := thm_name) arr[i]! { x => pred } by tac`

## Go-To Idioms (Try These First!)
- **Switching representations (`BitVec` / `ZMod` / scalars ↔ `Nat` / `Int`, or mixed array/slice + scalar goals):** try **`natify; simp_lists_scalar`** or **`zify; simp_lists_scalar`** before writing manual `BitVec.toNat_*` / `getElem!` bridges.
- **Termination (`decreasing_by`):** use `decreasing_by scalar_decr_tac_preprocess <;> agrind` on single-branch loops, and **`decreasing_by all_goals (scalar_decr_tac_preprocess; agrind)`** on multi-branch or lexicographic tuple recursion (in Lean, `<;>` only runs on the first goal when `decreasing_by` produces multiple subgoals).
- **Naming intermediate outputs:** use **`step*?`** to expand into a `let* ⟨x, h⟩ ← ...` script whenever you need to name outputs/postconditions to refer to them later.
- **After any context compaction / checkpoint:** re-read this skill (`aeneas-lean-proofs`) so banned-tactic rules (`omega`, `scalar_tac`, `scalar_decr_tac`, integer `linarith`/`nlinarith`) and `lean-beam` recovery rules stay active.

## Tactics
- `step [with thm] [as ⟨x, h1, ...⟩] [by tac]` — apply a `@[step]` theorem to the next monadic call (`+splitIte`, `(splits := n)` options; `set_option trace.step true` to trace)
- `step? [with thm] [as ⟨x, h1, ...⟩] [by tac]` — like `step`, printing the explicit `step with <thm>` theorem/assumption used
- `step* [n] [by tac]` — repeatedly apply `step` (up to `n` steps)
- `step*? [n]` — like `step*`, printing the expanded `let* ⟨x, h⟩ ← ...` proof script; **particularly useful to name outputs/postconditions when you need to refer to them later**
- `agrind` — default solver (`@[agrind]`, `@[agrind =]`, `@[agrind →]`)
- `scalar_decr_tac_preprocess` — simplifies `decreasing_by` goals (`simp_wf`, removes `invImage` hypotheses, clears unused/redundant decls); always pair as `decreasing_by scalar_decr_tac_preprocess <;> agrind`
- `simp_scalar [lemmas]` — simplify scalar arithmetic expressions (`@[simp_scalar]`, `@[simp_scalar_safe]`, `@[simp_scalar_hyps_simps]`)
- `simp_lists [lemmas]` — simplify `List`/`Array`/`Slice` get/set/append/take/drop/length expressions (`@[simp_lists]`, `@[simp_lists_safe]`, `@[simp_lists_hyps_simps]`)
- `simp_lists_scalar [lemmas]` — combined list and scalar simplifier (`@[simp_lists]` + `@[simp_scalar]`)
- `simp_ifs [lemmas]` — simplify `if-then-else` expressions (`@[simp_ifs]`, `@[simp_ifs_safe]`, `@[simp_ifs_hyps_simps]`)
- `simp_bool_prop [lemmas]` — simplify boolean/propositional expressions (`@[simp_bool_prop]`, `@[simp_bool_prop_hyps_simps]`)
- `bvify N [at h]` — lift `Nat`/`Int`/scalar propositions to `BitVec N` (`@[bvify]`, `@[bvify_hyps_simps]`)
- `bv_tac N` — decision procedure for `BitVec N` goals
- `natify [at h] [lemmas]` — convert scalars/`BitVec`/`ZMod` to `Nat` (`@[natify]`); when switching representations (e.g., `BitVec` or `ZMod` → `Nat`), **`natify; simp_lists_scalar`** is a powerful combination
- `zify [at h]` — convert to `Int`; similarly, **`zify; simp_lists_scalar`** is powerful when switching to `Int`
- `zmodify [to N] [at h]` — convert to `ZMod` (`@[zmodify]`, `@[zmodify_hyps]`)
- `ring_eq_nf [at h]` — normalize and cancel common terms in ring equalities
- `fcongr [N]` / `fapply` / `fexact` — `congr`/`apply`/`exact` at reducible transparency; **prefer `fcongr`, `fapply`, and `fexact` over `congr`, `apply`, and `exact`** to avoid expensive unfolding/timeouts
- `split_conjs [at h]` — recursively split nested conjunctions (`∧`)
- `olet h : x := e` — generalize `e` as `x` with equality `h : x = e`

## Commands
- `#decompose fn eqThm (clause)*` — **MUST use `#decompose` whenever a function has ≥ 30 let-bindings.** Extracts sub-expressions of `fn` into auxiliary `def`s and proves `eqThm : fn = ...` (apply with `rw [eqThm]`):
  - Clauses (applied sequentially to the updated body; reuses existing names if defeq): `letRange start count => aux`, `full => aux`, `branch idx inner => aux`, `letAt idx (inner) => aux` (`inner` must be parenthesized), `afterLets inner => aux`, `lam n inner => aux`, `appFun inner => aux`, `argArg idx inner => aux`.

## Other Attributes
- `attribute [-step] ...`, `attribute [local step] ...` — deactivate or locally enable step theorems
- `@[step_simps]` — used by `simp only [step_simps]` before `step*` to reduce struct/trait projections

## Banned Tactics
- `scalar_tac`, `scalar_decr_tac`, `omega` — NEVER use these; use `agrind` instead (or `grind` as fallback), and `decreasing_by scalar_decr_tac_preprocess <;> agrind` for termination goals (`scalar_decr_tac` calls `scalar_tac` internally)
- `linarith`, `nlinarith` — banned for integer/scalar goals (scalars, `Nat`, `Int`; use `agrind`/`grind` instead); only acceptable on goals that do **not** manipulate integers (e.g., linear/polynomial algebra over `ℝ`, `ℚ`, or non-integer ordered modules)
- `step* <;> ...`, `all_goals ...`, `cases ... with | Ctor => ...` — use focused `·` blocks (one per goal/branch)
- `partial_fixpoint_induct` — prove recursive `*_loop` specs with `termination_by` + `decreasing_by scalar_decr_tac_preprocess <;> agrind`
- `simp_all` — avoid in large contexts; prefer `agrind` or `simp [*]`
- *(Prefer `fcongr`, `fapply`, and `fexact` over `congr`, `apply`, and `exact` to stay at reducible transparency.)*

## Interactive Proof Workflow (`lean-beam` MCP)
Prefer using the `lean-beam` MCP server (when configured) over repeated batch `lake build` calls (0-based LSP `line`/`character`; pass `workspace: { root: "<abs_path_to_lean_project>" }`):
- **Iterate without `edit → sync` ping-pong:** Call `lean_sync` once after editing to get the document `version` and diagnostics, then **probe candidate tactics in parallel via `lean_run_at`** (or `lean_run_at_handle` / `lean_run_with`) without touching disk. Commit to the file only once tactics succeed, and **batch independent edits/reads in a single turn** rather than alternating single-line `edit_file` → `lean_sync` roundtrips. Use `lean_goals` (`mode: "before"`/`"after"`), `lean_todo`, `lean_hover`, and `lean_definition` for inspection.
- **How to use `lean_close_save` / `lean_save`:** Never use `lean_save` or `lean_close_save` as an error-checker while iterating (they fail on documents with errors and slow down the loop). Iterate with `lean_sync` + `lean_run_at` until errors = 0 (`readiness.save_ready: true`), then call **`lean_close_save`** (preferred over `lean_save` so `.olean` is written AND the `lean --worker` is freed immediately instead of accumulating live workers); afterward, call `lean_refresh` on any downstream importers in dependency order. Call `lean_drop_workspace` before running a final batch `lake build`.
- **Timeout recovery (CRITICAL):** If `lean_sync` or `lean_run_at` ever times out, **immediately call `lean_close`** (or `lean_drop_workspace`) before doing anything else — soft cancellation leaves the `lean --worker` wedged at 100% CPU, causing every subsequent probe on that file to time out behind it. Never retry `lean_run_at`/`lean_sync` on a timed-out file; diagnose the slow declaration with `timeout 30 lake env lean <file>` or `#decompose` it.
