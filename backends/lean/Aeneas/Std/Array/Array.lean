/- Arrays -/
module
public import Aeneas.Data.List
public import Aeneas.Tactic.Step.Init
public import Aeneas.Std.Array.Core
public import Aeneas.Std.Core.Default
public import Aeneas.Data.ListN

public section

namespace Aeneas.Std

open Result Error WP
open Aeneas.Data.ListN

local macro_rules
| `(tactic| get_elem_tactic) => `(tactic| grind)

/-!
# Array
-/

-- Note that we can't define `Array` as a subtype of `List` (that is:
-- `{ l : List α // l.length = n.val }`): Lean would then reject the inductive definitions
-- which use `Array` in a positive position.
-- See the explanations in `Aeneas/Data/ListN.lean`, as well as the github issue:
-- https://github.com/AeneasVerif/aeneas/issues/1138.
structure Array (α : Type u) (n : Usize) where
  list : ListN α n.val
deriving BEq, ReflBEq, LawfulBEq, DecidableEq

@[expose, coe]
def Array.val {α n} (a : Array α n) : List α := a.list.toList

@[simp, scalar_tac_simps, simp_scalar_safe, simp_lists_safe, grind =, agrind =]
theorem Array.property {α n} (s : Array α n) : s.val.length = n.val := by
  simp [Array.val, ListN_length]

@[expose] def Array.from {α n} (l : List α) (h : l.length = n.val) : Array α n :=
  {
    list := cast (congrArg (ListN α) h) (.fromList l)
  }

@[simp, simp_lists_safe, grind =, agrind =]
theorem Array.from_val {α} {n : Usize} (l : List α) (h : l.length = n.val)
  : (Array.from l h).val = l := by
  simp [Array.from, Array.val]
  grind [ListN.from_to_inverse]

@[simp, simp_lists_safe, grind =, agrind =]
theorem Array.val_from {α n} (s : Array α n) h
  : Array.from s.val h = s := by
  rcases s with ⟨l⟩
  simp [val, Array.from] at *
  grind [ListN.to_from_inverse (l:=l)]

theorem Array.eq_iff {α n} (s0 s1 : Array α n) : s0 = s1 ↔ s0.val = s1.val := by
  constructor
  · grind
  · intros p
    simp [val] at p
    have : s1.list ≍ s0.list := by
      have := ListN.to_from_inverse (l:=s0.list)
      have := ListN.to_from_inverse (l:=s1.list)
      grind
    cases s0; cases s1
    grind

@[ext, grind ext, agrind ext]
theorem Array.ext {α n} (s0 s1 : Array α n) (h : s0.val = s1.val) : s0 = s1 :=
  (Array.eq_iff s0 s1).mpr h

/-- We need this to coerce arrays to lists without marking `Array` as reducible.
    Also not that we *do not* want to mark `Array` as reducible: it triggers issues.
-/
instance (α : Type u) (n : Usize) : CoeOut (Array α n) (List α) where
  coe := λ v => v.val

instance {α : Type u} {n : Usize} [Inhabited α] : Inhabited (Array α n) :=
  ⟨ .from (List.replicate n.val default) (by simp) ⟩

@[expose] def Array.empty (α : Type u) : Array α (Usize.ofNat 0) := .from [] (by simp)

/- Registering some theorems for `scalar_tac` -/
@[scalar_tac_simps, grind =, agrind =]
theorem Array.length_eq {α : Type u} {n : Usize} (a : Array α n) : a.val.length = n.val := by
  cases a; simp[*]

@[simp, scalar_tac_simps, simp_scalar_safe, simp_lists_safe, grind, agrind]
abbrev Array.length {α : Type u} {n : Usize} (v : Array α n) : Nat := v.val.length

@[simp, scalar_tac_simps, simp_scalar_safe, simp_lists_safe, grind, agrind]
abbrev Array.v {α : Type u} {n : Usize} (v : Array α n) : List α := v.val

example {α: Type u} {n : Usize} (v : Array α n) : v.length ≤ Usize.max := by
  scalar_tac

@[expose] def Array.make {α : Type u} (n : Usize) (init : List α) (hl : init.length = n.val := by simp) :
  Array α n := .from init (by apply hl)

@[simp, simp_lists_safe, grind =, agrind =]
theorem Array.make_val {α : Type u} (n : Usize) (init : List α) (hl : init.length = n.val) :
  (Array.make n init hl).val = init := by
  simp [Array.make]

example : Array Int (Usize.ofNat 2) := Array.make (Usize.ofNat 2) [0, 1] (by simp)

example : Array Int (Usize.ofNat 2) :=
  let x := 0
  let y := 1
  Array.make (Usize.ofNat 2) [x, y]

example : Result (Array Int (Usize.ofNat 2)) := do
  let x ← ok 0
  let y ← ok 1
  ok (Array.make (Usize.ofNat 2) [x, y])

instance {α : Type u} {n : Usize} : GetElem (Array α n) Nat α (fun a i => i < a.val.length) where
  getElem a i h := getElem a.val i h

@[simp, grind =, agrind =, simp_lists_safe, simp_lists_hyps_simps]
theorem Array.getElem_Nat_eq {α : Type u} {n : Usize} (v : Array α n) (i : Nat) (h : i < v.val.length) :
    v[i] = v.val[i] := rfl

instance {α : Type u} {n : Usize} : GetElem? (Array α n) Nat α (fun a i => i < a.val.length) where
  getElem? a i := getElem? a.val i

@[simp, scalar_tac_simps, simp_lists_hyps_simps, simp_lists_safe, grind =, agrind =]
theorem Array.getElem?_Nat_eq {α : Type u} {n : Usize} (v : Array α n) (i : Nat) : v[i]? = v.val[i]? := by rfl

@[simp, scalar_tac_simps, simp_lists_hyps_simps, simp_lists_safe, grind = _, agrind = _]
theorem Array.getElem!_Nat_eq {α : Type u} [Inhabited α] {n : Usize} (v : Array α n) (i : Nat) : v[i]! = v.val[i]! := by
  simp only [getElem!]; split <;> simp_all; rfl

instance {α : Type u} {n : Usize} : GetElem (Array α n) Usize α (fun a i => i.val < a.val.length) where
  getElem a i h := getElem a.val i.val h

@[simp, grind =, agrind =, simp_lists_safe, simp_lists_hyps_simps]
theorem Array.getElem_Usize_eq {α : Type u} {n : Usize} (v : Array α n) (i : Usize) (h : i.val < v.val.length) :
    v[i]'h = v.val[i.val] := rfl

instance {α : Type u} {n : Usize} : GetElem? (Array α n) Usize α (fun a i => i.val < a.val.length) where
  getElem? a i := getElem? a.val i.val

@[simp, scalar_tac_simps, simp_lists_hyps_simps, simp_lists_safe, grind =, agrind =]
theorem Array.getElem?_Usize_eq {α : Type u} {n : Usize} (v : Array α n) (i : Usize) : v[i]? = v.val[i.val]? := by rfl

@[simp, scalar_tac_simps, simp_lists_hyps_simps, simp_lists_safe, grind = _, agrind = _]
theorem Array.getElem!_Usize_eq {α : Type u} [Inhabited α] {n : Usize} (v : Array α n) (i : Usize) : v[i]! = v.val[i.val]! := by
  simp only [getElem!]; split <;> simp_all; rfl

@[simp, scalar_tac_simps, simp_lists_hyps_simps, grind, agrind] abbrev Array.get? {α : Type u} {n : Usize} (v : Array α n) (i : Nat) : Option α := getElem? v i
@[simp, scalar_tac_simps, simp_lists_hyps_simps, grind, agrind] abbrev Array.get! {α : Type u} {n : Usize} [Inhabited α] (v : Array α n) (i : Nat) : α := getElem! v i

@[simp]
abbrev Array.slice {α : Type u} {n : Usize} [Inhabited α] (v : Array α n) (i j : Nat) : List α :=
  v.val.slice i j

@[expose] def Array.index_usize {α : Type u} {n : Usize} (v: Array α n) (i: Usize) : Result α :=
  match v[i]? with
  | none => fail .arrayOutOfBounds
  | some x => ok x

-- For initialization
@[expose, rust_fun "core::array::repeat" -canFail -lift (keepTraitClauses := [false])]
def Array.repeat {α : Type u} (n : Usize) (x : α) : Array α n :=
  .from (List.replicate n.val x) (by simp_all)

@[simp]
theorem Array.repeat_val (n : Usize) (x : α) : (Array.repeat n x).val = List.replicate n.val x := by
  simp only [Array.repeat, Array.from_val]

@[step]
theorem Array.index_usize_spec {α : Type u} {n : Usize} (v: Array α n) (i: Usize)
  (hbound : i.val < v.length) :
  (v.index_usize i) ⦃ x => x = v.val[i.val] ⦄ := by
  grind [index_usize]

@[expose] def Array.set {α : Type u} {n : Usize} (v: Array α n) (i: Usize) (x: α) : Array α n :=
  .from (v.val.set i.val x) (by have := v.property; simp [*])

@[expose] def Array.set_opt {α : Type u} {n : Usize} (v: Array α n) (i: Usize) (x: Option α) : Array α n :=
  .from (v.val.set_opt i.val x) (by have := v.property; simp [*])

@[simp, scalar_tac_simps, simp_lists_hyps_simps, simp_lists_safe, grind =, agrind =]
theorem Array.set_val_eq {α : Type u} {n : Usize} (v: Array α n) (i: Usize) (x: α) :
  (v.set i x).val = v.val.set i.val x := by
  simp [set]

@[simp, scalar_tac_simps, simp_lists_hyps_simps, simp_lists_safe, grind =, agrind =]
theorem Array.set_opt_val_eq {α : Type u} {n : Usize} (v: Array α n) (i: Usize) (x: Option α) :
  (v.set_opt i x).val = v.val.set_opt i.val x := by
  simp [set_opt]


/-- Using `↓` to eagerly simplify combinations of `set` and `getElem!` in expressions like:
`(((l.set i0 x0) ...).set in xn)[j]!`

Otherwise we might lose a lot of time reordering the `set` expressions.
-/
@[simp↓, simp_lists_safe↓]
theorem Array.getElem!_Usize_set_ne
  {α : Type u} {N : Usize} [Inhabited α] (a: Array α N) (i j : Usize) (x: α)
  (h : i.val ≠ j.val) : (a.set i x)[j]! = a[j]!
  := by
  simp only [getElem!_Usize_eq, set_val_eq]; grind

@[simp↓, simp_lists_safe↓]
theorem Array.getElem_Usize_set_ne
  {α : Type u} {N : Usize} (a: Array α N) (i j : Usize) (x: α)
  (h : i.val ≠ j.val ∧ j.val < a.length) :
  (a.set i x)[j] = a[j]
  := by
  grind

@[simp↓, simp_lists_safe↓]
theorem Array.getElem!_Usize_set_eq
  {α : Type u} {N : Usize} [Inhabited α] (a: Array α N) (i i' : Usize) (x: α)
  (h : i = i' ∧ i'.val < a.length) : getElem! (a.set i x) i' = x
  := by
  simp only [getElem!_Usize_eq, set_val_eq]; grind

@[simp↓, simp_lists_safe↓]
theorem Array.getElem_Usize_set_eq
  {α : Type u} {N : Usize} (a: Array α N) (i j : Usize) (x: α)
  (h : i = j ∧ j.val < a.length) :
  (a.set i x)[j] = x
  := by
  grind

/-- Using `↓` to eagerly simplify combinations of `set` and `getElem!` in expressions like:
`(((l.set i0 x0) ...).set in xn)[j]!`

Otherwise we might lose a lot of time reordering the `set` expressions.
-/
@[simp↓, simp_lists_safe↓]
theorem Array.getElem!_Nat_set_ne
  {α : Type u} {N : Usize} [Inhabited α] (a: Array α N) (i : Usize) (j : Nat) (x: α)
  (h : i.val ≠ j) : (a.set i x)[j]! = a[j]!
  := by simp only [getElem!_Nat_eq, set_val_eq]; grind

@[simp↓, simp_lists_safe↓]
theorem Array.getElem_Nat_set_ne
  {α : Type u} {N : Usize} (a: Array α N) (i : Usize) (j : Nat) (x: α)
  (h0 : j < (a.set i x).length) (h1 : i.val ≠ j) :
  (a.set i x)[j]'h0 = a[j]
  := by grind

@[simp↓, simp_lists_safe↓]
theorem Array.getElem!_Nat_set_eq
  {α : Type u} {N : Usize} [Inhabited α] (a: Array α N) (i : Usize) (i' : Nat) (x: α)
  (h : i.val = i' ∧ i' < a.length) : getElem! (a.set i x) i' = x
  := by simp only [getElem!_Nat_eq, set_val_eq]; grind

@[simp↓, simp_lists_safe↓]
theorem Array.getElem_Nat_set_eq
  {α : Type u} {N : Usize} (a: Array α N) (i : Usize) (j : Nat) (x: α)
  (h0 : j < (a.set i x).length) (h1 : i.val = j) :
  (a.set i x)[j]'h0 = x
  := by grind

@[scalar_tac_simps, simp_lists_safe, grind =, agrind =]
theorem Array.set_length {α : Type u} {n : Usize} (v: Array α n) (i: Usize) (x: α) :
  (v.set i x).length = v.length := by simp

@[expose] def Array.update {α : Type u} {n : Usize} (v: Array α n) (i: Usize) (x: α) : Result (Array α n) :=
  match v[i]? with
  | none => fail .arrayOutOfBounds
  | some _ =>
    ok (.from (v.val.set i.val x) (by have := v.property; simp [*]))

@[step]
theorem Array.update_spec {α : Type u} {n : Usize} (v: Array α n) (i: Usize) (x : α)
  (hbound : i.val < v.length) :
  v.update i x ⦃ nv => nv = v.set i x ⦄
  := by
  simp only [update, set]
  simp at *
  split <;> simp_all

@[expose] def Array.index_mut_usize {α : Type u} {n : Usize} (v: Array α n) (i: Usize) :
  Result (α × (α -> Array α n)) := do
  let x ← index_usize v i
  ok (x, set v i)

@[step]
theorem Array.index_mut_usize_spec {α : Type u} {n : Usize} (v: Array α n) (i: Usize)
  (hbound : i.val < v.length) :
  v.index_mut_usize i ⦃ x back => x = v.val[i.val] ∧ back = set v i ⦄ := by
  simp only [index_mut_usize, Bind.bind]
  apply spec_bind (index_usize_spec v i hbound)
  intro x hx
  simp [hx]

@[simp]
theorem Array.set_getElem!_eq {α} {n : Usize} [Inhabited α] (x : Array α n) (i : Usize) :
  x.set i (x.val[i.val]!) = x := by
  have := @List.set_getElem_self _ x.val i.val
  simp only [Array.eq_iff, set_val_eq, List.set_getElem!]

@[simp]
theorem Array.set_getElem_eq {α} {n : Usize} (x : Array α n) (i : Usize) (h : i.val < x.length) :
  x.set i x[i] = x := by
  have h' : i.val < x.val.length := by
    simpa using h
  have hself : x.val.set i.val x.val[i.val] = x.val :=
    List.set_getElem_self (as := x.val) (i := i.val) (h := h')
  simp only [Array.eq_iff, set_val_eq] at hself ⊢
  exact hself

@[simp↓, simp_lists_safe↓]
theorem Array.getElem_set_eq {α} {n : Usize} (v : Array α n) (i : Usize) (x : α) (h : i.val < (v.set i x).length) :
  (v.set i x)[i]'h = x := by
  cases v
  unfold set getElem instGetElemArrayUsizeLtNatValLengthVal
  simp only [Array.from_val, List.getElem_set_self]

@[simp↓, simp_lists_safe↓]
theorem Array.getElem_set_eq' {α} {n : Usize} (v : Array α n) (i j : Usize) (x : α) (h : j.val < (v.set i x).length)
  (h' : i = j) :
  (v.set i x)[j]'h = x := by
  simp only [↓getElem_set_eq, h']

@[simp↓, simp_lists_safe↓]
theorem Array.getElem_set_neq {α} {n : Usize} (v : Array α n) (i j : Usize) (x : α)
  (h : j.val < (v.set i x).length) (h' : i ≠ j) :
  (v.set i x)[j]'h = v[j] := by
  cases v
  unfold set getElem instGetElemArrayUsizeLtNatValLengthVal
  simp only [ne_eq, UScalar.neq_to_neq_val] at *
  simp_lists [List.getElem_set_ne]

/-- Small helper (this function doesn't model a specific Rust function) -/
@[expose] def Array.clone {α : Type u} {n : Usize} (clone : α → Result α) (s : Array α n) : Result (Array α n) := do
  let s' ← List.clone clone s.val
  ok (.from s' (by have:= s'.property; scalar_tac))

theorem Array.clone_length {α : Type u} {n : Usize} (clone : α → Result α) (s s' : Array α n) (h : Array.clone clone s = ok s') :
  s'.length = s.length := by
  simp [Array.clone] at h
  cases h2 : List.clone clone ↑s <;> simp_all

@[step]
theorem Array.clone_spec {α : Type u} {n : Usize} {clone : α → Result α} {s : Array α n} (h : ∀ x ∈ s.val, clone x = ok x) :
  Array.clone clone s ⦃ s' => s' = s ⦄ := by
  simp only [Array.clone]
  apply spec_bind (List.clone_spec h)
  intro l' hl'
  simp [hl']

@[expose, rust_fun "core::array::{core::clone::Clone<[@T; @N]>}::clone"]
def core.array.CloneArray.clone
  {T : Type _} {N : Usize} (cloneInst : core.clone.Clone T) (a : Array T N) : Result (Array T N) :=
  Array.clone cloneInst.clone a

@[step]
theorem core.array.CloneArray.clone_spec {T : Type _} {N : Usize} (cloneInst : core.clone.Clone T) (a : Array T N)
  (h : ∀ x ∈ a.val, cloneInst.clone x = ok x) :
  core.array.CloneArray.clone cloneInst a ⦃ a' => a = a' ⦄:= by
  unfold clone
  apply spec_mono (Array.clone_spec h)
  intro a' ha'
  exact ha'.symm

@[expose, rust_fun "core::array::{core::clone::Clone<[@T; @N]>}::clone_from"]
def core.array.CloneArray.clone_from {T : Type _} {N : Usize} (cloneInst : core.clone.Clone T)
  (self source : Array T N) : Result (Array T N) := do
  let updated ← List.mapM_with_length (fun p => cloneInst.clone_from p.1 p.2)
    (self.val.zip source.val)
  ok (.from updated.val (by simp [updated.property]))

@[step]
theorem core.array.CloneArray.clone_from_spec {T : Type _} {N : Usize} (cloneInst : core.clone.Clone T)
  (self source : Array T N)
  (h : ∀ p ∈ self.val.zip source.val, cloneInst.clone_from p.1 p.2 = ok p.2) :
  core.array.CloneArray.clone_from cloneInst self source ⦃ source' => source = source' ⦄ := by
  unfold clone_from
  apply spec_bind (List.mapM_with_length_spec
    (l := self.val.zip source.val)
    (post := fun i x => source.val[i]? = some x) (by
      intro i hi
      rw [h _ (List.getElem_mem hi)]
      simp [show i < N.val by simpa using hi]))
  intro updated hu
  simp only [spec_ok, Array.eq_iff, Array.from_val]
  apply List.ext_getElem
  · simp [updated.property]
  · intro i hi hj
    exact Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans (hu i hj))

@[expose, reducible, rust_trait_impl "core::clone::Clone<[@T; @N]>"]
def core.clone.CloneArray {T : Type _} (N : Usize)
  (cloneCloneInst : core.clone.Clone T) : core.clone.Clone (Array T N) := {
  clone := core.array.CloneArray.clone cloneCloneInst
  clone_from := core.array.CloneArray.clone_from cloneCloneInst
}

@[expose] def Array.setSlice! {α : Type u} {n} (s : Array α n) (i : ℕ) (s' : List α) : Array α n :=
  .from (s.val.setSlice! i s') (by scalar_tac)

@[simp, simp_lists_safe, grind =, agrind =]
theorem Array.setSlice!_val {α : Type u} {n} (s : Array α n) (i : ℕ) (s' : List α) :
  (s.setSlice! i s').val = s.val.setSlice! i s' := by
  simp [Array.setSlice!]

@[simp_lists_safe]
theorem Array.setSlice!_getElem!_prefix {α} {n} [Inhabited α]
  (s : Array α n) (s' : List α) (i j : ℕ) (h : j < i) :
  (s.setSlice! i s')[j]! = s[j]! := by
  simp only [Array.setSlice!, Array.from_val, Array.getElem!_Nat_eq]
  simp_lists

@[simp_lists_safe]
theorem Array.setSlice!_getElem_prefix {α} {n}
  (s : Array α n) (s' : List α) (i j : ℕ) (h : j < i ∧ j < s.length) :
  (s.setSlice! i s')[j] = s[j] := by
  have hj' : j < (s.setSlice! i s').length := by scalar_tac
  have h1 : (s.setSlice! i s')[j]? = s[j]? := by
    simp only [Array.getElem?_Nat_eq, Array.setSlice!, Array.from_val]
    simp_lists [List.setSlice!_getElem?_prefix]
  simp only [Array.getElem?_Nat_eq, List.getElem?_eq_getElem hj', List.getElem?_eq_getElem h.2,
    Option.some.injEq] at h1
  exact h1

@[simp_lists_safe]
theorem Array.setSlice!_getElem!_middle {α} {n} [Inhabited α]
  (s : Array α n) (s' : List α) (i j : ℕ) (h : i ≤ j ∧ j - i < s'.length ∧ j < s.length) :
  (s.setSlice! i s')[j]! = s'[j - i]! := by
  simp only [Array.setSlice!, Array.from_val, Array.getElem!_Nat_eq]
  simp_lists

@[simp_lists_safe]
theorem Array.setSlice!_getElem_middle {α} {n}
  (s : Array α n) (s' : List α) (i j : ℕ) (h : i ≤ j ∧ j - i < s'.length ∧ j < s.length) :
  (s.setSlice! i s')[j] = s'[j - i] := by
  have hj' : j < (s.setSlice! i s').length := by
    scalar_tac
  have hji : j - i < s'.length := h.2.1
  have h1 : (s.setSlice! i s')[j]? = s'[j - i]? := by
    simp only [Array.getElem?_Nat_eq, Array.setSlice!, Array.from_val]
    simp_lists [List.setSlice!_getElem?_middle]
  simp only [Array.getElem?_Nat_eq, List.getElem?_eq_getElem hj', List.getElem?_eq_getElem hji,
    Option.some.injEq] at h1
  exact h1

theorem Array.setSlice!_getElem!_suffix {α} {n} [Inhabited α]
  (s : Array α n) (s' : List α) (i j : ℕ) (h : i + s'.length ≤ j) :
  (s.setSlice! i s')[j]! = s[j]! := by
  simp only [Array.setSlice!, Array.from_val, Array.getElem!_Nat_eq]
  simp_lists

theorem Array.setSlice!_getElem_suffix {α} {n}
  (s : Array α n) (s' : List α) (i j : ℕ) (h : i + s'.length ≤ j ∧ j < s.length) :
  (s.setSlice! i s')[j] = s[j] := by
  have hj' : j < (s.setSlice! i s').length := by scalar_tac
  have h1 : (s.setSlice! i s')[j]? = s[j]? := by
    simp only [Array.getElem?_Nat_eq, Array.setSlice!, Array.from_val]
    simp_lists [List.setSlice!_getElem?_suffix]
  simp only [Array.getElem?_Nat_eq, List.getElem?_eq_getElem hj', List.getElem?_eq_getElem h.2,
    Option.some.injEq] at h1
  exact h1
/- Remark: see the comment for `core.default.DefaultArray` -/
@[expose, rust_fun "core::array::{core::default::Default<[@T; @N]>}::default"]
def core.default.DefaultArray.default {T : Type _} (N : Usize) (defaultInst : core.default.Default T) : Result (Array T N) := do
  let x ← defaultInst.default
  .ok (Array.repeat N x)

/- Remark: the `Default` instance actually doesn't exist for *any* const generic `N`. Rather,
   there exists one instance per known length different from 0 (and a different instance for
   the case where the length is equal to 0, because in this case we don't need the type of
   the elements to have a default value). We factor the cases where `N` is ≠ 0 in the Lean model.
 -/
@[expose, reducible, rust_trait_impl "core::default::Default<[@T; @N]>"]
def core.default.DefaultArray {T : Type _} (N : Usize)
  (defaultInst : core.default.Default T) : core.default.Default (Array T N) := {
  default := core.default.DefaultArray.default N defaultInst
}

@[expose, rust_fun "core::array::{core::default::Default<[@T; 0]>}::default"]
def core.default.DefaultArrayEmpty.default (T : Type _) : Result (Array T (Usize.ofNat 0)) :=
  ok (.from []  (by scalar_tac))

/- See the comments for `core.default.DefaultArray` -/
@[expose, reducible, rust_trait_impl "core::default::Default<[@T; 0]>"]
def core.default.DefaultArrayEmpty (T : Type _) : core.default.Default (Array T (Usize.ofNat 0)) := {
  default := core.default.DefaultArrayEmpty.default T
}

@[expose, reducible, rust_trait_impl "core::marker::Copy<[@T; @N]>"]
def Array.Insts.CoreMarkerCopy {T : Type _} (N : Std.Usize)
  (markerCopyInst : core.marker.Copy T) : core.marker.Copy (Array T N) := {
  cloneInst := core.clone.CloneArray N markerCopyInst.cloneInst
}

end Aeneas.Std
