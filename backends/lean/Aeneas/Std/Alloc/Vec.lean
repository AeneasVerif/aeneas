/- `alloc::vec` -/
module
public import Lean
public import Lean.Meta.Tactic.Simp
public import Init.Data.List.Basic
public import Aeneas.Std.Scalar
public import Aeneas.Std.Slice
public import Aeneas.Tactic.Solver.ScalarTac
public import Aeneas.Tactic.Step.Init
public import Aeneas.Std.WP

public section

namespace Aeneas

namespace Std

open Result Error WP

local macro_rules
| `(tactic| get_elem_tactic) => `(tactic| grind)

namespace alloc.vec

-- Note that `Vec` has to be a `structure` wrapping a `Slice`: defining it as an alias
-- (`def Vec (α : Type u) := Slice α`, or even an `abbrev`) introduces positivity
-- issue, because the kernel does not unfold the alias when checking that a recursive
-- occurrence is legal. See the explanations in `Aeneas/Data/ListN.lean`, as well
-- as https://github.com/AeneasVerif/aeneas/issues/1138.
@[rust_type "alloc::vec::Vec"]
structure Vec (α : Type u) where
  slice : Slice α
deriving BEq, ReflBEq, LawfulBEq, DecidableEq

@[expose, coe]
def Vec.val {α} (v : Vec α) : List α := (Slice.val v.slice)

/-- We need this to coerce vectors to lists without marking `Vec` as reducible.
    Also not that we *do not* want to mark `Vec` as reducible: it triggers issues.
-/
instance (α : Type u) : CoeOut (Vec α) (List α) where
  coe := λ v => v.val

@[expose] def Vec.from {α} (l : List α) (h : l.length ≤ Usize.max) : Vec α := {slice := Slice.from l h}

@[simp, simp_lists_safe, grind =, agrind =]
theorem Vec.from_val {α} (l : List α) (h : l.length ≤ Usize.max)
  : (Vec.from l h).val = l := by simp [Vec.from, Vec.val]

@[simp, simp_lists_safe, grind =, agrind =]
theorem Vec.val_from {α} (s : Vec α) h
  : Vec.from s.val h = s := by simp [Vec.from, Vec.val]

@[simp, scalar_tac s.val]
theorem Vec.property {α} (s : Vec α) : s.val.length ≤ Usize.max := by
  simp [Vec.val]

grind_pattern Vec.property => s.val
grind_pattern [agrind] Vec.property => s.val

theorem Vec.len_ineq {α : Type u} (v : Vec α) : v.val.length ≤ Usize.max := by
  cases v; simp[*]

theorem Vec.eq_iff {α} (s0 s1 : Vec α) : s0 = s1 ↔ s0.val = s1.val := by
  cases s0; cases s1
  simp [Vec.val, Slice.eq_iff]

@[ext, grind ext, agrind ext]
theorem Vec.ext {α} (s0 s1 : Vec α) (h : s0.val = s1.val) : s0 = s1 :=
  (Vec.eq_iff s0 s1).mpr h

@[simp, scalar_tac_simps, simp_scalar_safe, simp_lists_safe, grind, agrind]
abbrev Vec.length {α : Type u} (v : Vec α) : Nat := v.val.length

@[simp, scalar_tac_simps, simp_scalar_safe, simp_lists_safe, grind, agrind]
abbrev Vec.v {α : Type u} (v : Vec α) : List α := v.val

example {a: Type u} (v : Vec a) : v.length ≤ Usize.max := by
  simp

@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::new" -canFail -lift]
abbrev Vec.new (α : Type u): Vec α := (.from [] (by simp))

instance (α : Type u) : Inhabited (Vec α) := by
  constructor
  apply Vec.new

@[simp, rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::len" -canFail -lift (keepParams := [true,false])]
abbrev Vec.len {α : Type u} (v : Vec α) : Usize :=
  Usize.ofNatCore v.val.length (by grind)

@[simp, scalar_tac_simps, simp_lists_safe, grind =, agrind =]
theorem Vec.len_val {α : Type u} (v : Vec α) : (Vec.len v).val = v.length :=
  by simp

grind_pattern Vec.len_val => v.length
grind_pattern [agrind] Vec.len_val => v.length

/-- Model of `Vec::is_empty` (<https://doc.rust-lang.org/std/vec/struct.Vec.html#method.is_empty>):
    `true` iff the vector has no elements. -/
@[expose, rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::is_empty" (keepParams := [true,false])]
def Vec.is_empty {α : Type u} (v : Vec α) : Result Bool := ok (v.length = 0)

/-- `alloc::vec::Vec::is_empty`: `true` iff the vector has no elements. -/
@[step]
theorem Vec.is_empty.spec {α : Type u} (v : Vec α) :
    Vec.is_empty v ⦃ (b : Bool) => b = (v.length = 0) ⦄ := by
  simp [is_empty]

instance {α : Type u} : GetElem (Vec α) Nat α (fun a i => i < a.val.length) where
  getElem a i h := getElem a.val i h

@[simp, simp_lists_safe, simp_lists_hyps_simps, grind =, agrind =]
theorem Vec.getElem_Nat_eq {α : Type u} (v : Vec α) (i : Nat) (h : i < v.val.length) :
    v[i]'h = v.val[i] := rfl

instance {α : Type u} : GetElem? (Vec α) Nat α (fun a i => i < a.val.length) where
  getElem? a i := getElem? a.val i
  getElem! a i := getElem! a.val i

@[simp, scalar_tac_simps, simp_lists_hyps_simps, simp_lists_safe, grind =, agrind =]
theorem Vec.getElem?_Nat_eq {α : Type u} (v : Vec α) (i : Nat) : v[i]? = v.val[i]? := by rfl

@[simp, scalar_tac_simps, simp_lists_hyps_simps, simp_lists_safe, grind =, agrind =]
theorem Vec.getElem!_Nat_eq {α : Type u} [Inhabited α] (v : Vec α) (i : Nat) : v[i]! = v.val[i]! := by rfl

instance {α : Type u} : GetElem (Vec α) Usize α (fun a i => i < a.val.length) where
  getElem a i h := getElem a.val i.val h

@[simp, grind =, agrind =, simp_lists_safe, simp_lists_hyps_simps]
theorem Vec.getElem_Usize_eq {α : Type u} (v : Vec α) (i : Usize) (h : i.val < v.val.length) :
    v[i]'h = v.val[i.val] := rfl

instance {α : Type u} : GetElem? (Vec α) Usize α (fun a i => i < a.val.length) where
  getElem? a i := getElem? a.val i.val
  getElem! a i := getElem! a.val i.val

@[simp, scalar_tac_simps, simp_lists_safe, simp_lists_hyps_simps, grind =, agrind =]
theorem Vec.getElem?_Usize_eq {α : Type u} (v : Vec α) (i : Usize) : v[i]? = v.val[i.val]? := by rfl

@[simp, scalar_tac_simps, simp_lists_safe, simp_lists_hyps_simps, grind =, agrind =]
theorem Vec.getElem!_Usize_eq {α : Type u} [Inhabited α] (v : Vec α) (i : Usize) : v[i]! = v.val[i.val]! := by rfl

@[simp, scalar_tac_simps, simp_lists_safe, simp_lists_hyps_simps, grind, agrind]
abbrev Vec.get? {α : Type u} (v : Vec α) (i : Nat) : Option α := getElem? v i

@[simp, scalar_tac_simps, simp_lists_safe, simp_lists_hyps_simps, grind, agrind]
abbrev Vec.get! {α : Type u} [Inhabited α] (v : Vec α) (i : Nat) : α := getElem! v i

@[expose] def Vec.set {α : Type u} (v: Vec α) (i: Usize) (x: α) : Vec α :=
  .from (v.val.set i.val x) (by have := v.property; simp [*])

@[expose] def Vec.set_opt {α : Type u} (v: Vec α) (i: Usize) (x: Option α) : Vec α :=
  .from (v.val.set_opt i.val x) (by have := v.property; simp [*])

@[simp, scalar_tac_simps, simp_lists_hyps_simps, grind =, agrind =]
theorem Vec.set_val_eq {α : Type u} (v: Vec α) (i: Usize) (x: α) :
  v.set i x = v.val.set i.val x := by
  simp [set]

@[simp, scalar_tac_simps, simp_lists_hyps_simps, grind =, agrind =]
theorem Vec.set_opt_val_eq {α : Type u} (v: Vec α) (i: Usize) (x: Option α) :
  (v.set_opt i x) = v.val.set_opt i.val x := by
  simp [set_opt]

@[expose, irreducible, rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::push" (keepParams := [true,false])]
def Vec.push {α : Type u} (v : Vec α) (x : α) : Result (Vec α)
  :=
  let nlen := List.length v.val + 1
  if h : nlen ≤ U32.max || nlen ≤ Usize.max then
    ok (.from (List.concat v.val x) (by simp; scalar_tac))
  else
    fail maximumSizeExceeded

@[step]
theorem Vec.push_spec {α : Type u} (v : Vec α) (x : α) (h : v.val.length < Usize.max) :
  v.push x ⦃ v1 =>
  v1.val = v.val ++ [x] ⦄ := by
  unfold push; grind

/-- Model of `Vec::pop` (<https://doc.rust-lang.org/std/vec/struct.Vec.html#method.pop>):
    removes the last element and returns it, or returns `none` if the vector is empty.

    The standard library defines it as:
    ```rust
    pub fn pop(&mut self) -> Option<T> {
        if self.len == 0 {
            None
        } else {
            self.len -= 1;
            unsafe {
                core::hint::assert_unchecked(self.len < self.capacity());
                Some(ptr::read(self.as_ptr().add(self.len())))
            }
        }
    }
    ```
    The model has the same two cases, and it does not fail, because `pop` does not panic. `n` is
    the decremented length: `pop` returns the element at index `n` and keeps the first `n`. -/
@[expose, rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::pop" (keepParams := [true,false])]
def Vec.pop {α : Type u} (v : Vec α) : Result (Option α × Vec α) :=
  if h : v.val.length = 0 then ok (none, v)
  else
    let n := v.val.length - 1
    ok (some (v.val[n]'(by scalar_tac)), .from (v.val.take n) (by scalar_tac))

/-- `alloc::vec::Vec::pop`: `x` is the last element of `v`, if there is one, and `v'` is `v`
    without it. The last two conjuncts follow from the first two. They give the length to
    `scalar_tac`, and the two cases on `x` in the form of `Vec.push_spec`: `none` means `v` is
    empty, and `some a` means `v` is `v'` followed by `a`. -/
@[step]
theorem Vec.pop.spec {α : Type u} (v : Vec α) :
    Vec.pop v ⦃ x v' =>
      x = v.val.getLast? ∧
      v'.val = v.val.dropLast ∧
      v'.length = v.length - 1 ∧
      match x with
      | none => v.val = []
      | some a => v'.val ++ [a] = v.val ⦄ := by
  unfold pop
  split
  · simp_all
  · simp [List.getLast?_eq_getElem?, List.dropLast_eq_take, List.take_append_getElem]
    scalar_tac

@[expose, rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::insert" (keepParams := [true, false])]
def Vec.insert {α : Type u} (v: Vec α) (i: Usize) (x: α) : Result (Vec α) :=
  if i.val < v.length then
    if h : v.length < Usize.max then
      ok (.from (v.val.insertIdx i x)
        (List.length_insertIdx_le_succ.trans (Nat.succ_le_of_lt h)))
    else
      fail maximumSizeExceeded
  else
    fail arrayOutOfBounds

@[step]
theorem Vec.insert_spec {α : Type u} (v: Vec α) (i: Usize) (x: α)
  (hbound : i.val < v.length)
  (hsize : v.length < Usize.max) :
  v.insert i x ⦃ nv => nv.val = v.val.insertIdx i x ⦄ := by
  simp [insert, *]

@[expose] def Vec.index_usize {α : Type u} (v: Vec α) (i: Usize) : Result α :=
  match v[i.val]? with
  | none => fail .arrayOutOfBounds
  | some x => ok x

@[step]
theorem Vec.index_usize_spec {α : Type u} (v: Vec α) (i: Usize)
  (hbound : i.val < v.length) :
  v.index_usize i ⦃ x => x = v.val[i.val] ⦄ := by
  simp only [index_usize]
  simp at *
  simp [*]

@[expose] def Vec.update {α : Type u} (v: Vec α) (i: Usize) (x: α) : Result (Vec α) :=
  match v.val[i.val]? with
  | none => fail .arrayOutOfBounds
  | some _ =>
    ok (.from (v.val.set i x) (by have := v.property; simp [*] ))

@[step]
theorem Vec.update_spec {α : Type u} (v: Vec α) (i: Usize) (x : α)
  (hbound : i.val < v.length) :
  v.update i x ⦃ nv => nv = v.set i x ⦄ := by
  simp only [update, set]
  simp at *
  split <;> simp_all

@[scalar_tac_simps, grind =, agrind =]
theorem Vec.set_length {α : Type u} (v: Vec α) (i: Usize) (x: α) :
  (v.set i x).length = v.length := by simp

@[expose] def Vec.index_mut_usize {α : Type u} (v: Vec α) (i: Usize) :
  Result (α × (α → Vec α)) :=
  do let x ← Vec.index_usize v i
     ok (x, Vec.set v i)

@[step]
theorem Vec.index_mut_usize_spec {α : Type u} (v: Vec α) (i: Usize)
  (hbound : i.val < v.length) :
  v.index_mut_usize i ⦃ x y => x = v.val[i.val] ∧ y = v.set i ⦄ := by
  simp only [index_mut_usize]
  apply spec_bind (index_usize_spec v i hbound)
  intro x hx
  simp [hx]

@[expose, rust_fun "alloc::vec::{core::ops::index::Index<alloc::vec::Vec<@T>, @I, @O>}::index"
  (keepParams := [true,true,false, true])]
def Vec.index {T I Output : Type _} (inst : core.slice.index.SliceIndex I (Slice T) Output)
  (self : Vec T) (i : I) : Result Output :=
  inst.index i self.slice

@[expose, rust_fun "alloc::vec::{core::ops::index::IndexMut<alloc::vec::Vec<@T>, @I, @O>}::index_mut"
  (keepParams := [true,true,false, true])]
def Vec.index_mut {T I Output : Type _} (inst : core.slice.index.SliceIndex I (Slice T) Output)
  (self : Vec T) (i : I) :
  Result (Output × (Output → Vec T)) := do
  let ⟨o, back⟩ ← inst.index_mut i self.slice
  pure ⟨o, fun o' => {slice := back o'}⟩

@[expose, reducible,
  rust_trait_impl "core::ops::index::Index<alloc::vec::Vec<@T>, @T, @O>" (keepParams := [true, true, false, true])]
def Vec.Index {T I Output : Type _}
  (inst : core.slice.index.SliceIndex I (Slice T) Output) :
  core.ops.index.Index (alloc.vec.Vec T) I Output := {
  index := Vec.index inst
}

@[expose, reducible,
  rust_trait_impl "core::ops::index::IndexMut<alloc::vec::Vec<@T>, @T, @O>" (keepParams := [true, true, false, true])]
def Vec.IndexMut {T I Output : Type _}
  (inst : core.slice.index.SliceIndex I (Slice T) Output) :
  core.ops.index.IndexMut (alloc.vec.Vec T) I Output := {
  indexInst := Vec.Index inst
  index_mut := Vec.index_mut inst
}

@[simp, step_simps]
theorem Vec.index_slice_index {α : Type _} (v : Vec α) (i : Usize) :
  Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i =
  Vec.index_usize v i := by
  simp [Vec.index, Vec.index_usize, Slice.index_usize]
  rfl

@[simp, step_simps]
theorem Vec.index_mut_slice_index {α : Type _} (v : Vec α) (i : Usize) :
  Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i =
  index_mut_usize v i := by
  simp [Vec.index_mut, Vec.index_mut_usize, Slice.index_mut_usize]
  apply congrArg (fun k => bind (v.slice.index_usize i) k)
  funext x
  simp [Functor.map]
  funext x'
  apply Vec.ext
  simp [Vec.set, Vec.from, Slice.set, Slice.setAtNat]
  rfl

-- Vec index/index_mut with RangeTo

@[step]
theorem Vec.index_RangeTo_spec {α : Type _} (v : Vec α) (r : core.ops.range.RangeTo Usize)
    (h : r.end ≤ v.length) :
    Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice α) v r
    ⦃ s1 =>
      s1.val = v.val.slice 0 r.end ∧
      s1.length = r.end ⦄ := by
  simp only [Vec.index]
  have := core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec r v.slice h
  exact this

@[step]
theorem Vec.index_mut_RangeTo_spec {α : Type _} (v : Vec α) (r : core.ops.range.RangeTo Usize)
    (h : r.end ≤ v.length) :
    Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice α) v r
    ⦃ (s1 : Slice α) (back : Slice α → Vec α) =>
      s1.val = v.val.slice 0 r.end ∧
      s1.length = r.«end» ∧
      ∀ s', (back s').val = v.val.setSlice! 0 s'.val ⦄ := by
  simp only [Vec.index_mut]
  have := core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec r v.slice h
  simp [pure, Bind.bind]
  apply Aeneas.Std.WP.spec_bind this
  rintro ⟨s1, back⟩ hs
  cases v
  simpa [Vec.val] using hs

-- Vec index/index_mut with RangeFrom

@[step]
theorem Vec.index_RangeFrom_spec {α : Type _} (v : Vec α) (r : core.ops.range.RangeFrom Usize)
    (h : r.start ≤ v.length) :
    Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice α) v r
    ⦃ s1 =>
      s1.val = v.val.drop r.start ∧
      s1.length = v.length - r.start.val ⦄ := by
  simp only [Vec.index]
  have := core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec r v.slice h
  exact this

@[step]
theorem Vec.index_mut_RangeFrom_spec {α : Type _} (v : Vec α) (r : core.ops.range.RangeFrom Usize)
    (h : r.start ≤ v.length) :
    Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice α) v r
    ⦃ (s1 : Slice α) (back : Slice α → Vec α) =>
      s1.val = v.val.drop r.start ∧
      s1.length = v.length - r.start.val ∧
      ∀ s', (back s').val = v.val.setSlice! r.start.val s'.val ⦄ := by
  simp only [Vec.index_mut]
  have := core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec r v.slice h
  simp [pure, Bind.bind]
  apply Aeneas.Std.WP.spec_bind this
  rintro ⟨s1, back⟩ hs
  cases v
  simpa [Vec.val] using hs

-- Vec index/index_mut with Range

@[step]
theorem Vec.index_Range_spec {α : Type _} (v : Vec α) (r : core.ops.range.Range Usize)
    (h0 : r.start ≤ r.end) (h1 : r.end ≤ v.length) :
    Vec.index (core.slice.index.SliceIndexRangeUsizeSlice α) v r
    ⦃ s1 =>
      s1.val = v.val.slice r.start r.end ∧
      s1.length = r.end - r.start ⦄ := by
  simp only [Vec.index]
  have := @core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec α r v.slice h0 h1
  exact this

@[expose] def Vec.setSlice! {α : Type u} (s : Vec α) (i : ℕ) (s' : List α) : Vec α :=
  {slice := Slice.setSlice! s.slice i s'}

@[step]
theorem Vec.index_mut_Range_spec {α : Type _} (v : Vec α) (r : core.ops.range.Range Usize)
    (h0 : r.start ≤ r.end) (h1 : r.end ≤ v.length) :
    Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice α) v r
    ⦃ (s1 : Slice α) (back : Slice α → Vec α) =>
      s1.val = v.val.slice r.start r.end ∧
      s1.length = r.end - r.start ∧
      ∀ s2, back s2 = Vec.setSlice! v r.start.val s2 ⦄ := by
  simp only [Vec.index_mut]
  have := core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec r v.slice h0 h1
  simp [pure, Bind.bind]
  apply Aeneas.Std.WP.spec_bind this
  rintro ⟨s1, back⟩ hs
  cases v
  simpa [Vec.val, Vec.setSlice!] using hs

end alloc.vec

@[expose, rust_fun "alloc::vec::from_elem"]
def alloc.vec.from_elem
  {T : Type _} (cloneInst : core.clone.Clone T)
  (x : T) (n : Usize) : Result (alloc.vec.Vec T) := do
  let l ← List.clone cloneInst.clone (List.replicate n.val x)
  ok (.from l.val (by have := l.property; scalar_tac))

@[step]
theorem alloc.vec.from_elem_spec {T : Type _} (cloneInst : core.clone.Clone T)
  (x : T) (n : Usize) (h : cloneInst.clone x = ok x) :
  alloc.vec.from_elem cloneInst x n ⦃ v =>
  v.val = List.replicate n.val x ∧
  v.length = n.val ⦄ := by
  unfold from_elem
  apply spec_bind (@List.clone_spec _ cloneInst.clone (List.replicate n.val x) (by intros; simp_all))
  intro l hl
  simp [hl]

/-- What `vec![x; n]` expands to. -/
@[expose, rust_fun "alloc::vec::from_elem_global"]
def alloc.vec.from_elem_global
  {T : Type _} (cloneInst : core.clone.Clone T)
  (x : T) (n : Usize) : Result (alloc.vec.Vec T) :=
  alloc.vec.from_elem cloneInst x n

@[step]
theorem alloc.vec.from_elem_global_spec {T : Type _} (cloneInst : core.clone.Clone T)
  (x : T) (n : Usize) (h : cloneInst.clone x = ok x) :
  alloc.vec.from_elem_global cloneInst x n ⦃ v =>
  v.val = List.replicate n.val x ∧
  v.length = n.val ⦄ :=
  alloc.vec.from_elem_spec cloneInst x n h

@[expose, rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::with_capacity" -canFail -lift]
def alloc.vec.Vec.with_capacity (T : Type _) (_ : Usize) : alloc.vec.Vec T := Vec.new T

@[expose, rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::extend_from_slice" (keepParams := [true, false])]
def alloc.vec.Vec.extend_from_slice {T : Type _} (cloneInst : core.clone.Clone T)
  (v : alloc.vec.Vec T) (s : Slice T) : Result (alloc.vec.Vec T) :=
  if h : v.length + s.length ≤ Usize.max then do
    let s' ← List.clone cloneInst.clone s.val
    ok (Vec.from (v.val ++ s'.val) (by
      have hs := s'.property
      simpa [hs] using h))
  else fail .panic

@[expose, rust_fun "alloc::vec::{core::ops::deref::Deref<alloc::vec::Vec<@T>, [@T]>}::deref"
           -canFail -lift (keepParams := [true, false])]
def alloc.vec.Vec.deref {T : Type _} (v : alloc.vec.Vec T) : Slice T :=
  .from v.val v.property

@[expose, reducible, rust_trait_impl "core::ops::deref::Deref<alloc::vec::Vec<@T>, [@T]>" (keepParams := [true, false])]
def core.ops.deref.DerefVec {T : Type _} : core.ops.deref.Deref (alloc.vec.Vec T) (Slice T) := {
  deref := fun v => ok (alloc.vec.Vec.deref v)
}

@[expose, rust_fun "alloc::vec::{core::ops::deref::DerefMut<alloc::vec::Vec<@T>, [@T]>}::deref_mut"
           -canFail (keepParams := [true, false])]
def alloc.vec.Vec.deref_mut {T : Type _} (v :  alloc.vec.Vec T) :
   (Slice T) × (Slice T → alloc.vec.Vec T) :=
   (v.slice, λ s => {slice := s})

@[expose, reducible, rust_trait_impl "core::ops::deref::DerefMut<alloc::vec::Vec<@T>, [@T]>" (keepParams := [true, false])]
def core.ops.deref.DerefMutVec {T : Type _} :
  core.ops.deref.DerefMut (alloc.vec.Vec T) (Slice T):= {
  derefInst := core.ops.deref.DerefVec
  deref_mut v := ok (alloc.vec.Vec.deref_mut v)
}

@[expose, rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::resize" (keepParams := [true,false])]
def alloc.vec.Vec.resize {T : Type _} (cloneInst : core.clone.Clone T)
  (v : alloc.vec.Vec T) (new_len : Usize) (value : T) : Result (alloc.vec.Vec T) := do
  if new_len.val < v.length then
    ok (.from (v.val.resize new_len value) (by scalar_tac))
  else
    let value ← cloneInst.clone value
    ok (.from (v.val.resize new_len value) (by scalar_tac))

@[step]
theorem alloc.vec.Vec.resize_spec {T} (cloneInst : core.clone.Clone T)
  (v : alloc.vec.Vec T) (new_len : Usize) (value : T)
  (hClone : cloneInst.clone value = ok value) :
  alloc.vec.Vec.resize cloneInst v new_len value ⦃ nv =>
    nv.val = v.val.resize new_len value ⦄ := by
  rw [resize]
  split
  . simp
  . simp [*]

@[simp↓, scalar_tac_simps↓, grind =, agrind =]
theorem alloc.vec.Vec.set_getElem!_eq α [Inhabited α] (x : alloc.vec.Vec α) (i : Usize) :
  x.set i x[i]! = x := by
  simp only [getElem!_Usize_eq]
  simp only [set_val_eq, Vec.eq_iff, List.set_getElem!]

@[simp↓, scalar_tac_simps, simp_lists_safe, grind =, agrind =]
theorem alloc.vec.Vec.set_getElem_eq α (x : alloc.vec.Vec α) (i : Usize) (h : i.val < x.length) :
  x.set i x[i] = x := by
  have h' : i.val < x.val.length := by
    simpa using h
  have hself : x.val.set i.val x.val[i.val] = x.val :=
    List.set_getElem_self (as := x.val) (i := i.val) (h := h')
  simp only [Vec.eq_iff, set_val_eq] at hself ⊢
  exact hself

@[simp_lists_safe↓]
theorem alloc.vec.Vec.set_getElem_eq' α (x : alloc.vec.Vec α) (i j : Usize) (h : j.val < x.length) (hEq : i = j) :
  x.set i (x[j]'h) = x := by
  simp only [hEq, h, set_getElem_eq]

@[simp↓, simp_lists_safe↓]
theorem alloc.vec.Vec.getElem_set_eq α (v : alloc.vec.Vec α) (i : Usize) (x : α) (h : i.val < (v.set i x).length) :
  (v.set i x)[i]'h = x := by
  simp only [getElem_Usize_eq, set_val_eq, List.getElem_set_self]

@[simp↓, simp_lists_safe↓]
theorem alloc.vec.Vec.getElem_set_eq' α (v : alloc.vec.Vec α) (i j : Usize) (x : α) (h : j.val < (v.set i x).length)
  (h' : i = j) :
  (v.set i x)[j]'h = x := by
  simp only [getElem_Usize_eq, set_val_eq, List.getElem_set_self, h']

@[simp↓, simp_lists_safe↓]
theorem alloc.vec.Vec.getElem_set_neq α (v : alloc.vec.Vec α) (i j : Usize) (x : α)
  (h : j.val < (v.set i x).length) (h' : i ≠ j) :
  (v.set i x)[j]'h = v[j] := by
  simp only [getElem_Usize_eq, set_val_eq]
  simp_lists

@[expose, rust_fun
  "alloc::vec::{core::convert::From<alloc::vec::Vec<@T>, [@T; @N]>}::from"]
def alloc.vec.FromVecArray.from
  {T : Type _} {N : Std.Usize} (a: Array T N) : Result (alloc.vec.Vec T) :=
  ok (.from a.val (by scalar_tac))

@[expose, reducible, rust_trait_impl
  "core::convert::From<alloc::vec::Vec<@T>, [@T; @N]>"]
def core.convert.FromVecArray (T : Type _) (N : Std.Usize) : core.convert.From
  (alloc.vec.Vec T) (Array T N) := {
  «from» := alloc.vec.FromVecArray.from
}

/- Source: '/rustc/library/alloc/src/vec/mod.rs', lines 3967:4-3967:33 -/
@[expose, rust_fun "alloc::vec::{core::convert::From<Box<[@T]>, alloc::vec::Vec<@T>>}::from" (keepParams := [true,false])]
def alloc.vec.FromBoxSliceVec.from {T : Type _} (v : alloc.vec.Vec T) : Result (Slice T) := ok v.slice

@[step]
theorem alloc.vec.FromBoxSliceVec.from_spec {T : Type _} (v : alloc.vec.Vec T) :
  alloc.vec.FromBoxSliceVec.from v ⦃ s => s.length = v.length ∧ s.val = v.val⦄ := by
  simp [Vec.val, alloc.vec.FromBoxSliceVec.from]

@[expose, reducible, rust_trait_impl "core::convert::From<Box<[@T]>, alloc::vec::Vec<@T>>" (keepParams := [true, false])]
def core.convert.FromBoxSliceVec (T : Type _) :
  core.convert.From (Slice T) (alloc.vec.Vec T) := {
  «from» := alloc.vec.FromBoxSliceVec.from
}

@[simp, scalar_tac_simps, simp_scalar_safe, simp_lists_safe, grind =, agrind =]
theorem alloc.vec.Vec.setSlice!_length {α : Type u} (s : alloc.vec.Vec α) (i : ℕ) (s' : List α) :
  (s.setSlice! i s').length = s.length := by
  simp [Vec.length, Vec.val, Vec.setSlice!, List.length_setSlice!]

@[simp_lists_safe, grind =, agrind =]
theorem alloc.vec.Vec.setSlice!_getElem!_prefix {α} [Inhabited α]
  (s : alloc.vec.Vec α) (s' : List α) (i j : ℕ) (h : j < i) :
  (s.setSlice! i s')[j]! = s[j]! := by
  simp [Vec.getElem!_Nat_eq]
  simp [Vec.val, Vec.setSlice!]
  simp_lists

@[simp_lists_safe, grind =, agrind =]
theorem alloc.vec.Vec.setSlice!_getElem_prefix {α}
  (s : alloc.vec.Vec α) (s' : List α) (i j : ℕ) (h : j < i ∧ j < s.length) :
  (s.setSlice! i s')[j] = s[j] := by
  have hj' : j < (s.setSlice! i s').length := by
    simpa [Vec.setSlice!_length] using h.2
  have h1 : (s.setSlice! i s')[j]? = s[j]? := by
    simp [Vec.getElem?_Nat_eq, Vec.setSlice!]
    simp [Vec.val]
    simp_lists [List.setSlice!_getElem?_prefix]
  simpa [Vec.getElem?_Nat_eq, Vec.getElem_Nat_eq,
    List.getElem?_eq_getElem hj', List.getElem?_eq_getElem h.2] using h1

@[simp_lists_safe, grind =, agrind =]
theorem alloc.vec.Vec.setSlice!_getElem!_middle {α} [Inhabited α]
  (s : alloc.vec.Vec α) (s' : List α) (i j : ℕ) (h : i ≤ j ∧ j - i < s'.length ∧ j < s.length) :
  (s.setSlice! i s')[j]! = s'[j - i]! := by
  simp only [Vec.getElem!_Nat_eq, Vec.setSlice!, Slice.setSlice!]
  simp only [Vec.val, Slice.from_val]
  apply List.getElem!_setSlice!_middle
  assumption

@[simp_lists_safe, grind =, agrind =]
theorem alloc.vec.Vec.setSlice!_getElem_middle {α}
  (s : alloc.vec.Vec α) (s' : List α) (i j : ℕ) (h : i ≤ j ∧ j - i < s'.length ∧ j < s.length) :
  (s.setSlice! i s')[j] = s'[j - i] := by
  have hj' : j < (s.setSlice! i s').length := by
    simpa [Vec.setSlice!_length] using h.2.2
  have hji : j - i < s'.length := h.2.1
  have h1 : (s.setSlice! i s')[j]? = s'[j - i]? := by
    simp [Vec.getElem?_Nat_eq, Vec.setSlice!]
    simp only [Vec.val]
    simp only [Slice.setSlice!]
    simp
    simp [Vec.val] at h
    simp_lists [List.setSlice!_getElem?_middle]
  simpa [Vec.getElem?_Nat_eq, Vec.getElem_Nat_eq,
    List.getElem?_eq_getElem hj', List.getElem?_eq_getElem hji] using h1

theorem alloc.vec.Vec.setSlice!_getElem!_suffix {α} [Inhabited α]
  (s : alloc.vec.Vec α) (s' : List α) (i j : ℕ) (h : i + s'.length ≤ j) :
  (s.setSlice! i s')[j]! = s[j]! := by
  simp [Vec.setSlice!, Vec.getElem!_Nat_eq]
  simp only [Vec.val]
  simp_lists

theorem alloc.vec.Vec.setSlice!_getElem_suffix {α}
  (s : alloc.vec.Vec α) (s' : List α) (i j : ℕ) (h : i + s'.length ≤ j ∧ j < s.length) :
  (s.setSlice! i s')[j] = s[j] := by
  have hj' : j < (s.setSlice! i s').length := by
    simpa [Vec.setSlice!_length] using h.2
  have h1 : (s.setSlice! i s')[j]? = s[j]? := by
    simp [Vec.getElem?_Nat_eq, Vec.setSlice!]
    simp [Vec.val]
    simp_lists [List.setSlice!_getElem?_suffix]
  simpa [Vec.getElem?_Nat_eq, Vec.getElem_Nat_eq,
    List.getElem?_eq_getElem hj', List.getElem?_eq_getElem h.2] using h1

@[expose, rust_fun "alloc::vec::{core::clone::Clone<alloc::vec::Vec<@T>>}::clone"
    (keepParams := [true, false]) (keepTraitClauses := [true, false])]
def alloc.vec.CloneVec.clone {T : Type _} (cloneInst : core.clone.Clone T)
  (v : alloc.vec.Vec T) : Result (alloc.vec.Vec T) := do
  let s ← Slice.clone cloneInst.clone v.slice
  ok {slice := s}

@[expose, reducible, rust_trait_impl "core::clone::Clone<alloc::vec::Vec<@T>>"
    (keepParams := [true, false]) (keepTraitClauses := [true, false])]
def core.clone.CloneallocvecVec {T : Type _} (cloneInst : core.clone.Clone T) :
  core.clone.Clone (alloc.vec.Vec T) := {
  clone := alloc.vec.CloneVec.clone cloneInst
}

@[expose, rust_fun
  "alloc::vec::partial_eq::{core::cmp::PartialEq<alloc::vec::Vec<@T>, alloc::vec::Vec<@U>>}::eq"
  (keepParams := [true, true, false, false])]
def alloc.vec.partial_eq.PartialEqVec.eq
  {T : Type _} {U : Type _} (PartialEqInst : core.cmp.PartialEq T U)
  (v0 : alloc.vec.Vec T) (v1 : alloc.vec.Vec U) : Result Bool :=
  if v0.length = v1.length then
    List.allM (fun (x0, x1) => PartialEqInst.eq x0 x1) (List.zip v0.val v1.val)
  else .ok false

@[expose, rust_fun
  "alloc::vec::partial_eq::{core::cmp::PartialEq<alloc::vec::Vec<@T>, alloc::vec::Vec<@U>>}::ne"
  (keepParams := [true, true, false, false])]
def alloc.vec.partial_eq.PartialEqVec.ne
  {T : Type _} {U : Type _} (PartialEqInst : core.cmp.PartialEq T U)
  (v0 : alloc.vec.Vec T) (v1 : alloc.vec.Vec U) : Result Bool :=
  if v0.length = v1.length then
    List.anyM (fun (x0, x1) => PartialEqInst.ne x0 x1) (List.zip v0.val v1.val)
  else .ok true

@[expose, reducible,
  rust_trait_impl
    "core::cmp::PartialEq<alloc::vec::Vec<@T>, alloc::vec::Vec<@U>>"
    (keepParams := [true, true, false, false])]
def core.cmp.PartialEqVec {T : Type _} {U : Type _}
 (PartialEqInst : core.cmp.PartialEq T U) :
  core.cmp.PartialEq (alloc.vec.Vec T) (alloc.vec.Vec U) := {
  eq := alloc.vec.partial_eq.PartialEqVec.eq PartialEqInst
  ne := alloc.vec.partial_eq.PartialEqVec.ne PartialEqInst
}

@[expose, rust_fun "alloc::vec::{core::fmt::Debug<alloc::vec::Vec<@T>>}::fmt"
  (keepParams := [true, false])]
def alloc.vec.DebugVec.fmt
  {T : Type _} (_DebugInst : core.fmt.Debug T) :
  alloc.vec.Vec T → core.fmt.Formatter →
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter) :=
  -- TODO: more precise model
  -- We should call the fmt function on the elements of the vector
  fun _ fmt => .ok (.Ok (), fmt)

@[expose, reducible,
  rust_trait_impl "core::fmt::Debug<alloc::vec::Vec<@T>>" (keepParams := [true, false])]
def core.fmt.DebugVec {T : Type _} (DebugInst : core.fmt.Debug
  T) : core.fmt.Debug (alloc.vec.Vec T) := {
  fmt := alloc.vec.DebugVec.fmt DebugInst
}

namespace Tests
  example
    (α : Type _)
    (slots : alloc.vec.Vec (List α))
    (n : Usize)
    (_ : ∀ i < slots.length, slots.val[i]! = .nil)
    (Hlen : (↑slots.len : ℕ) + (↑n : ℕ) ≤ Usize.max)
    (_ : 0 < (↑n : ℕ))
    (slots1 : alloc.vec.Vec (List α))
    (hEq : (↑slots1 : List (List α)) = (↑slots : List (List α)) ++ [.nil])
    (n1 : Usize)
    (_ : (↑n : ℕ) = (↑n1 : ℕ) + 1)
    (_ : ∀ i < slots1.length, slots.val[i]! = .nil) :
    (↑slots1.len : ℕ) + (↑n1 : ℕ) ≤ Usize.max
    := by
    scalar_tac

  example
    (α : Type _)
    (capacity : Usize)
    (dividend divisor : Usize)
    (Hfactor : 0 < (↑dividend : ℕ) ∧
    (↑dividend : ℕ) < (↑divisor : ℕ) ∧
      (↑capacity : ℕ) * (↑dividend : ℕ) ≤ Usize.max ∧
        (↑capacity : ℕ) * (↑dividend : ℕ) ≥ (↑divisor : ℕ))
    (slots : alloc.vec.Vec (List α))
    (h2 : (↑slots.len : ℕ) = (↑(alloc.vec.Vec.new (List α)).len : ℕ) + (↑capacity : ℕ)) :
    (↑(↑divisor : ℕ) : ℤ) ≤
    (↑(↑slots : List (List α)).length : ℤ) * (↑(↑dividend : ℕ) : ℤ)
    := by
    grind

  example
    (v : alloc.vec.Vec U32)
    (i : Usize)
    (x : U32)
    (i1 : Usize)
    (h : (↑i : ℕ) < v.val.length)
    (_ : x = v[i]!)
    (_ : (↑i1 : ℕ) = (↑i : ℕ) + 1) :
    (↑i : ℕ) + 1 ≤ v.val.length
    := by
    scalar_tac

  attribute [-simp] List.getElem!_eq_getElem?_getD
  example
    (α : Type _)
    (slots : alloc.vec.Vec (List α))
    (Hslots : ∀ i < slots.length, slots[i]! = [])
    (slots1 : alloc.vec.Vec (List α))
    (_ : (↑slots1 : List (List α)) = (↑slots : List (List α)) ++ [[]])
    (i : ℕ)
    (hi : i < slots.length) :
    (↑slots : List (List α))[i]! = []
    := by
    simp_lists [*]

end Tests

end Std

end Aeneas
