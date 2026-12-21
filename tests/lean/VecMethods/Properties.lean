module
public import Aeneas
public import VecMethods.VecMethods
public section

open Aeneas Aeneas.Std Result

/-! Proofs for `Vec::is_empty` examples. -/

namespace vec_methods

/-- A new vector is empty… -/
theorem new_is_empty_spec : new_is_empty ⦃ b => b = true ⦄ := by
  unfold new_is_empty
  step*

/-- …and is not empty after a `push`. -/
theorem pushed_is_empty_spec : pushed_is_empty ⦃ b => b = false ⦄ := by
  unfold pushed_is_empty
  step*

/-- `is_empty` guarding an index: its spec gives the bound needed to index the vector. -/
theorem first_or_spec (v : alloc.vec.Vec Std.U32) (d : Std.U32) :
    first_or v d ⦃ x => x = if v.length = 0 then d else v.val[0]! ⦄ := by
  unfold first_or
  step*
  grind

/-! Proofs for `Vec::pop` examples. -/

/-- `pop` returns the last element, and removes it from the vector. -/
theorem pop_example_spec :
    pop_example ⦃ last vec => last = some 3#i32 ∧ vec.val = [1#i32, 2#i32] ⦄ := by
  unfold pop_example
  step*
  grind

/-- `pop` returns `none` on an empty vector, and the vector stays empty. -/
theorem pop_empty_spec : pop_empty ⦃ last vec => last = none ∧ vec.val = [] ⦄ := by
  unfold pop_empty
  step*
  grind

/-- `pop` then `push`: the spec of `pop` gives the bound which `push` needs, and the vector does
    not change. -/
theorem pop_push_spec (v : alloc.vec.Vec Std.U32) : pop_push v ⦃ v' => v' = v ⦄ := by
  unfold pop_push
  step*
  grind

/-- The loop of `pop_all`: each iteration moves the last element of `v` to the end of `out`. -/
@[step]
theorem pop_all_loop_spec (v out : alloc.vec.Vec Std.U32)
    (h : out.length + v.length ≤ Usize.max) :
    pop_all_loop v out ⦃ out' v' => out'.val = out.val ++ v.val.reverse ∧ v'.val = [] ⦄ := by
  unfold pop_all_loop
  apply loop.spec_decr_nat (measure := fun p => p.1.length)
    (inv := fun p => p.2.length + p.1.length ≤ Usize.max ∧
      p.2.val ++ p.1.val.reverse = out.val ++ v.val.reverse)
  · rintro ⟨v1, out1⟩ ⟨hlen, hinv⟩
    simp only [pop_all_loop.body]
    step*
    · grind
    · agrind
    · grind
  · simp [h]

/-- `pop` in a loop returns the elements of `v`, last to first, and leaves `v` empty. -/
theorem pop_all_spec (v : alloc.vec.Vec Std.U32) :
    pop_all v ⦃ out v' => out.val = v.val.reverse ∧ v'.val = [] ⦄ := by
  unfold pop_all
  step*

end vec_methods
