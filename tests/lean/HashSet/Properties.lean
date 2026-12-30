module
public import Aeneas
public import HashSet.HashSet
public section

open Aeneas Aeneas.Std

namespace hash_set

theorem is_empty_spec
    (s : std.collections.hash.set.HashSet I32 std.hash.random.RandomState alloc.alloc.Global) :
    is_empty s ⦃ b => b = s.entries.isEmpty ⦄ := by
  unfold is_empty
  step*

theorem new_is_empty_spec : new_is_empty ⦃ b => b = true ⦄ := by
  unfold new_is_empty is_empty
  step*
  simp_all

end hash_set
