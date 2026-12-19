module
public import Aeneas
public import AssertKnownCondition.AssertKnownCondition
meta import AssertKnownCondition.AssertKnownCondition
public section

open Aeneas Aeneas.Std Result

/-! The assertions which fail are translated to panics. -/

namespace assert_known_condition

def fails {α : Type} (r : Result α) : Bool :=
  match r.match with
  | .vis (.fail _) _ => true
  | _ => false

#guard fails literal_false
#guard fails (literal_false_if true)
#guard (literal_false_if false).reducesTo 3#u32
#guard fails (always_false true)
#guard fails (always_false false)
#guard fails (false_after_write 0#u32 true)
#guard (false_after_write 0#u32 false).reducesTo 1#u32
#guard fails (loop_false 1#u32)
#guard fails matches_ref_literal_wrong
#guard fails (check_fields (.Err 0#u8))
#guard fails (check_fields (.Ok { x := 8#u32, n := 1#u32 }))
#guard (check_fields (.Ok { x := 7#u32, n := 1#u32 })).reducesTo ()

end assert_known_condition
