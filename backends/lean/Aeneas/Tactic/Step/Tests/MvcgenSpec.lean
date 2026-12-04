module
import Aeneas.Std.Scalar
import Aeneas.Std.Array
import Aeneas.Tactic.Step

open Aeneas Aeneas.Std Result Std.Do
/- TODO: `mvcgen` is deprecated in favor of `vcgen`, but `vcgen` cannot determine the program
   type of these goals yet (Lean v4.36.0-rc2). -/
set_option linter.deprecated.syntax false

/-!
# Tests: mvcgen spec generation from @[step]

For every @[step] theorem, the attribute handler also generates an `mvcgen` spec.
-/

example {x y : U8} (hmax : x.val + y.val ≤ U8.max) :
    ⦃ ⌜ True ⌝ ⦄ (x + y) ⦃ ⇓ z => ⌜ z.val = x.val + y.val ⌝ ⦄ := by
  mvcgen; scalar_tac

example {x y : U8} :
    ⦃ ⌜ True ⌝ ⦄
      (do
        if x < 10#u8
        then x * 2#u8
        else pure y)
    ⦃ ⇓ z => ⌜ z.val ≠ y → z.val < 20 ⌝ ⦄ := by
  mvcgen <;> scalar_tac

example (arr : Array U8 25#usize) (i : Usize) (a : U8) (hi : i < arr.length) :
    ⦃ ⌜ True ⌝ ⦄
      Array.update arr i a
    ⦃ ⇓ r => ⌜ r.get? i = some a ⌝ ⦄ := by
  mvcgen <;> grind

private def maybeDiv (b : Bool) (x : U8) : Result U8 := if b then .div else .ok x

@[local step] private theorem maybeDiv_spec (b : Bool) (x : U8) :
    maybeDiv b x ⦃ r => r = x ⦄div := by
  cases b <;> simp [maybeDiv]

example {α : Type u} (a : α) (b : Bool) :
    ⦃ ⌜True⌝ ⦄ (Aeneas.Std.bind (if b then div else ok a) ok) ⦃ ⇓ r => ⌜r = a⌝ ⦄ := by
  mvcgen

unseal Result in
example {α : Type u} (e : Error) : ¬ (⦃ ⌜True⌝ ⦄ (fail e : Result α) ⦃ ⇓ _ => ⌜True⌝ ⦄) :=
  fun h => Data.Coinductive.DWLP.vis_view (θ := Aeneas.Std.WP.effectWP.{u}) (h .unit trivial)

-- Compose a total scalar spec with a partial spec that may diverge.
example (b : Bool) {x y : U8} (hmax : x.val + y.val ≤ U8.max) :
    ⦃ ⌜True⌝ ⦄ (do let z ← x + y; maybeDiv b z)
    ⦃ ⇓ r => ⌜r.val = x.val + y.val⌝ ⦄ := by
  mvcgen <;> scalar_tac
