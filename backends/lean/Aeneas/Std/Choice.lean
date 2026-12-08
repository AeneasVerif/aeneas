module
public import Lean
public import Aeneas.Data.Coinductive.ITree
public import Aeneas.Data.Coinductive.Effect
@[expose] public section

/-!
# The choice effect

A computation which is not deterministic asks the environment for an element of a type: this
is the *choice* effect, `ChoiceEffect`, and `choose` is the computation which performs it.

`choose` performs no other effect. It is a computation over any set of effects `E` which
contains the choice (`ChoiceEffect -< E`), in particular over `ChoiceEffect` alone:

  `(choose Bool : ITree ChoiceEffect Bool)`

`Result`, the type of the deterministic Rust computations, does not contain it. The
computations which both fail and make choices, like the requests to the random number generator
of the operating system, are in `Aeneas.Std.Random`.
-/

namespace Aeneas.Data.Coinductive

/-- `simp` rewrites `pure` to `ITree.ret` (`ITree.pure_eq_ret`): this is `pure_bind` in its
normal form. -/
@[simp] theorem ITree.ret_bind {E : Effect.{v}} {α β : Type u} (a : α) (k : α → ITree E β) :
    ITree.ret a >>= k = k a := pure_bind a k

end Aeneas.Data.Coinductive

namespace Aeneas.Std

open Aeneas.Data.Coinductive

/-- The choice: ask the environment for an element of `α`. The type must be inhabited: a choice
in an empty type would have no continuation, and would satisfy every specification. -/
inductive ChoiceEffect.Input : Type 1 where
  | choice : (α : Type) → Nonempty α → ChoiceEffect.Input

@[implicit_reducible]
def ChoiceEffect.Output : ChoiceEffect.Input → Type 1
  | .choice α _ => ULift α

@[implicit_reducible]
def ChoiceEffect : Effect.{1} where
  I := ChoiceEffect.Input
  O := ChoiceEffect.Output

/-- Ask the environment for an element of `α`. This is the only effect of `choose`: in
particular it cannot fail.

Nothing is said about how the element is chosen: this is the effect on top of which sources of
non-determinism are modelled (see `Aeneas.Std.Random` for random number generators). -/
def choose {E : Effect.{1}} [ChoiceEffect -< E] (α : Type) [h : Nonempty α] :
    ITree E α :=
  ITree.bind (Effect.trigger ChoiceEffect (ChoiceEffect.Input.choice α h))
    fun (a : ULift α) => ITree.ret a.down

open Lean Meta in
/-- If `ty` is the type of a computation which may make choices, that is `ITree E α` where the
effect `E : Effect.{u}` has the choice effect, return `(E, u, α)`.

We unfold the reducible definitions at the head of `ty` one by one, until we find an `ITree`:
`ITree` is itself reducible, so `whnfR` would unfold it.

This is used to elaborate the `do` blocks of these computations (`Aeneas.Do`) and the notation
of their specifications (`x ⦃ post ⦄`, see `Aeneas.Std.WP`). -/
meta def choiceComputation? (ty : Expr) : MetaM (Option (Expr × Level × Expr)) := do
  let rec unfold (ty : Expr) : Nat → MetaM Expr
    | 0 => pure ty
    | fuel + 1 => do
      let ty := ty.consumeMData
      if ty.isAppOf ``ITree then return ty
      let .const n _ := ty.getAppFn | return ty
      unless ← isReducible n do return ty
      match ← unfoldDefinition? ty with
      | some ty => unfold ty fuel
      | none => pure ty
  match_expr ← unfold (← instantiateMVars ty) 8 with
  | ITree E α =>
    -- `ITree.{v, u} (E : Effect.{u}) (α : Type v)`
    let ty ← unfold (← instantiateMVars ty) 8
    let [_, u] := ty.getAppFn.constLevels! | return none
    -- The effect may be a reducible definition (`abbrev DrawEffect := RustEffect ⊕ₑ ChoiceEffect`):
    -- we unfold it step by step, as above
    let rec hasChoice (E : Expr) : Nat → MetaM Bool
      | 0 => pure false
      | fuel + 1 => do
        let E := E.consumeMData
        if (E.find? (·.isConstOf ``ChoiceEffect)).isSome then return true
        let .const n _ := E.getAppFn | return false
        unless ← isReducible n do return false
        match ← unfoldDefinition? E with
        | some E => hasChoice E fuel
        | none => pure false
    if ← hasChoice E 8 then return some (E, u, α) else return none
  | _ => return none

end Aeneas.Std
