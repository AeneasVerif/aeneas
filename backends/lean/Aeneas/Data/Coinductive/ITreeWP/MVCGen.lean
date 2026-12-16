module
public import Aeneas.Data.Coinductive.ITreeWP.DWP
public import Aeneas.Data.Coinductive.ITreeWP.DWLP
public import Mathlib.Logic.Equiv.Defs
public import Std.Do
public import Std.Tactic.Do

@[expose] public section

namespace Aeneas.Data.Coinductive
open Std.Do

variable {E : Effect} (θ : EffectWP E) [θ.Monotonic] [θ.Conjunctive]

/-- Use the total weakest precondition of a chosen effect interpretation with `mvcgen`. -/
abbrev DWP.mvcgenWPMonad : WPMonad (ITree E) (.arg θ.State .pure) where
  wp m := {
    trans Q s := ⟨DWP θ m (fun a s' => (Q.1 a s').down) s⟩
    conjunctiveRaw _ _ _ := DWP.and_iff
  }
  wp_pure _ := PredTrans.ext fun _ => SPred.bientails.to_eq fun _ => DWP.ret_iff
  wp_bind _ _ := PredTrans.ext fun _ => SPred.bientails.to_eq fun _ => DWP.bind_iff

/-- Use the liberal weakest precondition of a chosen effect interpretation with `mvcgen`.
The state defaults to `θ.State`. An equivalence lets the triple use a state in the result universe. -/
abbrev DWLP.mvcgenWPMonad {σ} (stateEquiv : σ ≃ θ.State := by exact Equiv.refl _) :
    WPMonad (ITree E) (.arg σ .pure) where
  wp m := {
    trans Q s := ⟨DWLP θ m (fun a s' => (Q.1 a (stateEquiv.symm s')).down) (stateEquiv s)⟩
    conjunctiveRaw _ _ _ := DWLP.and_iff
  }
  wp_pure a := PredTrans.ext fun Q => SPred.bientails.to_eq fun s => by
    change DWLP θ (.ret a) _ (stateEquiv s) ↔ (Q.1 a s).down
    simp only [DWLP.ret_iff, Equiv.symm_apply_apply]
  wp_bind m k := PredTrans.ext fun _ => SPred.bientails.to_eq fun s => by
    change DWLP θ (ITree.bind m k) _ (stateEquiv s) ↔ DWLP θ m _ (stateEquiv s)
    simp only [DWLP.bind_iff, PredTrans.apply, Equiv.apply_symm_apply]

end Aeneas.Data.Coinductive
