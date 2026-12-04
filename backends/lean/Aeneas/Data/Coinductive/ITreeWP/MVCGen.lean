module
public import Aeneas.Data.Coinductive.ITreeWP.DWP
public import Aeneas.Data.Coinductive.ITreeWP.DWLP
public import Std.Do
public import Std.Tactic.Do

@[expose] public section

namespace Aeneas.Data.Coinductive
open Std.Do

variable {E : Effect.{v}} (θ : EffectWP.{u, v} E) [θ.Monotonic] [θ.Conjunctive]

/-- Use the total weakest precondition of a chosen effect interpretation with `mvcgen`. -/
abbrev DWP.mvcgenWPMonad : WPMonad (ITree.{u} E) (.arg θ.State .pure) where
  wp m := {
    trans Q s := ⟨DWP θ m (fun a s' => (Q.1 a s').down) s⟩
    conjunctiveRaw _ _ _ := DWP.and_iff
  }
  wp_pure _ := PredTrans.ext fun _ => SPred.bientails.to_eq fun _ => DWP.ret_iff
  wp_bind _ _ := PredTrans.ext fun _ => SPred.bientails.to_eq fun _ => DWP.bind_iff

/-- Use the liberal weakest precondition of a chosen effect interpretation with `mvcgen`. -/
abbrev DWLP.mvcgenWPMonad : WPMonad (ITree.{u} E) (.arg θ.State .pure) where
  wp m := {
    trans Q s := ⟨DWLP θ m (fun a s' => (Q.1 a s').down) s⟩
    conjunctiveRaw _ _ _ := DWLP.and_iff
  }
  wp_pure _ := PredTrans.ext fun _ => SPred.bientails.to_eq fun _ => DWLP.ret_iff
  wp_bind _ _ := PredTrans.ext fun _ => SPred.bientails.to_eq fun _ => DWLP.bind_iff

end Aeneas.Data.Coinductive
