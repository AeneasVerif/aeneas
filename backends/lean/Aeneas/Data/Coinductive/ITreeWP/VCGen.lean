module
public import Aeneas.Data.Coinductive.ITreeWP.Taxonomy
public import Std.WP

@[expose] public section

namespace Aeneas.Data.Coinductive
open Std.WP

variable {E : Effect.{v}}

/-- Use the total weakest precondition of a chosen effect interpretation with `vcgen`. -/
abbrev DWP.wpMonad (θ : EffectWP E) [θ.Monotonic] : WPMonad (ITree.{u} E) θ.Pre EStack⟨⟩ where
  toWP _ := {
    trans m := ⟨fun post _ => DWP θ m post⟩
    trans_monotone _ := fun _ _ _ _ _ hpost _ h => DWP.mono h hpost
  }
  pure_le_wp_pure _ _ _ := fun _ => DWP.ret_iff.mpr
  bind_le_wp_bind _ _ _ _ := fun _ h => DWP.bind h fun _ _ => id

/-- Use the liberal weakest precondition of a chosen effect interpretation with `vcgen`. -/
abbrev DWLP.wpMonad (θ : EffectWP E) [θ.Monotonic] : WPMonad (ITree.{u} E) θ.Pre EStack⟨⟩ where
  toWP _ := {
    trans m := ⟨fun post _ => DWLP θ m post⟩
    trans_monotone _ := fun _ _ _ _ _ hpost _ h => DWLP.mono h hpost
  }
  pure_le_wp_pure _ _ _ := fun _ => DWLP.ret_iff.mpr
  bind_le_wp_bind _ _ _ _ := fun _ h => DWLP.bind h fun _ _ => id

attribute [spec] Effect.trigger

end Aeneas.Data.Coinductive
