module
import Aeneas.Data.Coinductive.ITreeWP.Taxonomy
import Aeneas.Data.Coinductive.ITreeWP.MVCGen
import Aeneas.Data.Coinductive.ITreeWP.VCGen
import all Init.Internal.Order.Basic


namespace Aeneas.Data.Coinductive.TotalTests

variable {E : Effect} {θ : EffectWP E}
variable [θ.Monotonic]

/-! # Liberal versus total WPs under wp health conditions -/

/-- Perform `effect` forever, ignoring its answers. -/
def forever (effect : E.I) : ITree E Unit :=
  .vis effect fun _ => forever effect
partial_fixpoint

/-- DWLP accepts a productive infinite program, as long as its effect is safe. -/
theorem forever_partial {effect : E.I} (hSafe : ∀ s, θ.wp effect (fun _ _ => True) s)
    (Q : θ.Post Unit) (s : θ.State) : DWLP θ (forever effect) Q s := by
  refine DWLP.coinduction (fun t _ => t = forever effect) ?_ rfl
  rintro _ s' rfl
  rw [forever, FunctionalWP.vis]
  exact θ.wp_monotonic (fun _ _ _ => forever.eq_1 effect) (hSafe s')

/-- DWP rejects a productive infinite program: since no effect can guarantee
    `False`, a tree that never returns is never totally correct. -/
theorem forever_not_total [θ.ExcludedMiracle] (effect : E.I) (Q : θ.Post Unit) (s : θ.State) :
    ¬ DWP θ (forever effect) Q s := by
  intro hSpec
  refine DWP.induction (P := fun t _ => t = forever effect → False)
    (fun _ _ _ hEq => ?_) (fun _ k s' hWp hEq => ?_) hSpec rfl
  · rw [forever] at hEq
    exact not_vis_ret hEq
  · rw [forever] at hEq
    obtain ⟨rfl, hk⟩ := vis_inj hEq
    obtain rfl := eq_of_heq hk
    exact θ.wp_excludedMiracle _ s' (θ.wp_monotonic (fun _ _ h => h rfl) hWp)

example [θ.Conjunctive] [θ.ExcludedMiracle] {effect : E.I}
    (hSafe : ∀ s, θ.wp effect (fun _ _ => True) s) (Q : θ.Post Unit) (s : θ.State) :
    ¬ DWP θ (forever effect) Q s :=
  dwp_no_loops (forever_partial hSafe (fun _ _ => False) s)

/-- A silent infinite program -/
def silentLoop : ITree E Unit := do
  let _ ← (pure () : ITree E Unit)
  silentLoop
partial_fixpoint

theorem silentLoop_eq_div : (silentLoop : ITree E Unit) = ITree.div := by
  apply ITree.le_div_is_div
  refine silentLoop.fixpoint_induct (fun x => Lean.Order.PartialOrder.rel x ITree.div)
    (fun _ hc h => Lean.Order.csup_le hc h) ?_
  intro x hx
  simpa only [Bind.bind, ITree.pure_eq_ret, itree_ret_bind] using hx

/-- DWP rejects a silent infinite program. -/
example (Q : θ.Post Unit) (s : θ.State) : ¬ DWP θ silentLoop Q s := by
  rw [silentLoop_eq_div]
  exact DWP.div_false

/-- DWLP accepts a silent infinite program. -/
example (Q : θ.Post Unit) (s : θ.State) : DWLP θ silentLoop Q s := by
  rw [silentLoop_eq_div]
  exact DWLP.div

end Aeneas.Data.Coinductive.TotalTests

namespace Aeneas.Data.Coinductive.StateTest


/-! # Instantiate DWP and DWLP with multiple effects -/

inductive StateEffect.Input : Type 1 where
  | get
  | put (value : Nat)
  | fail
  | choose (α : Type)

@[reducible]
def StateEffect.Output : StateEffect.Input → Type 1
  | .get => ULift Nat
  | .put _ => ULift Unit
  | .fail => ULift Unit
  | .choose α => ULift α

@[reducible]
def StateEffect : Effect where
  I := StateEffect.Input
  O := StateEffect.Output

@[reducible]
def effectWP : EffectWP StateEffect where
  State := Nat
  wp effect C state :=
    match effect with
    | .get => C ⟨state⟩ state
    | .put value => C ⟨()⟩ value
    | .fail => False
    | .choose α => Nonempty α ∧ ∀ answer, C ⟨answer⟩ state

instance : EffectWP.Monotonic effectWP where
  wp_monotonic := by
    rintro effect C C' hC state hWp
    cases effect
    · exact hC _ _ hWp
    · exact hC _ _ hWp
    · exact hWp.elim
    · exact ⟨hWp.1, fun answer => hC _ _ (hWp.2 answer)⟩

instance : EffectWP.Conjunctive effectWP where
  wp_conj := by
    rintro effect state Demands ⟨C₀, hC₀⟩ hAll
    cases effect
    · exact fun C hC => hAll C hC
    · exact fun C hC => hAll C hC
    · exact (hAll C₀ hC₀).elim
    · exact ⟨(hAll C₀ hC₀).1, fun answer C hC => (hAll C hC).2 answer⟩

instance : EffectWP.ExcludedMiracle effectWP where
  wp_excludedMiracle := by
    rintro (_ | _ | _ | _) _ h
    · exact h
    · exact h
    · exact h
    · exact h.1.elim h.2

example (m : ITree StateEffect α) : effectWP.Post α → effectWP.Pre :=
  DWP effectWP m

example (m : ITree StateEffect α) : effectWP.Post α → effectWP.Pre :=
  DWLP effectWP m

def spec (m : ITree StateEffect α) (p : effectWP.Post α) (state : Nat) : Prop :=
  DWP effectWP m p state

def dspec (m : ITree StateEffect α) (p : effectWP.Post α) (state : Nat) : Prop :=
  DWLP effectWP m p state

example (Q : effectWP.Post Nat) :
    Lean.Order.admissible fun computation : ITree StateEffect Nat =>
      dspec computation Q 0 :=
  DWLP.admissible effectWP Q 0

def get : ITree StateEffect Nat :=
  .vis .get fun value => .ret value.down

def put (value : Nat) : ITree StateEffect Unit :=
  .vis (.put value) fun result => .ret result.down

def fail : ITree StateEffect Unit :=
  .vis .fail fun result => .ret result.down

def choose (α : Type) : ITree StateEffect α :=
  .vis (.choose α) fun result => .ret result.down

def increment : ITree StateEffect Nat :=
  do
    let value ← get
    let _ ← put (value + 1)
    return value

def failure : ITree StateEffect Unit :=
  do
    let _ ← fail
    return ()

def flip : ITree StateEffect Nat :=
  do
    let answer ← choose Bool
    return if answer then 0 else 1

theorem increment_spec (state : Nat) :
    spec increment (fun value state' => value = state ∧ state' = state + 1)
      state := by
  simp [spec, increment, get, put, Bind.bind]
  apply DWP.vis
  apply DWP.vis
  exact DWP.ret_iff.mpr ⟨rfl, rfl⟩

example (state : Nat) :
    spec increment (fun value state' => value = state ∧ state' = state + 1)
      state :=
  increment_spec state

example (state : Nat) :
    dspec increment (fun value state' => value = state ∧ state' = state + 1)
      state :=
  DWP.toPartial (increment_spec state)

example (state : Nat) :
    spec flip (fun value state' => (value = 0 ∨ value = 1) ∧ state' = state)
      state := by
  simp [spec, flip, choose, Bind.bind]
  apply DWP.vis
  change Nonempty Bool ∧ ∀ answer : Bool,
    DWP effectWP (.ret (if answer then 0 else 1))
      (fun value state' => (value = 0 ∨ value = 1) ∧ state' = state) state
  constructor
  · exact ⟨true⟩
  · intro answer
    apply DWP.ret_iff.mpr
    cases answer
    · simp
    · simp

example (state : Nat) :
    dspec flip (fun value state' => (value = 0 ∨ value = 1) ∧ state' = state)
      state :=
  DWP.toPartial (show
    spec flip (fun value state' => (value = 0 ∨ value = 1) ∧ state' = state)
      state by
    simp [spec, flip, choose, Bind.bind]
    apply DWP.vis
    change Nonempty Bool ∧ ∀ answer : Bool,
      DWP effectWP (.ret (if answer then 0 else 1))
        (fun value state' => (value = 0 ∨ value = 1) ∧ state' = state) state
    constructor
    · exact ⟨true⟩
    · intro answer
      apply DWP.ret_iff.mpr
      cases answer
      · simp
      · simp)

example (state : Nat) (Q : effectWP.Post Unit) :
    ¬ spec failure Q state := by
  intro hSpec
  simp [spec, failure, fail, Bind.bind] at hSpec
  exact hSpec.vis_view

example (state : Nat) (Q : effectWP.Post Unit) :
    ¬ dspec failure Q state := by
  intro hSpec
  simp [dspec, failure, fail, Bind.bind] at hSpec
  exact hSpec.vis_view

open Std.WP
set_option experimental.vcgen true

section Total

local instance : WPMonad (ITree.{u} StateEffect) effectWP.Pre EStack⟨⟩ := DWP.wpMonad effectWP

@[local spec] theorem get_spec (Q : effectWP.Post Nat) :
    ⦃ fun s => Q s s ⦄ get ⦃ Q ⦄ :=
  ⟨fun _ h => DWP.vis (θ := effectWP) ((DWP.ret_iff (θ := effectWP) (Q := Q)).mpr h)⟩

@[local spec] theorem put_spec (n : Nat) (Q : effectWP.Post Unit) :
    ⦃ fun _ => Q () n ⦄ put n ⦃ Q ⦄ :=
  ⟨fun _ h => DWP.vis (θ := effectWP) ((DWP.ret_iff (θ := effectWP) (Q := Q)).mpr h)⟩

@[local spec] theorem choose_spec (α : Type) [Nonempty α] (Q : effectWP.Post α) :
    ⦃ fun s => ∀ a, Q a s ⦄ choose α ⦃ Q ⦄ := by
  refine ⟨fun s h => DWP.vis (θ := effectWP) ?_⟩
  exact ⟨inferInstance, fun a => (DWP.ret_iff (θ := effectWP) (Q := Q)).mpr (h a)⟩

example (s : Nat) : ⦃ fun start => start = s ⦄ flip
    ⦃ fun n stop => (n = 0 ∨ n = 1) ∧ stop = s ⦄ := by
  vcgen [flip] with finish

theorem increment_total (s : Nat) : ⦃ fun start => start = s ⦄ increment
    ⦃ fun n stop => n = s ∧ stop = s + 1 ⦄ := by
  vcgen [increment] with finish

example (s : Nat) : ⦃ fun start => start = s ⦄
    (do
      let n ← increment
      let bit ← flip
      return n + bit)
    ⦃ fun sum stop => (sum = s ∨ sum = s + 1) ∧ stop = s + 1 ⦄ := by
  vcgen [increment, flip] with finish

example : ¬ (⦃ fun _ : Nat => True ⦄ (ITree.div : ITree StateEffect Nat) ⦃ fun _ _ => True ⦄) :=
  fun h => DWP.div_false (h.le_wp 0 trivial)

end Total

section Partial

local instance : WPMonad (ITree.{u} StateEffect) effectWP.Pre EStack⟨⟩ := DWLP.wpMonad effectWP

example (s : Nat) : ⦃ fun start => start = s ⦄ increment
    ⦃ fun n stop => n = s ∧ stop = s + 1 ⦄ := by
  obtain ⟨ht⟩ := increment_total s
  exact ⟨fun start h => DWP.toPartial (ht start h)⟩

@[local spec] theorem div_partial (Q : effectWP.Post α) :
    ⦃ fun _ => True ⦄ (ITree.div : ITree StateEffect α) ⦃ Q ⦄ :=
  ⟨fun _ _ => DWLP.div⟩

example (b : Bool) : ⦃ fun _ : Nat => True ⦄
    (if b then ITree.div else pure 7 : ITree StateEffect Nat)
    ⦃ fun n _ => n = 7 ⦄ := by
  vcgen with finish

end Partial
end Aeneas.Data.Coinductive.StateTest

namespace Aeneas.Data.Coinductive.StateTest.MVCGen

open Std.Do
set_option linter.deprecated.syntax false

section Total

local instance : WPMonad (ITree StateEffect) (.arg Nat .pure) := DWP.mvcgenWPMonad effectWP

@[local spec] theorem get_spec (Q : PostCond Nat (.arg Nat .pure)) :
    ⦃ fun s => Q.1 s s ⦄ get ⦃ Q ⦄ :=
  fun _ h => DWP.vis (θ := effectWP) (DWP.ret_iff.mpr h)

@[local spec] theorem put_spec (n : Nat) (Q : PostCond Unit (.arg Nat .pure)) :
    ⦃ fun _ => Q.1 () n ⦄ put n ⦃ Q ⦄ :=
  fun _ h => DWP.vis (θ := effectWP) (DWP.ret_iff.mpr h)

@[local spec] theorem choose_spec (α : Type) [Nonempty α] (Q : PostCond α (.arg Nat .pure)) :
    ⦃ fun s => ∀ a, Q.1 a s ⦄ choose α ⦃ Q ⦄ :=
  fun _ h => DWP.vis (θ := effectWP) ⟨inferInstance, fun a => DWP.ret_iff.mpr (h a)⟩

example (s : Nat) : ⦃ fun start => ⌜start = s⌝ ⦄ increment
    ⦃ ⇓ n stop => ⌜n = s ∧ stop = s + 1⌝ ⦄ := by
  mvcgen [increment] <;> grind

example (s : Nat) : ⦃ fun start => ⌜start = s⌝ ⦄
    (do
      let n ← increment
      let bit ← flip
      return n + bit)
    ⦃ ⇓ sum stop => ⌜(sum = s ∨ sum = s + 1) ∧ stop = s + 1⌝ ⦄ := by
  mvcgen [increment, flip]
  simp only [WPMonad.wp_pure, PredTrans.apply_Pure_pure]
  grind

end Total

section Partial

local instance : WPMonad (ITree StateEffect) (.arg Nat .pure) := DWLP.mvcgenWPMonad effectWP

@[local spec] theorem div_spec (Q : PostCond α (.arg Nat .pure)) :
    ⦃ ⌜True⌝ ⦄ (ITree.div : ITree StateEffect α) ⦃ Q ⦄ :=
  fun _ _ => DWLP.div

example (b : Bool) : ⦃ ⌜True⌝ ⦄
    (do
      let n ← if b then ITree.div else pure 7
      return n + 1 : ITree StateEffect Nat)
    ⦃ ⇓ n => ⌜n = 8⌝ ⦄ := by
  mvcgen <;> grind

end Partial
end Aeneas.Data.Coinductive.StateTest.MVCGen
