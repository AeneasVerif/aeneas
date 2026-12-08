import RandomDraws.Funs

/-! # Functions which draw random bytes

The models of these functions make choices: they are not `Result`s but interaction trees which
also have the choice effect (see `Aeneas.Std.Random`). This file checks the types of the
generated definitions, and proves some properties of them. -/

namespace random_draws

open Aeneas Aeneas.Std Result ControlFlow

/-! ## Two identical calls which draw are two draws -/

/-- The two bytes are two choices: every pair of outcomes of `byte` is an outcome of `two`.
(If the two calls were merged, the two bytes would be equal.) This is a statement about the
possible outcomes: it says nothing about probabilities. -/
theorem two_outcome (x y : U8) (hx : byte ⇓ x) (hy : byte ⇓ y) : two ⇓ (x, y) := by
  simp only [two, Choice.outcome_bind, Choice.outcome_pure]
  exact ⟨x, hx, y, hy, rfl⟩

theorem two_outcome_iff (x y : U8) : two ⇓ (x, y) ↔ byte ⇓ x ∧ byte ⇓ y := by
  simp only [two, Choice.outcome_bind, Choice.outcome_pure, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, hb, rfl, rfl⟩
    exact ⟨ha, hb⟩
  · rintro ⟨hx, hy⟩
    exact ⟨x, hx, y, hy, rfl, rfl⟩

/-- Every byte is a possible outcome of `byte`: the operating system may answer, with any
byte. -/
theorem byte_outcome (x : U8) : byte ⇓ x := by
  simp only [byte, Choice.outcome_bind, rand_core.TryRngCore.unwrap_err.default,
    Choice.outcome_toChoice]
  refine ⟨(), trivial, _, rfl, ?_⟩
  simp only [Array.to_slice_mut, Std.uncurry_apply_pair, Choice.outcome_bind]
  refine ⟨((), Slice.from [x] (by scalar_tac)), ?_, ?_⟩
  · apply rand_core.UnwrapErr.fill_bytes_outcome
    -- The method of the instance is the model of `OsRng`
    dsimp only
    refine rand_core.os.OsRng.try_fill_bytes_outcome () _ _ ?_
    simp [Slice.length, Array.to_slice]
  · simp [Array.from_slice, Array.index_usize]

/-- `two` may return two different bytes, without any hypothesis on `byte` (`two_outcome`
would also hold if `byte` always panicked). If the two calls were merged, this would not
hold. -/
example : two ⇓ (0#u8, 1#u8) := two_outcome _ _ (byte_outcome _) (byte_outcome _)

/-- Two identical calls which do not draw return the same value (and are merged). -/
theorem two_det_spec (x : U32) (h : x.val < U32.max) : two_det x ⦃ a b => a = b ⦄ := by
  unfold two_det incr
  step*

/-! ## The types: a function is a `Result` if and only if it does not draw -/

/- We check the types as they are printed: an `example` with the expected type would also
   accept a `Result` where we expect the choice effect, as a `Result` is lifted. -/

/-- info: random_draws.byte : ITree (RustEffect ⊕ₑ ChoiceEffect) U8 -/
#guard_msgs in #check byte

/-- info: random_draws.two : ITree (RustEffect ⊕ₑ ChoiceEffect) (U8 × U8) -/
#guard_msgs in #check two

/-- info: random_draws.two_words_try : ITree (RustEffect ⊕ₑ ChoiceEffect) (U32 × U32) -/
#guard_msgs in #check two_words_try

/-- info: random_draws.two_det (x : U32) : Result (U32 × U32) -/
#guard_msgs in #check two_det

/-- info: random_draws.use_os : ITree (RustEffect ⊕ₑ ChoiceEffect) U8 -/
#guard_msgs in #check use_os

/-- info: random_draws.use_fixed : Result U8 -/
#guard_msgs in #check use_fixed

/--
info: @ByteSource.byte : {Self : Type u_1} → ByteSource Self → Self → ITree (RustEffect ⊕ₑ ChoiceEffect) (U8 × Self)
-/
#guard_msgs in #check @ByteSource.byte

/-- info: @ByteSource.zero : {Self : Type u_1} → ByteSource Self → Self → Result U8 -/
#guard_msgs in #check @ByteSource.zero

/--
info: @use_source : {S : Type u_1} → ByteSource S → S → ITree (RustEffect ⊕ₑ ChoiceEffect) (U8 × S)
-/
#guard_msgs in #check @use_source

/--
info: @draw_my : {S : Type u_1} → MyRng S → S → ITree (RustEffect ⊕ₑ ChoiceEffect) (U32 × S)
-/
#guard_msgs in #check @draw_my

/--
info: @xor_draws : {R : Type u_1} → rand_core.RngCore R → R → U32 → ITree (RustEffect ⊕ₑ ChoiceEffect) (U32 × R)
-/
#guard_msgs in #check @xor_draws


example : ITree (RustEffect ⊕ₑ ChoiceEffect) U8 := byte
example : ITree (RustEffect ⊕ₑ ChoiceEffect) (U32 × U32) := two_words_try
example (x : U32) : Result (U32 × U32) := two_det x
example : ITree (RustEffect ⊕ₑ ChoiceEffect) U8 := use_os
example : Result U8 := use_fixed

/- The method `byte` of the trait draws in one of the instances: its type has the choice
effect. The method `zero` does not. -/
example {S : Type} (inst : ByteSource S) (s : S) :
    ITree (RustEffect ⊕ₑ ChoiceEffect) (U8 × S) := inst.byte s
example {S : Type} (inst : ByteSource S) (s : S) : Result U8 := inst.zero s
example {S : Type} (inst : ByteSource S) (s : S) :
    ITree (RustEffect ⊕ₑ ChoiceEffect) (U8 × S) := use_source inst s

/- The implementation for `Fixed` does not draw: it is lifted in the instance. -/
example (s : Fixed) : Result (U8 × Fixed) := Fixed.Insts.Random_drawsByteSource.byte s

theorem Fixed.byte_eq (s : Fixed) :
    ByteSource.byte Fixed.Insts.Random_drawsByteSource s = pure (s, s) := by
  simp [Fixed.Insts.Random_drawsByteSource.byte]

/- A default method which draws, and a function which calls it -/
example {S : Type} (inst : MyRng S) (s : S) :
    ITree (RustEffect ⊕ₑ ChoiceEffect) (U32 × S) := draw_my inst s

/-! ## Loops whose body draws -/

/-- If the generator does not fail, `xor_draws` does not fail and terminates, whatever the
generator draws. -/
theorem xor_draws_spec {R : Type} (inst : rand_core.RngCore R)
    (h : ∀ r, inst.next_u32 r ⦃ _ => True ⦄) (rng : R) (n : U32) :
    xor_draws inst rng n ⦃ _ => True ⦄ := by
  unfold xor_draws xor_draws_loop
  apply Choice.loop.spec_decr_nat (fun (_, _, i) => n.val - i.val)
    (fun (_, _, i) => i.val ≤ n.val)
  · rintro ⟨rng, acc, i⟩ hi
    simp only [xor_draws_loop.body]
    split
    · refine Choice.spec_bind (h rng) fun ⟨i1, rng1⟩ _ => ?_
      simp only [Std.uncurry_apply_pair]
      step as ⟨acc1⟩
      step as ⟨i2, hi2⟩
      step*
    · step*
  · scalar_tac

/-- `count_zeros` returns at most `n`, whatever the generator draws. -/
theorem count_zeros_spec {R : Type} (inst : rand_core.RngCore R)
    (h : ∀ r, inst.next_u32 r ⦃ _ => True ⦄) (rng : R) (n : U32) :
    count_zeros inst rng n ⦃ c _ => c.val ≤ n.val ⦄ := by
  unfold count_zeros count_zeros_loop
  apply Choice.loop.spec_decr_nat (fun (_, _, i) => n.val - i.val)
    (fun (_, c, i) => c.val ≤ i.val ∧ i.val ≤ n.val)
  · rintro ⟨rng, c, i⟩ ⟨hc, hi⟩
    simp only [count_zeros_loop.body]
    split
    · refine Choice.spec_bind (h rng) fun ⟨i1, rng1⟩ _ => ?_
      simp only [Std.uncurry_apply_pair]
      split
      · step as ⟨c1, hc1⟩
        step as ⟨i2, hi2⟩
        step*
      · simp only [Result.toChoice_ok, Choice.pure_bind]
        step as ⟨i2, hi2⟩
        step*
    · step*
  · scalar_tac

/-- Partial correctness needs no measure: an invariant is enough. -/
theorem count_zeros_dspec {R : Type} (inst : rand_core.RngCore R)
    (h : ∀ r, inst.next_u32 r ⦃ _ => True ⦄div) (rng : R) (n : U32) :
    count_zeros inst rng n ⦃ c _ => c.val ≤ n.val ⦄div := by
  unfold count_zeros count_zeros_loop
  apply Choice.loop.dspec (fun (_, c, i) => c.val ≤ i.val ∧ i.val ≤ n.val)
  · rintro ⟨rng, c, i⟩ ⟨hc, hi⟩
    simp only [count_zeros_loop.body]
    split
    · refine Choice.dspec_bind (h rng) fun ⟨i1, rng1⟩ _ => ?_
      simp only [Std.uncurry_apply_pair]
      split
      · step as ⟨c1, hc1⟩
        step as ⟨i2, hi2⟩
        step*
      · simp only [Result.toChoice_ok, Choice.pure_bind]
        step as ⟨i2, hi2⟩
        step*
    · step*
  · scalar_tac

/-! ## A request for zero bytes does not fail -/

/-- `OsRng.unwrap_err().fill_bytes(&mut [])` does not panic: the operating system is not asked
for zero bytes, so the model makes no choice. -/
example (dst : Slice U8) (h : dst.length = 0) :
    rand_core.UnwrapErr.fill_bytes rand_core.os.OsRng.Insts.Rand_coreTryRngCoreOsError () dst
      ⦃ _ d => d = dst ⦄ := by
  simp [rand_core.UnwrapErr.fill_bytes, rand_core.os.OsRng.try_fill_bytes, h]

end random_draws
