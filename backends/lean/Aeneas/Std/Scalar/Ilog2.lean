module
public import Aeneas.Std.Scalar.Core
public import Aeneas.Std.Scalar.Elab
public section

namespace Aeneas.Std

open Result Error ScalarElab

/-! ## `{u8,u16,…,usize,i8,i16,…,isize}::ilog2`

Rust defines `ilog2` on all primitive integer types
(<https://doc.rust-lang.org/std/primitive.usize.html#method.ilog2>).
It returns the base-2 logarithm rounded down (`Nat.log2`) as a `u32`,
panicking when `self == 0` (unsigned) or `self ≤ 0` (signed). -/

private theorem nat_log2_lt_of_lt_pow {x n : Nat} (hx0 : x ≠ 0) (hx : x < 2 ^ n) : x.log2 < n := by
  by_contra hge
  have h1 : 2 ^ n ≤ 2 ^ x.log2 := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 2 ^ x.log2 ≤ x := Nat.log2_self_le hx0
  omega

private theorem uscalar_numBits_le (ty : UScalarTy) : ty.numBits ≤ 128 := by
  cases ty <;> simp [UScalarTy.numBits]
  rcases System.Platform.numBits_eq with h | h <;> omega

private theorem iscalar_numBits_le (ty : IScalarTy) : ty.numBits ≤ 128 := by
  cases ty <;> simp [IScalarTy.numBits]
  rcases System.Platform.numBits_eq with h | h <;> omega

private theorem iscalar_toNat_lt {ty : IScalarTy} (x : IScalar ty) (hx : 0 < x.val) :
    x.val.toNat < 2 ^ (ty.numBits - 1) := by
  have hmax : x.val < ((2 ^ (ty.numBits - 1) : Nat) : Int) := by
    simpa [Nat.cast_pow] using x.hmax
  omega

/-- Model of `ilog2` for every unsigned width: `Nat.log2 x.val`, panicking on `0`. -/
@[expose] def UScalar.ilog2 {ty : UScalarTy} (x : UScalar ty) : Result U32 :=
  if h : x.val = 0 then fail panic
  else ok (UScalar.ofNatCore (ty := .U32) x.val.log2 (by
    have hlt : x.val.log2 < ty.numBits := nat_log2_lt_of_lt_pow h x.hBounds
    have hle : ty.numBits ≤ 128 := uscalar_numBits_le ty
    simp only [UScalarTy.numBits]
    omega))

/-- Model of `ilog2` for every signed width: `Nat.log2 x.val.toNat`, panicking on `x ≤ 0`. -/
@[expose] def IScalar.ilog2 {ty : IScalarTy} (x : IScalar ty) : Result U32 :=
  if h : x.val ≤ 0 then fail panic
  else ok (UScalar.ofNatCore (ty := .U32) x.val.toNat.log2 (by
    have hpos : 0 < x.val := by omega
    have hne : x.val.toNat ≠ 0 := by omega
    have hlt : x.val.toNat.log2 < ty.numBits - 1 :=
      nat_log2_lt_of_lt_pow hne (iscalar_toNat_lt x hpos)
    have hle : ty.numBits ≤ 128 := iscalar_numBits_le ty
    simp only [UScalarTy.numBits]
    omega))

@[expose, rust_fun "core::num::{u8}::ilog2"]
def core.num.U8.ilog2 (x : U8) : Result U32 := UScalar.ilog2 x

@[expose, rust_fun "core::num::{u16}::ilog2"]
def core.num.U16.ilog2 (x : U16) : Result U32 := UScalar.ilog2 x

@[expose, rust_fun "core::num::{u32}::ilog2"]
def core.num.U32.ilog2 (x : U32) : Result U32 := UScalar.ilog2 x

@[expose, rust_fun "core::num::{u64}::ilog2"]
def core.num.U64.ilog2 (x : U64) : Result U32 := UScalar.ilog2 x

@[expose, rust_fun "core::num::{u128}::ilog2"]
def core.num.U128.ilog2 (x : U128) : Result U32 := UScalar.ilog2 x

@[expose, rust_fun "core::num::{usize}::ilog2"]
def core.num.Usize.ilog2 (x : Usize) : Result U32 := UScalar.ilog2 x

@[expose, rust_fun "core::num::{i8}::ilog2"]
def core.num.I8.ilog2 (x : I8) : Result U32 := IScalar.ilog2 x

@[expose, rust_fun "core::num::{i16}::ilog2"]
def core.num.I16.ilog2 (x : I16) : Result U32 := IScalar.ilog2 x

@[expose, rust_fun "core::num::{i32}::ilog2"]
def core.num.I32.ilog2 (x : I32) : Result U32 := IScalar.ilog2 x

@[expose, rust_fun "core::num::{i64}::ilog2"]
def core.num.I64.ilog2 (x : I64) : Result U32 := IScalar.ilog2 x

@[expose, rust_fun "core::num::{i128}::ilog2"]
def core.num.I128.ilog2 (x : I128) : Result U32 := IScalar.ilog2 x

@[expose, rust_fun "core::num::{isize}::ilog2"]
def core.num.Isize.ilog2 (x : Isize) : Result U32 := IScalar.ilog2 x

/-- Unsigned `ilog2` panics on `0`. -/
theorem UScalar.ilog2_zero {ty : UScalarTy} (x : UScalar ty) (hx : x.val = 0) :
    UScalar.ilog2 x = fail panic := by
  simp [UScalar.ilog2, hx]

/-- Signed `ilog2` panics when `x ≤ 0`. -/
theorem IScalar.ilog2_nonpos {ty : IScalarTy} (x : IScalar ty) (hx : x.val ≤ 0) :
    IScalar.ilog2 x = fail panic := by
  simp [IScalar.ilog2, hx]

/-- Spec theorem for unsigned `ilog2`: returns `Nat.log2 x.val` (strictly less than `ty.numBits`). -/
theorem UScalar.ilog2.spec {ty : UScalarTy} (x : UScalar ty) (hx : x.val ≠ 0) :
    UScalar.ilog2 x ⦃ (z : U32) => z.val = x.val.log2 ∧ z.val < ty.numBits ⦄ := by
  simp only [UScalar.ilog2, hx, ↓reduceDIte, WP.spec_ok, UScalar.ofNatCore_val_eq, true_and]
  exact nat_log2_lt_of_lt_pow hx x.hBounds

/-- Alternative specification of unsigned `ilog2`: `2 ^ z.val ≤ x.val < 2 ^ (z.val + 1)`. -/
theorem UScalar.ilog2.spec_bounds {ty : UScalarTy} (x : UScalar ty) (hx : x.val ≠ 0) :
    UScalar.ilog2 x ⦃ (z : U32) => 2 ^ z.val ≤ x.val ∧ x.val < 2 ^ (z.val + 1) ⦄ := by
  simp only [UScalar.ilog2, hx, ↓reduceDIte, WP.spec_ok, UScalar.ofNatCore_val_eq]
  exact ⟨Nat.log2_self_le hx, Nat.lt_log2_self⟩

/-- Spec theorem for signed `ilog2`: returns `Nat.log2 x.val.toNat` (strictly less than `ty.numBits - 1`). -/
theorem IScalar.ilog2.spec {ty : IScalarTy} (x : IScalar ty) (hx : 0 < x.val) :
    IScalar.ilog2 x ⦃ (z : U32) => z.val = x.val.toNat.log2 ∧ z.val < ty.numBits - 1 ⦄ := by
  have hle : ¬ x.val ≤ 0 := by omega
  have hne : x.val.toNat ≠ 0 := by omega
  simp only [IScalar.ilog2, hle, ↓reduceDIte, WP.spec_ok, UScalar.ofNatCore_val_eq, true_and]
  exact nat_log2_lt_of_lt_pow hne (iscalar_toNat_lt x hx)

/-- Alternative specification of signed `ilog2`: `2 ^ z.val ≤ x.val.toNat < 2 ^ (z.val + 1)`. -/
theorem IScalar.ilog2.spec_bounds {ty : IScalarTy} (x : IScalar ty) (hx : 0 < x.val) :
    IScalar.ilog2 x ⦃ (z : U32) =>
      2 ^ z.val ≤ x.val.toNat ∧ x.val.toNat < 2 ^ (z.val + 1) ⦄ := by
  have hle : ¬ x.val ≤ 0 := by omega
  have hne : x.val.toNat ≠ 0 := by omega
  simp only [IScalar.ilog2, hle, ↓reduceDIte, WP.spec_ok, UScalar.ofNatCore_val_eq]
  exact ⟨Nat.log2_self_le hne, Nat.lt_log2_self⟩

uscalar
/-- `core::num::{u8,…,usize}::ilog2`: floor base-2 logarithm for `x ≠ 0`. -/
@[step]
theorem core.num.«%S».ilog2.spec (x : «%S») (hx : x.val ≠ 0) :
    core.num.«%S».ilog2 x ⦃ (z : U32) => z.val = x.val.log2 ∧ z.val < UScalarTy.«%S».numBits ⦄ :=
  UScalar.ilog2.spec x hx

uscalar
/-- `core::num::{u8,…,usize}::ilog2`: unique `z` with `2 ^ z ≤ x < 2 ^ (z + 1)`, for `x ≠ 0`. -/
theorem core.num.«%S».ilog2.spec_bounds (x : «%S») (hx : x.val ≠ 0) :
    core.num.«%S».ilog2 x ⦃ (z : U32) => 2 ^ z.val ≤ x.val ∧ x.val < 2 ^ (z.val + 1) ⦄ :=
  UScalar.ilog2.spec_bounds x hx

iscalar
/-- `core::num::{i8,…,isize}::ilog2`: floor base-2 logarithm for `0 < x`. -/
@[step]
theorem core.num.«%S».ilog2.spec (x : «%S») (hx : 0 < x.val) :
    core.num.«%S».ilog2 x ⦃ (z : U32) =>
      z.val = x.val.toNat.log2 ∧ z.val < IScalarTy.«%S».numBits - 1 ⦄ :=
  IScalar.ilog2.spec x hx

iscalar
/-- `core::num::{i8,…,isize}::ilog2`: unique `z` with `2 ^ z ≤ x.toNat < 2 ^ (z + 1)`, for `0 < x`. -/
theorem core.num.«%S».ilog2.spec_bounds (x : «%S») (hx : 0 < x.val) :
    core.num.«%S».ilog2 x ⦃ (z : U32) =>
      2 ^ z.val ≤ x.val.toNat ∧ x.val.toNat < 2 ^ (z.val + 1) ⦄ :=
  IScalar.ilog2.spec_bounds x hx

end Aeneas.Std
