module

public import Std

/-! Symbolic bytes distinguish numerical observation from provenance-preserving storage.
Descriptors specify admissible writes separately from readable representations. -/

@[expose] public section

namespace Aeneas.Memory

universe u

abbrev Alignment := { n : Nat // ∃ k : Nat, n = 2 ^ k }
abbrev Address := UInt64

/-- Size includes trailing padding, so it is also the array stride.
Locating a place does not require a codec for its contents. -/
structure Layout where
  size : Nat
  align : Alignment
  aligned : align.val ∣ size

def Layout.array (elem : Layout) (count : Nat) : Layout where
  size := count * elem.size
  align := elem.align
  aligned := Nat.dvd_mul_left_of_dvd elem.aligned count

/-- `none` never selects storage, even if an allocation later appears at this address.
Structural equality includes provenance; Rust thin-pointer equality is `addrEq`. -/
structure Ptr where
  provenance : Option Nat
  address : Address
deriving BEq, DecidableEq, Inhabited

def Ptr.withoutProvenance (address : Address) : Ptr := ⟨none, address⟩

def Ptr.null := Ptr.withoutProvenance 0

def Ptr.addrEq (p q : Ptr) : Bool := p.address == q.address

/-- Change the address, never the provenance. No access is performed. -/
def Ptr.withAddr (p : Ptr) (address : Address) : Ptr := { p with address }

def Ptr.wrappingOffset (p : Ptr) (bytes : Int) : Ptr :=
  p.withAddr (p.address + UInt64.ofInt bytes)

/- The model uses eight little-endian lanes for thin pointers. -/
abbrev pointerWidth : Nat := 8

inductive Byte where
  | uninit
  | data (value : UInt8)
  | pointer (value : Ptr) (lane : Fin pointerWidth)
deriving Inhabited, BEq, DecidableEq

def Byte.numeric : Byte → Option UInt8
  | .uninit => none
  | .data value => some value
  | .pointer p lane => some (UInt8.ofNat (p.address.toNat / 2 ^ (8 * lane.val)))

inductive Cell where
  | shared (depth : Nat) (value : Byte)
  | borrowed
deriving Inhabited, BEq, DecidableEq

@[simp] def Cell.depth : Cell → Option Nat
  | .shared depth _ => some depth
  | .borrowed => none

def Cell.read : Cell → Option Byte
  | .shared _ value => some value
  | .borrowed => none

/-- A byte update must use the permissions of the selected view. -/
inductive Change where
  | write (value : Byte)
  | borrow
  | endBorrow (value : Byte)
  | share
  | endShare

def Cell.apply : Cell → Change → Option Cell
  | .shared 0 _, .write v => some (.shared 0 v)
  | .shared 0 _, .borrow => some .borrowed
  | .borrowed, .endBorrow v => some (.shared 0 v)
  | .shared n v, .share => some (.shared (n + 1) v)
  | .shared (n + 1) v, .endShare => some (.shared n v)
  | _, _ => none

/-- Borrowed cells contribute no raw permission, but may carry implicit safe loans.
Uninitialized bytes are exact payloads, not compatibility wildcards. -/
def Cell.compatible : Cell → Cell → Bool
  | .borrowed, _ | _, .borrowed => true
  | .shared n x, .shared m y => n > 0 && m > 0 && decide (x = y)

/-- `decode` decides which bytes must be initialized, and may ignore padding or
observe pointer lanes numerically. `encode` must not invent provenance.
Both fields are calibrated to the represented Rust type. -/
structure Repr (ty : Type u) extends Layout where
  decode : Vector Byte size → Option ty
  encode : ty → Vector Byte size → Prop
  /- Every value can be encoded in size bytes. -/
  encode_complete : ∀ value, ∃ bytes, encode value bytes
  /- Every encoding of a value decodes correctly -/
  encode_decode : ∀ value bytes,
    encode value bytes → decode bytes = some value
  /- Filling ignored bytes cannot change a decoded value. Lossless snapshots
     of partially initialized storage use `List Byte` instead of `Repr`. -/
  decode_mono : ∀ bytes bytes' value, decode bytes = some value →
    (∀ i : Fin size, bytes[i.val] ≠ .uninit → bytes'[i.val] = bytes[i.val]) →
    decode bytes' = some value

namespace Repr

variable {ty : Type u}

/-- Decode a snapshot only if it covers exactly one value. -/
def decodeList (repr : Repr ty) (data : List Byte) : Option ty :=
  if h : data.length = repr.size then
    repr.decode ⟨data.toArray, by simp [h]⟩
  else none

/-- Pointer payloads are derived from admissible representations, not stored
as a second description of the value. This does not grant pointee access. -/
def Carries (repr : Repr ty) (value : ty) (p : Ptr) : Prop :=
  ∃ bytes : Vector Byte repr.size, repr.encode value bytes ∧
    ∃ i : Fin repr.size, ∃ lane, bytes[i.val] = .pointer p lane

theorem decode_set_uninit (repr : Repr ty) (bytes : Vector Byte repr.size)
    (value : ty) (i : Fin repr.size) (replacement : Byte)
    (decoded : repr.decode bytes = some value) (uninit : bytes[i.val] = .uninit) :
    repr.decode (bytes.set i.val replacement i.isLt) = some value := by
  apply repr.decode_mono bytes _ value decoded
  intro j initialized
  have different : i.val ≠ j.val := by
    intro he
    have same : i = j := Fin.ext he
    subst j
    exact initialized uninit
  exact Vector.getElem_set_ne i.isLt j.isLt different

/-- Scalar writes use data bytes even when scalar reads observed a pointer lane. -/
def u8 : Repr UInt8 where
  size := 1
  align := ⟨1, ⟨0, rfl⟩⟩
  decode := fun bytes => bytes[0].numeric
  encode := fun value bytes => bytes = #v[Byte.data value]
  aligned := by decide
  encode_complete := fun value => ⟨#v[Byte.data value], rfl⟩
  encode_decode := by
    intro value bytes h
    subst bytes
    rfl
  decode_mono := by
    intro bytes bytes' value decoded agree
    have initialized : bytes[0] ≠ .uninit := by
      intro he
      simp [he, Byte.numeric] at decoded
    change bytes'[0].numeric = some value
    rw [agree ⟨0, by decide⟩ initialized]
    exact decoded

def pointerEncoding (p : Ptr) : Vector Byte pointerWidth :=
  Vector.ofFn (.pointer p)

def decodePointer (bytes : Vector Byte pointerWidth) : Option Ptr :=
  match bytes[0] with
  | .pointer p 0 =>
      if bytes = pointerEncoding p then some p else none
  | _ => none

/-- Thin-pointer metadata is recovered from coherent lanes, never from integer bytes. -/
def pointer : Repr Ptr where
  size := pointerWidth
  align := ⟨8, ⟨3, rfl⟩⟩
  decode := decodePointer
  encode := fun value bytes => bytes = pointerEncoding value
  aligned := by decide
  encode_complete := fun value => ⟨pointerEncoding value, rfl⟩
  encode_decode := by
    intro value bytes h
    subst bytes
    simp [decodePointer, pointerEncoding]
  decode_mono := by
    intro bytes bytes' value decoded agree
    have original := decoded
    unfold decodePointer at decoded
    split at decoded
    · split at decoded
      · rename_i he
        have same : bytes' = bytes := by
          apply Vector.ext
          intro i hi
          apply agree ⟨i, hi⟩
          simp [he, pointerEncoding]
        simpa only [same] using original
      · contradiction
    · contradiction

/-- Pointer decoding checks every lane, including lane zero, even for a
pointer with no provenance. -/
theorem pointer_decode_iff (bytes : Vector Byte pointerWidth) (value : Ptr) :
    pointer.decode bytes = some value ↔ pointer.encode value bytes := by
  constructor
  · intro decoded
    change bytes = pointerEncoding value
    change decodePointer bytes = some value at decoded
    unfold decodePointer at decoded
    split at decoded
    · split at decoded
      · rename_i encoded
        have he := Option.some.inj decoded
        subst value
        exact encoded
      · contradiction
    · contradiction
  · exact pointer.encode_decode value bytes

@[simp] theorem u8_noPointers (value : UInt8) (p : Ptr) :
    ¬ u8.Carries value p := by
  rintro ⟨bytes, encoded, i, lane, hp⟩
  change bytes = #v[Byte.data value] at encoded
  subst bytes
  have hi : i.val < 1 := i.isLt
  have hz : i.val = 0 := by grind
  simp only [hz] at hp
  change Byte.data value = Byte.pointer p lane at hp
  cases hp

@[simp] theorem pointer_carries (value : Ptr) (p : Ptr) :
    pointer.Carries value p ↔ p = value := by
  constructor
  · rintro ⟨bytes, encoded, i, lane, hp⟩
    change bytes = pointerEncoding value at encoded
    subst bytes
    have laneEq := Vector.getElem_ofFn
      (f := Byte.pointer value)
      (show i.val < pointerWidth from i.isLt)
    exact (Byte.pointer.inj (laneEq.symm.trans hp)).1.symm
  · intro he
    subst p
    exact ⟨pointerEncoding value, rfl, (⟨0, by decide⟩ : Fin pointerWidth), 0, rfl⟩

end Repr
end Aeneas.Memory
