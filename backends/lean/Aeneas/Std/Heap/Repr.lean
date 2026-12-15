module

public import Std

/-!
# From Rust values to memory and back

This file describes how Rust values are represented as bytes and how to
interpret those bytes when reading a value.

* `Layout` and `Ptr` describe how much space a value occupies and where it lives.
* `Byte` distinguishes uninitialized bytes, ordinary data and parts of
  stored pointers.
* `Repr T` relates values of `T` to sequences of bytes. Three examples
  illustrate the interface: an unsigned byte, a thin pointer and a slice
  pointer. The heap operations are generic over these representations.

`Model.lean` defines the operations that use these representations.
See `documentation/memory-model.md` for the corresponding Rust examples.
-/

@[expose] public section

namespace Aeneas.Memory

universe u

/-! ## Memory layout, addresses and pointer provenance -/

abbrev Alignment := { n : Nat // ∃ k : Nat, n = 2 ^ k }

/-- Rust can observe address bits and perform wrapping arithmetic. We model
these on a 64-bit target, separately from provenance. See "Concrete addresses
and finite memory" in `documentation/memory-model.md` for placement limits. -/
abbrev Address := UInt64

/-- The target Rust type's size and alignment, in bytes. Rust defines
[`size_of`](https://doc.rust-lang.org/std/mem/fn.size_of.html) as the distance
between successive array elements, including padding. Hence `aligned`:
advancing by `size` bytes preserves alignment. -/
structure Layout where
  size : Nat
  align : Alignment
  aligned : align.val ∣ size

def Layout.array (elem : Layout) (count : Nat) : Layout where
  size := count * elem.size
  align := elem.align
  aligned := Nat.dvd_mul_left_of_dvd elem.aligned count

/-- An untyped thin pointer. The address says where; provenance identifies
the allocation or view through which the pointer was obtained. `Model.lean`
interprets `some i` as an index into its table.

Provenance is optional because Rust's [`std::ptr::without_provenance`](https://doc.rust-lang.org/std/ptr/fn.without_provenance.html)
constructs a pointer from an address alone. We represent this with `none`:
the address can be compared, but the pointer cannot read or write any bytes
even if a live allocation occupies that address. -/
structure Ptr where
  provenance : Option Nat
  address : Address
deriving BEq, DecidableEq, Inhabited

def Ptr.withoutProvenance (address : Address) : Ptr := ⟨none, address⟩

def Ptr.null := Ptr.withoutProvenance 0

/-- Rust's [`addr_eq`](https://doc.rust-lang.org/std/ptr/fn.addr_eq.html)
compares numerical addresses. Pointers into different views can compare
equal here but differ under Lean's structural equality. -/
def Ptr.addrEq (p q : Ptr) : Bool := p.address == q.address

/-- Rust's [`with_addr`](https://doc.rust-lang.org/std/primitive.pointer.html#method.with_addr)
combines a new address with the original pointer's provenance. -/
def Ptr.withAddr (p : Ptr) (address : Address) : Ptr := { p with address }

/-- Rust's [`wrapping_offset`](https://doc.rust-lang.org/std/primitive.pointer.html#method.wrapping_offset)
allows a pointer to leave its allocation and later return. Here the offset
is in bytes. Access still depends on the original view's bounds and permissions. -/
def Ptr.wrappingOffset (p : Ptr) (bytes : Int) : Ptr :=
  p.withAddr (p.address + UInt64.ofInt bytes)

/-! ## Byte contents -/

/-- The target modeled here has 64-bit little-endian thin pointers. -/
abbrev pointerWidth : Nat := 8

/-- A byte is uninitialized, ordinary data, or part of a stored pointer.
Rust's untyped [`copy`](https://doc.rust-lang.org/std/ptr/fn.copy.html)
preserves initialization state. To preserve a copied pointer's
[provenance](https://doc.rust-lang.org/std/ptr/index.html#provenance) as well,
we represent each pointer byte by the whole pointer and its position (lane). -/
inductive Byte where
  | uninit
  | data (value : UInt8)
  | pointer (value : Ptr) (lane : Fin pointerWidth)
deriving Inhabited, BEq, DecidableEq

/-- Read an initialized byte as `u8`. For a pointer lane the result is
the corresponding eight address bits, with lane zero at the low end. -/
def Byte.numeric : Byte → Option UInt8
  | .uninit => none
  | .data value => some value
  | .pointer p lane => some (UInt8.ofNat (p.address.toNat / 2 ^ (8 * lane.val)))

/-! ## Reading and writing typed values -/

/-- A `Repr T` extends the layout with rules for typed reads and writes.
On a read, `decode` returns the value represented by the current bytes or
`none` for an invalid representation. On a write, the caller supplies bytes
and proves that `encode` permits them. We use a relation because one value
can have several byte representations. For example, Rust permits
[uninitialized padding](https://doc.rust-lang.org/std/mem/union.MaybeUninit.html)
even in an initialized value.

Writing a value and reading it back preserves the value. Reading bytes and
writing the value back can change the bytes: reading a pointer lane as `u8`
and writing that number back replaces the lane with ordinary data.

The laws below constrain the two directions relative to each other. The
provider of each `Repr` must separately justify its layout, validity rules
and treatment of provenance against the target Rust type. -/
structure Repr (ty : Type u) extends Layout where
  decode : Vector Byte size → Option ty
  encode : ty → Vector Byte size → Prop
  /-- Every value has at least one admissible encoding. -/
  encode_complete : ∀ value, ∃ bytes, encode value bytes
  /-- Reading back an admissible encoding recovers the written value. -/
  encode_decode : ∀ value bytes,
    encode value bytes → decode bytes = some value
  /-- We require each decoder in this model to preserve a successful read
  when uninitialized bytes are filled. This makes it suitable for values
  that ignore padding. Use a `List Byte` snapshot when the initialization
  state itself matters. -/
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

/-- Some admissible encoding of `value` contains at least one lane of `p`.
For example, writing a pointer stores all eight of its lanes. -/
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

/-! ## Example 1: an unsigned byte (`u8`) -/

/-- A `u8` read accepts any initialized byte. A `u8` write always produces
ordinary data, even when the number came from a pointer lane. -/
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

/-! ## Example 2: a thin pointer -/

/-- Store `p` as eight consecutive lanes, least significant byte first. -/
def pointerEncoding (p : Ptr) : Vector Byte pointerWidth :=
  Vector.ofFn (.pointer p)

/-- The first lane identifies a candidate pointer. All eight lanes must
belong to that pointer and occur in order. -/
def decodePointer (bytes : Vector Byte pointerWidth) : Option Ptr :=
  match bytes[0] with
  | .pointer p 0 =>
      if bytes = pointerEncoding p then some p else none
  | _ => none

/-- Every thin pointer, including null, is represented by eight pointer lanes.
An array of ordinary data bytes with the same address bits fails to decode. -/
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

/-- Unlike `u8`, the pointer representation admits exactly the same byte
sequences for reading and writing. -/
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

/-! ## Example 3: a raw slice pointer (`*const [T]`)

Rust's [slice metadata](https://doc.rust-lang.org/std/ptr/trait.Pointee.html)
is an element count. Two slices can start at the same address and have
different lengths, even within a single view. The count travels with the
pointer value; the heap still operates on a thin pointer and a byte count.
-/

structure SlicePtr where
  data : Ptr
  len : UInt64
deriving BEq, DecidableEq

/-- Rust's [`ptr::eq`](https://doc.rust-lang.org/std/ptr/fn.eq.html) compares
both the address and the metadata of wide pointers. -/
def SlicePtr.ptrEq (p q : SlicePtr) : Bool :=
  p.data.addrEq q.data && p.len == q.len

namespace Repr

def lengthBytes (n : UInt64) : Vector UInt8 8 :=
  Vector.ofFn fun i => UInt8.ofBitVec (n.toBitVec.extractLsb' (8 * i.val) 8)

def readLength (b : Vector UInt8 8) : UInt64 :=
  UInt64.ofBitVec (b[7].toBitVec ++ b[6].toBitVec ++ b[5].toBitVec ++ b[4].toBitVec ++
    b[3].toBitVec ++ b[2].toBitVec ++ b[1].toBitVec ++ b[0].toBitVec)

theorem readLength_bytes (n : UInt64) : readLength (lengthBytes n) = n := by
  simp only [readLength, lengthBytes, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec]
  repeat rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by rfl)]
  change UInt64.ofBitVec (n.toBitVec.extractLsb' 0 64) = n
  rw [BitVec.extractLsb'_eq_self]

/-- Example target layout: a thin pointer followed by a little-endian
`usize`. The [Rust layout rules](https://doc.rust-lang.org/reference/type-layout.html#pointers-and-references-layout)
do not guarantee this field order. -/
def sliceEncoding (p : SlicePtr) : Vector Byte 16 :=
  pointerEncoding p.data ++ (lengthBytes p.len).map Byte.data

def decodeSlice (bytes : Vector Byte 16) : Option SlicePtr := do
  let p ← decodePointer (bytes.take 8)
  let tail := bytes.drop 8
  if h : ∀ i : Fin 8, tail[i.val].numeric.isSome then
    return ⟨p, readLength (Vector.ofFn fun i => tail[i.val].numeric.get (h i))⟩
  else none

def slicePtr : Repr SlicePtr where
  size := 16
  align := ⟨8, ⟨3, rfl⟩⟩
  aligned := by decide
  decode := decodeSlice
  encode := fun value bytes => bytes = sliceEncoding value
  encode_complete := fun value => ⟨sliceEncoding value, rfl⟩
  encode_decode := by
    intro value bytes h
    subst bytes
    have head (x y : Vector Byte 8) : (x ++ y).take 8 = x := by
      rw [Vector.take_eq_extract, Vector.extract_append_left]
      simp
    have tail (x y : Vector Byte 8) : (x ++ y).drop 8 = y := by
      rw [Vector.drop_eq_cast_extract, Vector.extract_append_right]
      simp
    have hp : decodePointer (pointerEncoding value.data) = some value.data :=
      pointer.encode_decode _ _ rfl
    unfold decodeSlice sliceEncoding
    rw [head, tail, hp]
    simp [Byte.numeric, Vector.ofFn_getElem, readLength_bytes]
  decode_mono := by
    intro bytes bytes' value decoded agree
    have same : bytes' = bytes := by
      apply Vector.ext
      intro i hi
      apply agree ⟨i, hi⟩
      simp only [decodeSlice, Option.bind_eq_bind, Option.bind_eq_some_iff] at decoded
      obtain ⟨p, hp, h⟩ := decoded
      split at h
      · rename_i init
        by_cases low : i < 8
        · have he := (pointer_decode_iff (bytes.take 8) p).mp hp
          change bytes.take 8 = pointerEncoding p at he
          have eq := congrArg (fun v : Vector Byte 8 => v[i]) he
          simp [Vector.take, pointerEncoding] at eq
          simp [eq]
        · have hn := init ⟨i - 8, by grind⟩
          simp [Vector.drop, Nat.add_sub_of_le (show 8 ≤ i by grind)] at hn
          intro hu
          simp [hu, Byte.numeric] at hn
      · contradiction
    exact same ▸ decoded

end Repr
end Aeneas.Memory
