module

public import Aeneas.Std.Heap.Repr

/-! A partial view of Rust storage. See `documentation/memory-model.md`.
The caller supplies placements, encodings and lexical authority. This module
checks individual transitions; it does not choose witnesses or model OOM. -/

@[expose] public section

namespace Aeneas.Memory

/-- Safe references and Box pointees can carry this information without
identifying their ownership disciplines. Updating `val` preserves the place. -/
structure Located (T : Type) (layout : Layout) where
  ptr : Ptr
  val : T
  aligned : layout.align.val ∣ ptr.address.toNat

inductive Access where
  | shared
  | exclusive
  | owned
deriving DecidableEq

def Access.depth : Access → Nat
  | .shared => 1
  | _ => 0

/-- A root reserves an address range, not a byte array. Retired views keep
their bounds for pointer arithmetic but no longer carry permissions. -/
inductive Status where
  | storage (alive : Bool)
  | active (access : Access) (cells : List Cell)
  | retired

structure Block where
  root : Nat
  base : Address
  size : Nat
  status : Status

def Block.limit (b : Block) := b.base.toNat + b.size

def Block.contains (b : Block) (a : Address) (size : Nat) : Bool :=
  b.base ≤ a && a.toNat + size ≤ b.limit

def Block.active (b : Block) : Bool :=
  match b.status with
  | .active .. => true
  | _ => false

/-- Indices are issued once, even when numerical addresses are reused. -/
structure Heap where
  blocks : Array Block := #[]

namespace Heap

variable {T : Type}

/-- Reserve a fresh allocation lifetime. Check bounds before constructing
any machine address; one-past must be representable too. -/
def reserve (s : Heap) (base : Address) (layout : Layout) :
    Option (Ptr × Heap) := do
  let size := layout.size
  guard (base ≠ 0 ∧ layout.align.val ∣ base.toNat ∧ size < 2^63 ∧ base.toNat + size < 2^64)
  guard (s.blocks.all fun b => match b.status with
    | .storage true => size == 0 || b.size == 0 || b.limit ≤ base.toNat ||
        base.toNat + size ≤ b.base.toNat
    | _ => true)
  let id := s.blocks.size
  return (⟨id, base⟩, ⟨s.blocks.push ⟨id, base, size, .storage true⟩⟩)

/-- Liveness and bounds, independently of permission to dereference. -/
def lookup (s : Heap) (p : Ptr) (size : Nat := 0) : Option Block := do
  let b ← s.blocks[p.provenance]?
  let root ← s.blocks[b.root]?
  let .storage true := root.status | none
  guard (b.contains p.address size)
  return b

/-- Locate a safe value in an existing reservation, including after projection.
The caller supplies the Rust layout and justifies the projected value. -/
def locate (s : Heap) (place : Ptr) (layout : Layout) (value : T) :
    Option (Located T layout) := do
  let b ← s.lookup place layout.size
  guard (place.provenance = b.root)
  if h : layout.align.val ∣ place.address.toNat then
    return ⟨place, value, h⟩
  else none

def offset (s : Heap) (p : Ptr) (bytes : Int) : Option Ptr := do
  let b ← s.lookup p
  let target := (p.address.toNat : Int) + bytes
  guard (b.base.toNat ≤ target ∧ target ≤ b.limit)
  return { p with address := UInt64.ofNat target.toNat }

/-- Check containment in the immediate parent, not just the allocation.
The field offset and value projection must describe the same Rust field. -/
def project {U : Type} {parent : Layout} (s : Heap) (x : Located T parent)
    (offsetBytes : Nat) (child : Layout) (get : T → U) : Option (Located U child) := do
  guard (offsetBytes + child.size ≤ parent.size)
  let p ← s.offset x.ptr offsetBytes
  s.locate p child (get x.val)

def distance (s : Heap) (p q : Ptr) (elem : Layout) : Option Int := do
  let a ← s.lookup p
  let b ← s.lookup q
  let delta := (p.address.toNat : Int) - q.address.toNat
  guard (a.root = b.root ∧ elem.size > 0 ∧ delta % elem.size = 0)
  return delta / elem.size

def noViews (s : Heap) (root : Nat) : Bool :=
  s.blocks.all fun b => b.root != root || !b.active

/-- A safe owner ending its storage lifetime, not a temporary reference return. -/
def release (s : Heap) (place : Ptr) : Option Heap := do
  let b ← s.lookup place
  guard (place.provenance = b.root ∧ place.address = b.base)
  guard (s.noViews b.root)
  return ⟨s.blocks.setIfInBounds b.root { b with status := .storage false }⟩

/-- Only the changed range needs to be checked against the other views.
An issued pointer may be dangling, but a byte cannot name a future view. -/
def compatible (s : Heap) (root : Nat) (base : Address) (cells : List Cell)
    (self : Nat) : Bool :=
  cells.zipIdx.all fun (c, i) =>
    (match c with
    | .shared _ (.pointer p _) => p.provenance < s.blocks.size
    | _ => true) &&
    (List.range s.blocks.size).all fun j =>
      if j = self then true else
      match s.blocks[j]? with
      | some ⟨r, start, _, .active _ other⟩ =>
          r != root || base.toNat + i < start.toNat ||
            ((other[base.toNat + i - start.toNat]?).map (c.compatible ·)).getD true
      | _ => true

/-- Open a fresh view at a retained safe place. `data` is a storage snapshot,
not necessarily initialized or decodable. Typed callers must justify it. -/
def exposeBytes (s : Heap) (place : Ptr) (access : Access) (data : List Byte) :
    Option (Ptr × Heap) := do
  let b ← s.lookup place data.length
  guard (place.provenance = b.root)
  if access = .owned then
    guard (place.address = b.base ∧ data.length = b.size ∧ s.noViews b.root)
  let cells := data.map (Cell.shared access.depth)
  let id := s.blocks.size
  guard (s.compatible b.root place.address cells id)
  let view := Block.mk b.root place.address data.length (.active access cells)
  return (⟨id, place.address⟩, ⟨s.blocks.push view⟩)

def expose (s : Heap) (access : Access) (repr : Repr T) (x : Located T repr.toLayout)
    (data : Vector Byte repr.size) (_ : repr.encode x.val data) : Option (Ptr × Heap) :=
  s.exposeBytes x.ptr access data.toList

/-- Close the complete view and return its current bytes, not its initial
snapshot. In particular a shared view must never become a writer. -/
def close (s : Heap) (p : Ptr) : Option (List Byte × Heap) := do
  let b ← s.lookup p
  let .active access cells := b.status | none
  guard (p.address = b.base ∧ cells.all (fun c => c.depth == some access.depth))
  let s₁ : Heap := ⟨s.blocks.setIfInBounds p.provenance { b with status := .retired }⟩
  if access = .owned then guard (s₁.noViews b.root)
  return (← cells.mapM Cell.read, s₁)

def dealloc (s : Heap) (p : Ptr) : Option Heap := do
  let b ← s.lookup p
  let .active .owned _ := b.status | none
  let (_, s₁) ← s.close p
  s₁.release ⟨b.root, b.base⟩

/-- Snapshot symbolic bytes, including padding and pointer lanes. -/
def readBytes (s : Heap) (p : Ptr) (size : Nat) : Option (List Byte) := do
  let b ← s.lookup p size
  let .active _ cells := b.status | none
  ((cells.drop (p.offsetFrom b.base)).take size).mapM Cell.read

def readUnaligned (s : Heap) (p : Ptr) (repr : Repr T) : Option T := do
  guard (repr.size > 0)
  repr.decodeList (← s.readBytes p repr.size)

def read (s : Heap) (p : Ptr) (repr : Repr T) : Option T := do
  guard (repr.align.val ∣ p.address.toNat)
  s.readUnaligned p repr

/-- Return a whole typed view to its original place. Decode the snapshot
returned by `close`; never fall back to the old safe value. -/
def restore (s : Heap) (p : Ptr) (repr : Repr T) :
    Option (Located T repr.toLayout × Heap) := do
  let b ← s.lookup p
  guard (repr.size > 0)
  let (data, s₁) ← s.close p
  let x ← s₁.locate ⟨b.root, b.base⟩ repr.toLayout (← repr.decodeList data)
  return (x, s₁)

/-- Check the entire update before committing it. Shared views may not
drop below their original depth, even if there are no other readers. -/
def modify (s : Heap) (p : Ptr) (changes : List Change) : Option Heap := do
  let size := changes.length
  let b ← s.lookup p size
  let .active access cells := b.status | none
  let i := p.offsetFrom b.base
  let changed ← ((cells.drop i).zip changes).mapM fun (cell, op) => cell.apply op
  guard (changed.all fun c => match c.depth with
    | some n => access.depth ≤ n
    | none => access ≠ .shared)
  guard (s.compatible b.root p.address changed p.provenance)
  let updated := cells.take i ++ changed ++ cells.drop (i + size)
  return ⟨s.blocks.setIfInBounds p.provenance { b with status := .active access updated }⟩

def writeBytes (s : Heap) (p : Ptr) (data : List Byte) : Option Heap :=
  s.modify p (data.map Change.write)

def writeUnaligned (s : Heap) (p : Ptr) (repr : Repr T) (value : T)
    (data : Vector Byte repr.size) (_ : repr.encode value data) : Option Heap := do
  guard (repr.size > 0)
  s.writeBytes p data.toList

def write (s : Heap) (p : Ptr) (repr : Repr T) (value : T)
    (data : Vector Byte repr.size) (encoded : repr.encode value data) : Option Heap := do
  guard (repr.align.val ∣ p.address.toNat)
  s.writeUnaligned p repr value data encoded

def copyBytes (s : Heap) (src dst : Ptr) (size : Nat) : Option Heap := do
  s.writeBytes dst (← s.readBytes src size)

/-- Snapshot both operands before writing. Self-swap preserves pointer lanes.
For partial overlap Rust specifies that the left operand's bytes win. -/
def swapBytes (s : Heap) (p q : Ptr) (size : Nat) : Option Heap := do
  let left ← s.readBytes p size
  let right ← s.readBytes q size
  let s₁ ← s.writeBytes p right
  s₁.writeBytes q left

def borrow (s : Heap) (p : Ptr) (size : Nat) : Option Heap :=
  s.modify p (List.replicate size .borrow)

def endBorrow (s : Heap) (p : Ptr) (data : List Byte) : Option Heap :=
  s.modify p (data.map Change.endBorrow)

def share (s : Heap) (p : Ptr) (size : Nat) : Option Heap :=
  s.modify p (List.replicate size .share)

def endShare (s : Heap) (p : Ptr) (size : Nat) : Option Heap :=
  s.modify p (List.replicate size .endShare)

end Heap
end Aeneas.Memory
