module

public import Aeneas.Std.Heap.Repr

/-!
# Allocation lifetimes and temporary views

The model separates the lifetime of an allocation from the periods when
raw code can access its bytes. `Heap.reserve` records the allocation's
address range until `Heap.release`. `Heap.locate` pairs a Lean value with
an aligned pointer into the allocation. `Heap.project` derives the pointer
and value for a field or element.

`Heap.expose` opens a view and returns a pointer with the same address
but different provenance. `Heap.restore` closes the view and pairs the
updated value with the original pointer.

Each operation returns `some` if its local checks pass and `none` otherwise.
The translation and its proofs supply placements, justify access to each
place and track the return of outstanding loans. See `documentation/memory-model.md`
for terminology, assumptions and examples.
-/

@[expose] public section

namespace Aeneas.Memory

/-! ## Safe values and pointers -/

/-- The value pointed to by a Rust [reference](https://doc.rust-lang.org/std/primitive.reference.html)
or [Box](https://doc.rust-lang.org/std/boxed/index.html#memory-layout),
paired with its aligned pointer. The caller tracks borrowing and ownership.
Updating `val` preserves the pointer and its alignment proof. -/
structure Pointee (T : Type) (layout : Layout) where
  ptr : Ptr
  val : T
  aligned : layout.align.val ∣ ptr.address.toNat

/-! ## View modes and per-byte permissions

Each `Cell` records one view's permissions for one byte. A bytewise copy
transfers the byte's contents, leaving permissions with each view. -/

/-- A view's mode is fixed when it opens. Shared views start read-only;
exclusive and owned views start with read and write permissions. An owned
view covers the entire allocation and can deallocate it. Loans temporarily
change individual bytes' permissions in `Cell`, not the view's mode. -/
inductive Mode where
  | shared
  | exclusive
  | owned
deriving DecidableEq

/-- The mode sets each byte's initial sharing depth. Shared loans may
increase it, and closing the view requires returning to this depth. -/
def Mode.depth : Mode → Nat
  | .shared => 1
  | _ => 0

/-- We model the effect of Rust's
[aliasing rules](https://doc.rust-lang.org/reference/behavior-considered-undefined.html#r-undefined.alias)
on one view of one byte using a depth counter and a suspended state.
In `shared depth value`, depth zero permits reads and writes; a positive
depth permits only reads. A shared view starts at depth one. Each
additional shared loan increments the depth.

`borrowed` suspends this view's reads and writes during a mutable loan.
The borrower supplies the updated byte when returning the loan. -/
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

/-- The operations that can change a cell. A mutable loan transfers the
contents out and back; a shared loan leaves them available for reading. -/
inductive Change where
  | write (value : Byte)
  | borrow
  | endBorrow (value : Byte)
  | share
  | endShare

/-- Check a single transition in isolation. `Heap.modify` applies it across
the requested range, then checks the view's minimum depth and compatibility
with other views before committing the update. -/
def Cell.apply : Cell → Change → Option Cell
  | .shared 0 _, .write v => some (.shared 0 v)
  | .shared 0 _, .borrow => some .borrowed
  | .borrowed, .endBorrow v => some (.shared 0 v)
  | .shared n v, .share => some (.shared (n + 1) v)
  | .shared (n + 1) v, .endShare => some (.shared n v)
  | _, _ => none

/-- Two views can read the same byte if they agree on its exact contents,
including initialization and pointer metadata. A writer requires exclusive
access. A suspended cell is compatible with either because the borrower
now controls the byte. The translation tracks who can return that loan. -/
def Cell.compatible : Cell → Cell → Bool
  | .borrowed, _ | _, .borrowed => true
  | .shared n x, .shared m y => n > 0 && m > 0 && decide (x = y)

/-! ## Allocations and views in the heap -/

/-- A root block records the allocation's lifetime (`storage`). A view
starts `active`, holding bytes and permissions, and becomes `retired`
when closed. Retired views retain their link to the allocation so that
a pointer can still be used to measure a distance while the allocation is live. -/
inductive Status where
  | storage (alive : Bool)
  | active (mode : Mode) (cells : List Cell)
  | retired

/-- A range of `size` bytes starting at `base`. The `root` index points
to the allocation's block, which is its own root. Views may cover subranges. -/
structure Block where
  root : Nat
  base : Address
  size : Nat
  status : Status

def Block.limit (b : Block) := b.base.toNat + b.size

/-- A zero-length range can start one byte past the last byte of the block.
This is the position check used for pointer arithmetic. -/
def Block.contains (b : Block) (a : Address) (size : Nat) : Bool :=
  b.base ≤ a && a.toNat + size ≤ b.limit

/-- Convert a checked address to an index into this view's cells. -/
def Block.byteIndex (b : Block) (a : Address) := a.toNat - b.base.toNat

def Block.active (b : Block) : Bool :=
  match b.status with
  | .active .. => true
  | _ => false

/-- Pointer provenance indexes this table. New blocks are appended, so
reusing an address for a new allocation gives it a distinct identity. -/
structure Heap where
  blocks : Array Block := #[]

namespace Heap

variable {T : Type}

/-! ## Reserving allocations and pairing values with pointers -/

/-- Check the caller's proposed base and create a live root block. The
range must fit the target address space, including the one-past address.
Nonempty ranges of live allocations are disjoint. -/
def reserve (s : Heap) (base : Address) (layout : Layout) :
    Option (Ptr × Heap) := do
  let size := layout.size
  guard (base ≠ 0 ∧ layout.align.val ∣ base.toNat ∧ size < 2^63 ∧ base.toNat + size < 2^64)
  guard (s.blocks.all fun b => match b.status with
    | .storage true => size == 0 || b.size == 0 || b.limit ≤ base.toNat ||
        base.toNat + size ≤ b.base.toNat
    | _ => true)
  let id := s.blocks.size
  return (⟨some id, base⟩, ⟨s.blocks.push ⟨id, base, size, .storage true⟩⟩)

/-- Follow a pointer to its block and the live allocation containing its
address. Pointer arithmetic uses these wider allocation bounds, including
the one-past position, even for a view of a single element. -/
def resolve (s : Heap) (p : Ptr) : Option (Block × Block) := do
  let id ← p.provenance
  let b ← s.blocks[id]?
  let root ← s.blocks[b.root]?
  let .storage true := root.status | none
  guard (root.contains p.address 0)
  return (b, root)

/-- Check that the requested byte range also fits the pointer's own block.
Reads and writes then check that the view is active and permits access. -/
def lookup (s : Heap) (p : Ptr) (size : Nat := 0) : Option Block := do
  let (b, _) ← s.resolve p
  guard (b.contains p.address size)
  return b

/-- Check that the pointer identifies the allocation directly, rather
than a view, and that the requested range fits in it. -/
def allocation (s : Heap) (p : Ptr) (size : Nat) : Option Block := do
  let b ← s.lookup p size
  guard (p.provenance = some b.root)
  return b

/-- Locate a safe value in a live allocation, including after projection.
The caller supplies the Rust layout and justifies the projected value. -/
def locate (s : Heap) (p : Ptr) (layout : Layout) (value : T) :
    Option (Pointee T layout) := do
  let _ ← s.allocation p layout.size
  if h : layout.align.val ∣ p.address.toNat then
    return ⟨p, value, h⟩
  else none

/-- Move by a signed byte displacement. For Rust's
[`offset`](https://doc.rust-lang.org/std/primitive.pointer.html#method.offset)
the caller multiplies the element count by the stride in mathematical
integers. A nonzero move requires both endpoints in one live allocation;
a zero displacement preserves any pointer. -/
def offset (s : Heap) (p : Ptr) (bytes : Int) : Option Ptr := do
  if bytes == 0 then return p
  let (_, root) ← s.resolve p
  let target := (p.address.toNat : Int) + bytes
  guard (root.base.toNat ≤ target ∧ target ≤ root.limit)
  return p.withAddr (UInt64.ofNat target.toNat)

/-- Locate a field or element within its immediate parent. `offsetBytes`
determines the address and `get` selects the value. The translation supplies
both from the same Rust projection. -/
def project {U : Type} {parent : Layout} (s : Heap) (x : Pointee T parent)
    (offsetBytes : Nat) (child : Layout) (get : T → U) : Option (Pointee U child) := do
  guard (offsetBytes + child.size ≤ parent.size)
  let p ← s.offset x.ptr offsetBytes
  s.locate p child (get x.val)

/-- Rust's [`offset_from`](https://doc.rust-lang.org/std/primitive.pointer.html#method.offset_from)
measures signed distance in elements of nonzero size. Equal addresses
give zero even across allocations. For distinct addresses the two positions
must share a live allocation and be a whole number of elements apart. -/
def distance (s : Heap) (p q : Ptr) (elem : Layout) : Option Int := do
  guard (elem.size > 0)
  if p.addrEq q then return 0
  let (a, _) ← s.resolve p
  let (b, _) ← s.resolve q
  let delta := (p.address.toNat : Int) - q.address.toNat
  guard (a.root = b.root ∧ delta % elem.size = 0)
  return delta / elem.size

/-! ## Opening and closing views -/

/-- Even a view that has lent out every byte remains active until closed. -/
def noViews (s : Heap) (root : Nat) : Bool :=
  s.blocks.all fun b => b.root != root || !b.active

/-- End the allocation's lifetime once the owner has closed all its views.
This invalidates every pointer that resolves through the root. -/
def release (s : Heap) (p : Ptr) : Option Heap := do
  let b ← s.allocation p 0
  guard (p.address = b.base)
  guard (s.noViews b.root)
  return ⟨s.blocks.setIfInBounds b.root { b with status := .storage false }⟩

/-- Compare the proposed cells with overlapping cells of other active views
of the same allocation. `self` identifies the view being updated. Stored
pointer lanes may refer to any previously issued block, even a retired one;
checking that the index exists prevents a reference to a future block. -/
def compatible (s : Heap) (root : Nat) (base : Address) (cells : List Cell)
    (self : Nat) : Bool :=
  cells.zipIdx.all fun (c, i) =>
    (match c with
    | .shared _ (.pointer ⟨some id, _⟩ _) => id < s.blocks.size
    | _ => true) &&
    (List.range s.blocks.size).all fun j =>
      if j = self then true else
      match s.blocks[j]? with
      | some ⟨r, start, _, .active _ other⟩ =>
          r != root || base.toNat + i < start.toNat ||
            ((other[base.toNat + i - start.toNat]?).map (c.compatible ·)).getD true
      | _ => true

/-- Open a view of `data.length` bytes at the pointer's address.
The caller supplies the current snapshot, including any uninitialized bytes,
and justifies the requested mode. The returned pointer selects the new
view. Copies of that pointer share the same view. -/
def exposeBytes (s : Heap) (p : Ptr) (mode : Mode) (data : List Byte) :
    Option (Ptr × Heap) := do
  let b ← s.allocation p data.length
  if mode = .owned then
    guard (p.address = b.base ∧ data.length = b.size ∧ s.noViews b.root)
  let cells := data.map (Cell.shared mode.depth)
  let id := s.blocks.size
  guard (s.compatible b.root p.address cells id)
  let view := Block.mk b.root p.address data.length (.active mode cells)
  return (⟨some id, p.address⟩, ⟨s.blocks.push view⟩)

/-- Open a typed view using a proved encoding of the safe value. -/
def expose (s : Heap) (mode : Mode) (repr : Repr T) (x : Pointee T repr.toLayout)
    (data : Vector Byte repr.size) (_ : repr.encode x.val data) : Option (Ptr × Heap) :=
  s.exposeBytes x.ptr mode data.toList

/-- Close a view at its base once each byte has returned to its initial
sharing depth. Return the current bytes and retire the view for all
copies of its pointer. The underlying allocation stays live. -/
def close (s : Heap) (p : Ptr) : Option (List Byte × Heap) := do
  let b ← s.lookup p
  let .active mode cells := b.status | none
  guard (p.address = b.base ∧ cells.all (fun c => c.depth == some mode.depth))
  let s₁ : Heap := ⟨s.blocks.setIfInBounds (← p.provenance) { b with status := .retired }⟩
  if mode = .owned then guard (s₁.noViews b.root)
  return (← cells.mapM Cell.read, s₁)

/-- Close an owned view and release its allocation in one operation.
The caller checks the allocator and original allocation layout. -/
def dealloc (s : Heap) (p : Ptr) : Option Heap := do
  let b ← s.lookup p
  let .active .owned _ := b.status | none
  let (_, s₁) ← s.close p
  s₁.release ⟨some b.root, b.base⟩

/-! ## Reading, writing and copying bytes

Byte operations preserve symbolic contents, including padding and pointer
lanes. Typed operations use `Repr` to interpret or supply exactly one
value of nonzero size. The unaligned variants relax the address alignment
check while retaining the same range, permission and representation checks.
-/

/-- Take a snapshot of a readable range, including uninitialized bytes. -/
def readBytes (s : Heap) (p : Ptr) (size : Nat) : Option (List Byte) := do
  let b ← s.lookup p size
  let .active _ cells := b.status | none
  ((cells.drop (b.byteIndex p.address)).take size).mapM Cell.read

def readUnaligned (s : Heap) (p : Ptr) (repr : Repr T) : Option T := do
  guard (repr.size > 0)
  repr.decodeList (← s.readBytes p repr.size)

def read (s : Heap) (p : Ptr) (repr : Repr T) : Option T := do
  guard (repr.align.val ∣ p.address.toNat)
  s.readUnaligned p repr

/-- Close a whole view, decode its current contents as one value, and
pair that value with the original allocation pointer. The caller uses this result
to propagate raw writes back into the enclosing safe value. -/
def restore (s : Heap) (p : Ptr) (repr : Repr T) :
    Option (Pointee T repr.toLayout × Heap) := do
  let b ← s.lookup p
  guard (repr.size > 0)
  let (data, s₁) ← s.close p
  let x ← s₁.locate ⟨some b.root, b.base⟩ repr.toLayout (← repr.decodeList data)
  return (x, s₁)

/-- Common update for writes and loans. Apply one change per byte, check
the view's mode and agreement with overlapping views, then replace
just this range. The minimum depth keeps a shared view read-only even
when it is the last reader. -/
def modify (s : Heap) (p : Ptr) (changes : List Change) : Option Heap := do
  let size := changes.length
  let b ← s.lookup p size
  let .active mode cells := b.status | none
  let i := b.byteIndex p.address
  let changed ← ((cells.drop i).zip changes).mapM fun (cell, op) => cell.apply op
  guard (changed.all fun c => match c.depth with
    | some n => mode.depth ≤ n
    | none => mode ≠ .shared)
  let id ← p.provenance
  guard (s.compatible b.root p.address changed id)
  let updated := cells.take i ++ changed ++ cells.drop (i + size)
  return ⟨s.blocks.setIfInBounds id { b with status := .active mode updated }⟩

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

/-- Snapshot the source before writing the destination, so overlapping
ranges behave as in Rust's [`copy`](https://doc.rust-lang.org/std/ptr/fn.copy.html). -/
def copyBytes (s : Heap) (src dst : Ptr) (size : Nat) : Option Heap := do
  s.writeBytes dst (← s.readBytes src size)

/-- Rust's [`swap`](https://doc.rust-lang.org/std/ptr/fn.swap.html) permits
overlap and specifies that the first operand supplies the overlapping bytes.
We snapshot both ranges, then write the original contents of `p` to `q` last. -/
def swapBytes (s : Heap) (p q : Ptr) (size : Nat) : Option Heap := do
  let left ← s.readBytes p size
  let right ← s.readBytes q size
  let s₁ ← s.writeBytes p right
  s₁.writeBytes q left

/-! ## Lending a range to safe code

For a mutable loan the caller reads the bytes it needs, then `borrow`
suspends this view's access to the range. Safe code may expose a subrange
to raw code in turn. After the nested view closes, the caller folds its
updates into the safe value and supplies the resulting bytes to `endBorrow`.
Disjoint ranges can be returned independently.

For a shared loan, `share` increments each byte's depth and `endShare`
decrements it. The bytes remain readable throughout. The caller determines
when the loan ends and which range to return in either case.
-/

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
