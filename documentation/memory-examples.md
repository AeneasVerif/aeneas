# Exercising the memory model

How can two pointers have the same address when only one can read the
byte there? The [first example](#successive-views-of-the-same-byte) follows
that byte from safe code to raw code and back, twice.

These handwritten Lean programs exercise the [memory model](memory-model.md#terminology)
through its public operations. Each `#guard` checks an expected result.
The [final section](#composing-loan-contracts) proves how loan contracts
compose for arbitrary byte values. [Run the examples](memory-model.md#running-the-examples).

```lean
import Aeneas.Std.Heap.Model
open Aeneas.Memory

abbrev bytes := Repr.u8.toLayout.array
def fill (n : Nat) (x : UInt8) := List.replicate n (Byte.data x)
def ascii (x : String) := x.toUTF8.data.toList.map Byte.data

def alloc (s : Heap) (a : Address) (l : Layout) (data : List Byte) := do
  let (base, s₁) ← s.reserve a l
  s₁.exposeBytes base .owned data

def le (n x : Nat) : List Byte :=
  (List.range n).map fun i => .data (UInt8.ofNat (x / 256^i))

def number (data : List Byte) : Option Nat := do
  let xs ← data.mapM Byte.numeric
  return xs.foldr (fun x acc => x.toNat + 256 * acc) 0
```

## Successive views of the same byte

Write `40` through `p`, close its view, then add `2` in safe code.
Opening a new view gives `q` the same address as `p` but different
provenance. The distance between them is zero. Reading through `q`
returns `42`; reading through `p` fails because its view has closed.

```lean
def successive : Option UInt8 := do
  let (base, s₀) ← Heap.reserve {} 16 Repr.u8.toLayout
  let x ← s₀.locate base Repr.u8.toLayout (7 : UInt8)
  let (p, s₁) ← s₀.expose .exclusive Repr.u8 x #v[.data x.val] rfl
  let s₂ ← s₁.write p Repr.u8 40 #v[.data 40] rfl
  let (y, s₃) ← s₂.restore p Repr.u8
  let z := { y with val := y.val + 2 }
  let (q, s₄) ← s₃.expose .shared Repr.u8 z #v[.data z.val] rfl
  guard (p.addrEq q && p.provenance != q.provenance)
  guard (s₄.distance p q Repr.u8.toLayout == some 0)
  guard (s₄.read p Repr.u8).isNone
  let result ← s₄.read q Repr.u8
  let (_, s₅) ← s₄.close q
  let _ ← s₅.release base
  return result

#guard successive == some 42
```

## Arithmetic without access

Pointer arithmetic uses the allocation's bounds; reads use the view's
bounds. Here `p` has a view of the first byte of a four-byte allocation.
It can travel to the one-past address and back, but only the first byte
is readable through that view. Changing its address to match `q` preserves
`p`'s provenance. After `q`'s allocation is freed, a zero offset and a zero distance
still succeed, while a read fails.

```lean
def motion : Option Unit := do
  let bare := Ptr.withoutProvenance 16
  let (base, s₀) ← Heap.reserve {} 16 (bytes 4)
  let (p, s₁) ← s₀.exposeBytes base .exclusive [.data 7]
  let (q, s₂) ← alloc s₁ 32 (bytes 1) [.data 9]
  guard (bare.addrEq p && bare != p)
  guard (s₂.distance bare p (bytes 1) == some 0)
  guard (s₂.distance bare p (bytes 0)).isNone
  guard (s₂.read bare Repr.u8).isNone
  guard (s₂.writeBytes bare [.data 8]).isNone
  guard (s₂.offset bare 1).isNone
  guard (s₂.offset Ptr.null 0 == some Ptr.null)
  guard (Ptr.null.wrappingOffset (-1) == Ptr.withoutProvenance 0xffffffffffffffff)
  guard (s₂.offset p (2^64)).isNone
  guard (p.wrappingOffset (2^64) == p)
  guard (s₂.exposeBytes p .shared [.data 7]).isNone
  let stop ← s₂.offset p 4
  guard (s₂.distance p stop (bytes 2) == some (-2))
  guard (s₂.distance p stop (bytes 3)).isNone
  guard (s₂.distance p q (bytes 1)).isNone
  guard (s₂.offset stop 1).isNone
  guard (s₂.offset p (-1)).isNone
  guard (s₂.read (← s₂.offset stop (-3)) Repr.u8).isNone
  guard (s₂.read (← s₂.offset stop (-4)) Repr.u8 == some 7)
  let outside := p.wrappingOffset 16
  guard (outside == p.withAddr q.address && outside != q)
  guard (s₂.read outside Repr.u8).isNone
  guard (s₂.offset outside (-16)).isNone
  guard (s₂.read (outside.wrappingOffset (-16)) Repr.u8 == some 7)
  let s₃ ← s₂.dealloc q
  guard (s₃.offset q 0 == some q && s₃.distance q q (bytes 1) == some 0)
  guard (s₃.offset q 1).isNone
  guard (s₃.read q Repr.u8).isNone

#guard motion.isSome
```

## Zmij: one buffer, many returned slices

Start with four uninitialized bytes. Write through a moving cursor, then
measure against a new shared exposure and copy the returned slice before
reuse. Compare every prefix against Lean's decimal printer, independently
of the digit writer. The seven-call regression uses 21 distinct views at
one address. After `255` then `7`, the slice contains `7`, while storage
contains `755` followed by an uninitialized byte.

```lean
def decimal (s : Heap) (base : Ptr) (old : List Byte) (n : Nat) :
    Option (List Byte × List Byte × Heap) := do
  guard (n < 256)
  let (p, s₁) ← s.exposeBytes base .exclusive old
  let mut h := s₁
  let mut cursor := p
  for divisor in [100, 10, 1] do
    if n ≥ divisor || divisor == 1 then
      let digit := UInt8.ofNat (48 + n / divisor % 10)
      h ← h.write cursor Repr.u8 digit #v[.data digit] rfl
      cursor ← h.offset cursor 1
  let (current, s₂) ← h.close p
  let (origin, s₃) ← s₂.exposeBytes base .shared current
  guard (s₃.read p Repr.u8).isNone
  let len ← s₃.distance cursor origin Repr.u8.toLayout
  guard (len ≥ 0)
  let (_, s₄) ← s₃.close origin
  let (slice, s₅) ← s₄.exposeBytes base .shared current
  guard (p.addrEq base && origin.addrEq base && slice.addrEq base)
  let startId ← p.provenance
  let originId ← origin.provenance
  let sliceId ← slice.provenance
  guard (s.blocks.size ≤ startId ∧ startId < originId ∧ originId < sliceId)
  let s₆ ← s₅.share slice len.toNat
  guard (s₆.exposeBytes base .exclusive current).isNone
  let copy ← s₆.readBytes slice len.toNat
  guard (copy == ascii (toString n))
  let s₇ ← s₆.endShare slice len.toNat
  let (_, s₈) ← s₇.close slice
  return (copy, current, s₈)

def reuse (values : List Nat) : Option (List (List Byte) × List Byte) := do
  let (buf, s₀) ← Heap.reserve {} 256 (bytes 4)
  let mut h := s₀
  let mut data := List.replicate 4 Byte.uninit
  let mut copies := []
  for n in values do
    let (copy, updated, next) ← decimal h buf data n
    guard (updated == copy ++ data.drop copy.length)
    copies := copy :: copies
    data := updated
    h := next
  guard (h.blocks.size == 1 + 3 * values.length)
  let _ ← h.release buf
  return (copies.reverse, data)

#guard reuse [255, 0] == some ([ascii "255", ascii "0"], ascii "055" ++ [.uninit])
#guard reuse [0,9,10,99,100,255,7] == some
  (["0","9","10","99","100","255","7"].map ascii, ascii "755" ++ [.uninit])
#guard (reuse [0, 255, 10, 9, 99, 100]).isSome
#guard (reuse (List.range 256).reverse).isSome
```

### Ryu: overlapping writes

The digit table is aligned to two bytes so we can copy the pair `17`
from offset two. Writing `e+` **after** the digits produces `e+17` when
the ranges are disjoint and `e+7` when the `+` overwrites the `1`.

```lean
def exponent (overlap : Bool) : Option (List Byte) := do
  let table : Layout := ⟨4, ⟨2, 1, rfl⟩, by decide⟩
  let (base, s₀) ← Heap.reserve {} 16 table
  let (p, s₁) ← s₀.exposeBytes base .shared (ascii "0017")
  let pair ← s₁.offset p 2
  guard (pair.address.toNat % 2 == 0)
  let (q, s₂) ← alloc s₁ 32 (bytes 5) (fill 5 165)
  let start ← s₂.offset q (if overlap then 1 else 2)
  let s₃ ← s₂.copyBytes pair start 2
  let s₄ ← s₃.writeBytes q (ascii "e+")
  s₄.readBytes q 5

#guard exponent true == some (ascii "e+7" ++ fill 2 165)
#guard exponent false == some (ascii "e+17" ++ fill 1 165)

def localCopy (x : Nat) : Option (List Byte × List Byte) := do
  let (p, s₀) ← alloc {} 16 Repr.pointer.toLayout (List.replicate 8 .uninit)
  guard (number (← s₀.readBytes p 8)).isNone
  let s₁ ← s₀.writeBytes p (le 8 x)
  let (a, s₂) ← alloc s₁ 32 (bytes 10) (fill 10 165)
  let (b, s₃) ← alloc s₂ 48 (bytes 7) (fill 7 90)
  let s₄ ← s₃.writeBytes (← s₃.offset a 1) (le 8 x)
  let s₅ ← s₄.copyBytes p (← s₄.offset b 1) 5
  return (← s₅.readBytes a 10, ← s₅.readBytes b 7)

#guard localCopy 0x0123456789abcdef == some
  ([165,239,205,171,137,103,69,35,1,165].map Byte.data,
   [90,239,205,171,137,103,90].map Byte.data)
```

<a id="nested"></a>

## Box → raw → safe middle → raw subslice → safe → raw → Box

Derive the safe reference's pointer from the raw view. Suspend only the middle
twelve bytes. The four-byte child starts at offset three **within** that
slice. Check failure of early return, then write back in reverse order.

```lean
def nested : Option (List Byte) := do
  let (outer, s₀) ← alloc {} 32 (bytes 16) (fill 16 1)
  let p ← s₀.offset outer 2
  let block ← s₀.lookup p 12
  let old ← s₀.readBytes p 12
  guard (old == fill 12 1)
  let s₁ ← s₀.borrow p 12
  let middle ← s₁.locate ⟨some block.root, p.address⟩ (bytes 12) (fill 12 2)
  let part ← s₁.project middle 3 (bytes 4) (fun xs => (xs.drop 3).take 4)
  let (q, s₂) ← s₁.exposeBytes part.ptr .exclusive part.val
  guard (s₂.readBytes p 1).isNone
  guard (s₂.readBytes outer 2 == some (fill 2 1))
  guard (s₂.endBorrow p middle.val).isNone
  guard (s₂.dealloc outer).isNone
  let s₃ ← s₂.writeBytes q (fill 4 3)
  let (child, s₄) ← s₃.close q
  let updated := middle.val.take 3 ++ child ++ (middle.val.drop 7).take 3 ++ fill 2 4
  let s₅ ← s₄.endBorrow p updated
  guard (s₅.endBorrow p updated).isNone
  guard (s₅.readBytes p 12 == some updated)
  let (box, s₆) ← s₅.close outer
  let _ ← s₆.release ⟨some block.root, outer.address⟩
  return box

#guard nested == some ([1,1,2,2,2,3,3,3,3,2,2,2,4,4,1,1].map Byte.data)
```

## In place or distinct

The kernel uses the same operations in both modes. The wrapper supplies
one exclusive view twice, or a reader and a disjoint writer. Equality or
disjointness is a **kernel precondition**: the heap permits individual
accesses to partially overlapping ranges within one writable view.
The kernel reads and writes words explicitly in little-endian byte order.

```lean
def row : Layout := ⟨64, ⟨32, 5, rfl⟩, by decide⟩
def words (xs : List Nat) := xs.flatMap (le 4)
def row15 (n : Nat) := words (List.replicate 15 n ++ [0])

def scale (s : Heap) (src dst : Ptr) (count k : Nat) : Option Heap := do
  if count == 0 then return s
  let a := src.address.toNat
  let b := dst.address.toNat
  let alignment := if count == 1 then 4 else 32
  guard (a % alignment = 0 ∧ b % alignment = 0)
  guard (src = dst ∨ a + 4 * count ≤ b ∨ b + 4 * count ≤ a)
  let mut h := s
  for i in [:count] do
    let x ← number (← h.readBytes (← h.offset src (4*i : Nat)) 4)
    h ← h.writeBytes (← h.offset dst (4*i : Nat)) (le 4 (k*x))
  return h

def rows (inPlace : Bool) : Option (List Byte) := do
  let input := row15 1 ++ row15 4 ++ row15 7
  let layout := row.array 3
  let (base, s₀) ← Heap.reserve {} 32 layout
  let (src, s₁) ← s₀.exposeBytes base (if inPlace then .exclusive else .shared) input
  let (dst, s₂) ← if inPlace then pure (src, s₁) else
    alloc s₁ 224 layout (fill layout.size 0)
  let mut h := s₂
  for (k, r) in [2, 0, 4294967295].zipIdx do
    let off : Int := Int.ofNat (r * row.size)
    h ← scale h (← h.offset src off) (← h.offset dst off) 16 k
  if !inPlace then guard (h.readBytes src layout.size == some input)
  let (out, _) ← h.close dst
  return out

#guard rows true == some (row15 2 ++ row15 0 ++ row15 4294967289)
#guard rows false == rows true
#guard (scale {} Ptr.null Ptr.null 0 7).isSome

def scalar (x k : Nat) : Option Bool := do
  let (p, s₀) ← alloc {} 4 (bytes 4) (le 4 x)
  let (q, s₁) ← alloc s₀ 8 (bytes 4) (fill 4 91)
  let s₂ ← scale s₁ p q 1 k
  guard (s₂.readBytes p 4 == some (le 4 x))
  let s₃ ← scale s₂ p p 1 k
  let expected := some (x*k % 2^32)
  return number (← s₃.readBytes p 4) == expected && number (← s₃.readBytes q 4) == expected

#guard [0,1,17,4294967295,2147483648].all fun x =>
  [0,1,2,19,4294967295].all fun k => scalar x k == some true

def framed : Option (List Byte) := do
  let (p, s₀) ← alloc {} 32 (row.array 4) (row15 91 ++ row15 2 ++ row15 0 ++ row15 93)
  let src ← s₀.offset p 64
  let dst ← s₀.offset p 128
  guard (scale s₀ src (← s₀.offset src 32) 16 7).isNone
  let s₁ ← scale s₀ src dst 16 7
  let s₂ ← scale s₁ dst dst 16 3
  let current ← s₂.readBytes dst 64
  let s₃ ← s₂.borrow dst 64
  guard (s₃.readBytes dst 4).isNone
  let values ← (List.range 16).mapM fun i => number ((current.drop (4*i)).take 4)
  let s₄ ← s₃.endBorrow dst (words (values.map (2 * ·)))
  guard ((← number (← s₄.readBytes dst 4)) == 84)
  return (← s₄.close p).1

#guard framed == some (row15 91 ++ row15 2 ++ row15 84 ++ row15 93)
```

The flat matrix loan spans both rows. Each row has thirteen logical
elements followed by three lanes initialized to zero. Scaling all sixteen
lanes by `17` leaves those zeros intact. The raw caller can read `[1][12]`
again once `endBorrow` returns the updated bytes.

```lean
def matrix : Option (Nat × List Byte) := do
  let lanes := List.replicate 13 5 ++ [0,0,0] ++ List.replicate 13 7 ++ [0,0,0]
  let (p, s₀) ← alloc {} 32 (row.array 2) (words lanes)
  let data ← s₀.readBytes p 128
  let s₁ ← s₀.borrow p 128
  let selected ← s₁.offset p (64 + 4*12)
  guard (s₁.readBytes selected 4).isNone
  let xs ← (List.range 32).mapM fun i => number ((data.drop (4*i)).take 4)
  let s₂ ← s₁.endBorrow p (words (xs.map (17 * ·)))
  let observed ← number (← s₂.readBytes selected 4)
  return (observed, (← s₂.close p).1)

#guard matrix == some (119, words
  (List.replicate 13 85 ++ [0,0,0] ++ List.replicate 13 119 ++ [0,0,0]))
```

## A circular doubly linked list

Each `repr(C)` node occupies 24 bytes: two eight-byte links, a `u32`
payload, and four bytes of trailing padding. The constructor stores two
null pointers. Check that these decode but cannot be dereferenced, then
replace both with self-links at `init`.
Read and replace whole nodes. In the singleton case the two neighbors
are the same node, so the second update must see the first.

```lean
structure Node where
  prev : Ptr
  next : Ptr
  value : Nat

def nodeBytes (n : Node) : List Byte :=
  (Repr.pointerEncoding n.prev).toList ++ (Repr.pointerEncoding n.next).toList ++
    le 4 n.value ++ List.replicate 4 .uninit

def putNode (s : Heap) (p : Ptr) (n : Node) : Option Heap :=
  s.writeBytes p (nodeBytes n)

def getNode (s : Heap) (p : Ptr) : Option Node := do
  let data ← s.readBytes p 24
  let prev ← Repr.pointer.decodeList (data.take 8)
  let next ← Repr.pointer.decodeList ((data.drop 8).take 8)
  let value ← number ((data.drop 16).take 4)
  return ⟨prev, next, value⟩

def newNode (s : Heap) (a : Address) (v : Nat) : Option (Ptr × Heap) := do
  let (p, s₁) ← alloc s a (Repr.pointer.toLayout.array 3) (nodeBytes ⟨Ptr.null, Ptr.null, v⟩)
  let n ← getNode s₁ p
  guard (n.prev == Ptr.null && n.next == Ptr.null && (getNode s₁ n.prev).isNone)
  return (p, ← putNode s₁ p ⟨p, p, v⟩)

def insertAfter (s : Heap) (left p : Ptr) : Option Heap := do
  let l ← getNode s left
  let n ← getNode s p
  let s₁ ← putNode s p ⟨left, l.next, n.value⟩
  let s₂ ← putNode s₁ left { (← getNode s₁ left) with next := p }
  putNode s₂ l.next { (← getNode s₂ l.next) with prev := p }

def unlink (s : Heap) (p : Ptr) : Option Heap := do
  let n ← getNode s p
  let s₁ ← putNode s n.prev { (← getNode s n.prev) with next := n.next }
  let s₂ ← putNode s₁ n.next { (← getNode s₁ n.next) with prev := n.prev }
  putNode s₂ p ⟨p, p, n.value⟩

def walk (s : Heap) (root : Ptr) (count : Nat) (step : Node → Ptr) :
    Option (List Nat) := do
  let mut cursor := root
  let mut values := []
  for _ in [:count] do
    cursor := step (← getNode s cursor)
    guard (cursor != root)
    values := (← getNode s cursor).value :: values
  guard (step (← getNode s cursor) == root)
  return values.reverse

def ring : Option (List Nat) := do
  let (root, s₀) ← newNode {} 32 0
  let (a, s₁) ← newNode s₀ 64 11
  let (b, s₂) ← newNode s₁ 96 22
  let (c, s₃) ← newNode s₂ 128 33
  let s₄ ← insertAfter s₃ root a
  guard (walk s₄ root 1 Node.prev == some [11])
  let s₅ ← insertAfter s₄ a c
  let s₆ ← insertAfter s₅ a b
  guard (walk s₆ root 3 Node.next == some [11,22,33])
  guard (walk s₆ root 3 Node.prev == some [33,22,11])
  let s₇ ← unlink s₆ b
  guard (walk s₇ b 0 Node.next == some [])
  guard (walk s₇ b 0 Node.prev == some [])
  let mut h ← (← unlink s₇ b).dealloc b
  guard (getNode h b).isNone
  guard (h.dealloc b).isNone
  guard (walk h root 2 Node.prev == some [33,11])
  let mut popped := []
  for _ in [:2] do
    let p := (← getNode h root).next
    h ← unlink h p
    popped := (← getNode h p).value :: popped
    h ← h.dealloc p
  guard (walk h root 0 Node.next == some [])
  guard (walk h root 0 Node.prev == some [])
  let final ← h.dealloc root
  guard ([root,a,b,c].all fun p => (final.lookup p).isNone)
  return popped.reverse

#guard ring == some [11,33]
```

## Other boundaries

The empty loan at one-past touches no byte. A shared loan on the left
blocks a write there but not a write on the right. Return the siblings
separately and check an unrelated allocation.

```lean
def siblings : Option (List Byte × UInt8) := do
  let (base, s₀) ← Heap.reserve {} 16 (bytes 4)
  let (other, s₁) ← alloc s₀ 20 (bytes 1) (fill 1 0)
  let (l, s₂) ← s₁.exposeBytes base .exclusive [.data 1, .data 2]
  let (r, s₃) ← s₂.exposeBytes (← s₂.offset base 2) .exclusive [.data 3, .data 4]
  let stop ← s₃.offset r 2
  guard (stop.addrEq other && s₃.distance stop other Repr.u8.toLayout == some 0)
  guard ((s₃.read stop Repr.u8).isNone && s₃.read other Repr.u8 == some 0)
  guard (s₃.distance l stop Repr.u8.toLayout == some (-4))
  let s₄ ← (← s₃.share l 2).share stop 0
  guard (s₄.writeBytes l (fill 1 10)).isNone
  let s₅ ← s₄.writeBytes (← s₄.offset r 1) (fill 1 20)
  let s₆ ← (← s₅.endShare stop 0).endShare l 2
  let s₇ ← (← s₆.writeBytes l (fill 1 10)).writeBytes other (fill 1 99)
  let (left, s₈) ← s₇.close l
  let (right, s₉) ← s₈.close r
  return (left ++ right, ← s₉.read other Repr.u8)

#guard siblings == some ([10,2,3,20].map Byte.data, 99)
```

Copy a stored pointer before and after deallocation. Reading its address
as an integer does not destroy its lanes. Reusing the address does not
make the copy usable again.

```lean
def saved : Option Bool := do
  let (p, s₀) ← alloc {} 16 (bytes 4) (le 4 7)
  let (slot, s₁) ← alloc s₀ 32 (Repr.pointer.toLayout.array 2) (List.replicate 16 .uninit)
  let dst ← s₁.offset slot 8
  let s₂ ← s₁.write slot Repr.pointer p (Repr.pointerEncoding p) rfl
  guard (number (← s₂.readBytes slot 8) == some p.address.toNat)
  let s₃ ← s₂.copyBytes slot dst 8
  let alias ← s₃.read dst Repr.pointer
  let s₄ ← s₃.writeBytes alias (le 4 41)
  guard (s₄.readBytes p 4 == some (le 4 41))
  let s₅ ← (← s₄.dealloc p).writeBytes dst (fill 8 0)
  let (fresh, s₆) ← alloc s₅ 16 (bytes 4) (le 4 99)
  let s₇ ← s₆.copyBytes slot dst 8
  let old ← s₇.read dst Repr.pointer
  return old == p && old.address == fresh.address && (s₇.readBytes old 4).isNone

#guard saved == some true

def padding : Option (List Byte) := do
  let (p, s₀) ← alloc {} 16 (bytes 4) (List.replicate 4 .uninit)
  let q ← s₀.offset p 2
  let s₁ ← s₀.writeBytes p (fill 1 42)
  let s₂ ← s₁.copyBytes p q 2
  guard (s₂.readBytes q 2 == some [.data 42, .uninit])
  let s₃ ← s₂.writeBytes p (fill 2 0)
  let s₄ ← (← s₃.swapBytes p p 2).swapBytes p q 2
  guard (s₄.read (← s₄.offset p 1) Repr.u8).isNone
  return (← s₄.close p).1

#guard padding == some [.data 42, .uninit, .data 0, .data 0]
```

## Preserving partially initialized bytes

[`MaybeUninit`](https://doc.rust-lang.org/std/mem/union.MaybeUninit.html#validity)
preserves non-padding bytes, including provenance. Use a padding-free
`[MaybeUninit<u8>; 9]` containing eight pointer lanes and one uninitialized
byte. `close` returns all nine symbolic bytes to safe code, and `exposeBytes`
opens a new view. The stored pointer keeps its provenance and the ninth
byte stays uninitialized.

Why carry the bytes themselves? For typed reads, `Repr.decode_mono` says
that filling an uninitialized byte preserves any value already decoded.
Here we want to observe precisely which bytes are still uninitialized.
The array has no padding; a by-value
[`transmute`](https://doc.rust-lang.org/std/mem/fn.transmute.html)
may discard padding bytes.

```lean
def snapshot : Option UInt8 := do
  let (target, s₀) ← alloc {} 16 (bytes 1) [.data 42]
  let (base, s₁) ← s₀.reserve 32 (bytes 9)
  let (p, s₂) ← s₁.exposeBytes base .exclusive (List.replicate 9 .uninit)
  let s₃ ← s₂.writeUnaligned p Repr.pointer target (Repr.pointerEncoding target) rfl
  let (raw, s₄) ← s₃.close p
  let (q, s₅) ← s₄.exposeBytes base .shared raw
  let tailByte ← s₅.offset q 8
  guard (s₅.readBytes tailByte 1 == some [.uninit])
  guard (s₅.read tailByte Repr.u8).isNone
  let recovered ← s₅.readUnaligned q Repr.pointer
  guard (recovered == target)
  s₅.read recovered Repr.u8

#guard snapshot == some 42
```

## Where the checks stop

The translation must track **which loan authorizes a view** and **when
that loan may return**. Two counterexamples show why. Both use heap
operations in an order or range that a correct translation must rule out.

**Range.** A one-byte loan authorizes a one-byte child. `project` checks
that bound. Going back to the allocation pointer instead lets the caller
open a two-byte view: the heap sees the allocation's bounds, while the
translation knows the caller is acting on behalf of the narrower loan.

```lean
def widenedChild : Option Bool := do
  let (base, s₀) ← Heap.reserve {} 16 (bytes 2)
  let (p, s₁) ← s₀.exposeBytes base .exclusive [.data 7]
  let s₂ ← s₁.borrow p 1
  let first ← s₂.locate base (bytes 1) (7 : UInt8)
  guard (s₂.project first 0 (bytes 2) id).isNone
  return (s₂.exposeBytes base .exclusive [.data 7, .data 8]).isSome

#guard widenedChild == some true
```

**Return order.** In the [nested example](#nested), the child's raw access
prevents the parent from resuming. Here the child lends out **all** its
bytes, so both views are suspended. The heap accepts either return order.
In the first branch the parent resumes early, writes `9` and closes.
The outstanding child then returns `42` for the same byte. In the second
branch the child finishes first and the parent receives `42`.

```lean
def returnOrder : Option (UInt8 × UInt8 × UInt8) := do
  let (base, s₀) ← Heap.reserve {} 16 (bytes 1)
  let (p, s₁) ← s₀.exposeBytes base .exclusive (fill 1 7)
  let s₂ ← s₁.borrow p 1
  let (q, s₃) ← s₂.exposeBytes base .exclusive (fill 1 7)
  guard (s₃.endBorrow p (fill 1 7)).isNone
  let s₄ ← s₃.borrow q 1
  let early ← s₄.endBorrow p (fill 1 7)
  let changed ← early.writeBytes p (fill 1 9)
  let (parent, closed) ← changed.restore p Repr.u8
  let late ← closed.endBorrow q (fill 1 42)
  let (child, _) ← late.restore q Repr.u8

  let s₅ ← s₄.endBorrow q (fill 1 42)
  let (current, s₆) ← s₅.close q
  let s₇ ← s₆.endBorrow p current
  let (updated, _) ← s₇.restore p Repr.u8
  return (parent.val, child.val, updated.val)

#guard returnOrder == some (9, 42, 42)
```

The caller must retain the matching backward continuation and invoke
it in order. Enforcing that property inside the model would require
tracking which suspended loan authorizes each child; a test for overlapping
active writers is insufficient.

See [Assumptions on the translation](memory-model.md#assumptions-on-the-translation)
for the full division of responsibilities between the heap and its caller.

## Composing loan contracts

This standalone proof uses Aeneas's `step` tactic. The allocation is one
byte at address 16. The proof works for every initial value and every
pair of writes. The three heap descriptions below specify the expected
states after each operation. `checked` turns a rejected operation into
a failure so that each contract must establish success.

```lean step
import Aeneas.Std.Heap.Model
import Aeneas.Tactic.Step
import Aeneas.Std.WP

open Aeneas Aeneas.Std Result
namespace Aeneas.Memory.LoanExample

def checked {α : Type} : Option α → Result α
  | some x => .ok x
  | none => .fail .undef

def block (status : Status) : Block := ⟨0, 16, 1, status⟩
def root := block (.storage true)
def live (x : UInt8) (depth : Nat) :=
  block (.active .exclusive [.shared depth (.data x)])
def parent : Ptr := ⟨some 1, 16⟩
def child : Ptr := ⟨some 2, 16⟩
def suspended (x : UInt8) : Heap :=
  ⟨#[root, block (.active .exclusive [.borrowed]), live x 0]⟩
def resumed (x : UInt8) (depth : Nat) : Heap :=
  ⟨#[root, live x depth, block .retired]⟩

def enter (x : UInt8) : Result (Ptr × Ptr × Heap) := checked do
  let (base, s₀) ← Heap.reserve {} 16 Aeneas.Memory.Repr.u8.toLayout
  let (p, s₁) ← s₀.exposeBytes base .exclusive [.data x]
  let data ← s₁.readBytes p 1
  let s₂ ← s₁.borrow p 1
  let (q, s₃) ← s₂.exposeBytes base .exclusive data
  return (p, q, s₃)

@[step]
theorem enter.spec (x : UInt8) :
    enter x ⦃ p q s₁ => p = parent ∧ q = child ∧ s₁ = suspended x ⦄ := by
  have hr : Heap.reserve {} 16 Aeneas.Memory.Repr.u8.toLayout =
      some (⟨some 0, 16⟩, ⟨#[root]⟩) := by
    simp [Heap.reserve, Aeneas.Memory.Repr.u8, root, block]
  unfold enter
  rw [hr]
  change Result.ok (parent, child, suspended x) ⦃ p q s₁ =>
    p = parent ∧ q = child ∧ s₁ = suspended x ⦄
  simp

theorem blocked (x y : UInt8) :
    (suspended x).endBorrow parent [.data y] = none ∧
    (suspended x).writeBytes (child.withAddr 17) [.data y] = none ∧
    (resumed x 0).endBorrow parent [.data y] = none ∧
    (resumed x 0).endShare parent 1 = none := by
  exact ⟨rfl, rfl, rfl, rfl⟩

def writeBack (p q : Ptr) (s₀ : Heap) (y : UInt8) : Result Heap := checked do
  let s₁ ← s₀.writeBytes q [.data y]
  let (current, s₂) ← s₁.close q
  s₂.endBorrow p current

@[step]
theorem writeBack.spec (x y : UInt8) :
    writeBack parent child (suspended x) y ⦃ s₁ =>
      s₁ = resumed y 0 ⦄ := by
  change Result.ok (resumed y 0) ⦃ s₁ => s₁ = resumed y 0 ⦄
  simp

def lend (p : Ptr) (s₀ : Heap) : Result (List Byte × Heap) := checked do
  let s₁ ← s₀.share p 1
  return (← s₁.readBytes p 1, s₁)

@[step]
theorem lend.spec (y : UInt8) :
    lend parent (resumed y 0) ⦃ data s₁ =>
      data = [Byte.data y] ∧ s₁ = resumed y 1 ∧
      ∀ z : UInt8, s₁.writeBytes parent [.data z] = none ⦄ := by
  change Result.ok ([Byte.data y], resumed y 1) ⦃ data s₁ =>
    data = [Byte.data y] ∧ s₁ = resumed y 1 ∧
    ∀ z : UInt8, s₁.writeBytes parent [.data z] = none ⦄
  simp only [WP.spec_ok]
  exact ⟨rfl, rfl, fun _ => rfl⟩

def finish (p : Ptr) (s₀ : Heap) (z : UInt8) : Result Heap := checked do
  let s₁ ← s₀.endShare p 1
  s₁.writeBytes p [.data z]

@[step]
theorem finish.spec (y z : UInt8) :
    finish parent (resumed y 1) z ⦃ s₁ => s₁ = resumed z 0 ⦄ := by
  change Result.ok (resumed z 0) ⦃ s₁ => s₁ = resumed z 0 ⦄
  simp

def caller (x y z : UInt8) : Result (List Byte × Heap) := do
  let (p, q, s₁) ← enter x
  let s₂ ← writeBack p q s₁ y
  let (copy, s₃) ← lend p s₂
  let s₄ ← finish p s₃ z
  ok (copy, s₄)

theorem caller.spec (x y z : UInt8) :
    caller x y z ⦃ copy s₁ => copy = [Byte.data y] ∧ s₁ = resumed z 0 ⦄ := by
  unfold caller
  step as ⟨p, q, s₁, hp, hq, hs⟩
  rw [hp, hq, hs]
  step as ⟨s₂, h₂⟩
  rw [h₂]
  step as ⟨copy, s₃, hc, h₃, _⟩
  rw [hc, h₃]
  step as ⟨s₄, h₄⟩
  simp [h₄]

end Aeneas.Memory.LoanExample
```

`caller.spec` uses only the four contracts. The copy contains `y`, not
the original `x` or the later `z`. The shared state rejects even a
same-value write. `blocked` also rules out returning the parent with
an active writer, writing one byte past the child and returning either
loan twice on the resulting state.

Each contract establishes the next call's preconditions **on the state just
returned**. `enter` fixes the range and mode; `writeBack` closes the child
before resuming its parent; `finish` follows the last read. The proof covers
this sequence. Since Lean hypotheses remain available after use, the
translation still has to enforce the [loan discipline](#where-the-checks-stop).
For larger heaps, contracts could describe the affected range and state
that everything outside it stays unchanged.
