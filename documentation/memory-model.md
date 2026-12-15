# Storage identity without a heap lookup on every safe read

**Keep the location of a place alongside its value. Give raw code a temporary
view of its bytes.** A safe assignment changes the value, not the location.
Ending a view revokes access, not the allocation's lifetime.

This is a standalone Lean model, not a change to Aeneas extraction, its
`Result` monad or the current Rust library models. The Lean examples below
are handwritten counterparts of the Rust examples. They run against the
model; they are not a proof that the compiler produces these translations.
See [longer executable examples](memory-examples.md) for the reusable
formatter, nested mutable views, in-place and disjoint kernels, and a
circular doubly linked list.

Compared with the [earlier byte heap](https://github.com/AeneasVerif/aeneas/pull/1548),
the model uses one untyped `Ptr`, one checked update on byte ranges, and a
finite table whose indices also supply fresh identities. The type and layout
live on the access, not on the pointer. This removes casts from the memory
model without making a misaligned access or an invalid decoding succeed.
`Located` is the information common to safe references and Box pointees,
not a proposal to identify their Rust types or ownership rules.

## Which reference did we select?

```rust
fn observe(a: &u8, b: &u8) -> bool {
    std::ptr::eq(a, b)
}

fn choose(x: u8, flag: bool) -> bool {
    let y = x;
    let b = if flag { &x } else { &y };
    observe(&x, b)
}

fn increment(x: &mut u8) {
    *x = x.wrapping_add(1);
}
```

`choose` returns `flag`, even though both locals have the same value. The
problem is visible in **safe** Rust. In an experimental extraction of the
`u32` version at `36d6d575`, the body reduced to the following (abridged):

```text
let b ← if flag then ok x else ok x
observe (placement.sub 0) (SharedBorrow.mk x) (SharedBorrow.mk b)
```

For fixed placement, `observe` cannot recover the choice. Supplying the
right addresses at each observation requires the caller to reconstruct it.
Instead, choose addresses for the **two locals** once, independently of
`flag`. Carry the selected reference through the branch and the call.

```lean
import Aeneas.Std.Heap.Model
open Aeneas.Memory

abbrev byteLayout := Repr.u8.toLayout
abbrev Ref8 := Located UInt8 byteLayout

def observe (a b : Ref8) : Bool := a.ptr.address == b.ptr.address

def choose (x : UInt8) (flag : Bool) (ax ay : Address) : Option Bool := do
  let (px, s₁) ← Heap.reserve {} ax byteLayout
  let (py, s₂) ← s₁.reserve ay byteLayout
  let rx ← s₂.locate px byteLayout x
  let ry ← s₂.locate py byteLayout x
  return observe rx (if flag then rx else ry)

def increment (x : Ref8) : UInt8 := x.val + 1

#guard choose 7 true 16 17 == some true
#guard choose 7 false 16 17 == some false
#guard choose 7 false 16 16 == none
#guard increment ⟨⟨0, 16⟩, 255, by decide⟩ == 0
```

`reserve` rejects overlapping live storage. The local heap here goes out
of scope with `choose`; no pointer escapes. The cost of tracking identity
is at the owner, not in `observe` or `increment`. `increment` still returns
just the updated value. The caller can use `{ x with val := increment x }`
without changing its pointer or alignment proof.

## A layout is not a codec

`Layout` gives the size in bytes (including trailing padding) and alignment.
`Repr T` extends it with the relation between `T` and its symbolic bytes.
This matters even for a pair of bytes: projecting the second byte needs the
array stride but no encoder for the array.

```rust
#[test]
fn projected_write() {
    let mut a = [7_u8, 7];
    let p = std::ptr::from_mut(&mut a[1]);
    // SAFETY: p is the exclusive pointer to the second byte.
    unsafe { p.write(42) };
    assert_eq!(a, [7, 42]);
}
```

```lean
def projectedWrite : Option (UInt8 × UInt8) := do
  let layout := byteLayout.array 2
  let (base, s₀) ← Heap.reserve {} 16 layout
  let a ← s₀.locate base layout ((7, 7) : UInt8 × UInt8)
  let second ← s₀.project a byteLayout.size byteLayout Prod.snd
  let (p, s₁) ← s₀.expose .exclusive Repr.u8 second #v[.data second.val] rfl
  let s₂ ← s₁.write p Repr.u8 42 #v[.data 42] rfl
  let (updated, s₃) ← s₂.restore p Repr.u8
  guard (updated.ptr == second.ptr)
  guard (s₃.restore p Repr.u8).isNone
  let _ ← s₃.release base
  return (a.val.1, updated.val)

#guard projectedWrite == some (7, 42)
```

`project` checks the immediate parent's bounds and the child's alignment.
The translator supplies the correct offset and value projection (`Prod.snd`
for the second element here). `restore` requires a whole view of the right
size and decodes its **current** contents at the original location. For
partial initialization or observable padding, `close` instead returns the
exact bytes. Neither operation reconstructs ownership from an address.

## Repeated borrows of one buffer

This is the cursor calculation in a decimal formatter, reduced to one
digit. Writing and measuring use different borrows of the same array.

```rust
fn digit(buf: &mut [u8; 4], n: u8) -> usize {
    assert!(n < 10);
    let start = buf.as_mut_ptr();
    // SAFETY: one byte fits and both pointers refer to this unmoved array.
    unsafe {
        start.write(b'0' + n);
        start.add(1).offset_from(buf.as_ptr()) as usize
    }
}

#[test]
fn examples() {
    assert!(choose(7, true));
    assert!(!choose(7, false));
    let mut x = 255;
    increment(&mut x);
    assert_eq!(x, 0);
    let mut buf = *b"abcd";
    assert_eq!(digit(&mut buf, 3), 1);
    assert_eq!(buf, *b"3bcd");
    assert_eq!(digit(&mut buf, 8), 1);
    assert_eq!(buf, *b"8bcd");
}
```

Rather than supply two addresses and assume their equality, pass the
retained place to both exposures. `close` returns the current bytes to
safe code. The snapshot below represents the four array elements.

```lean
def digit (s : Heap) (buf : Ptr) (bytes : List Byte) (n : UInt8) :
    Option (Int × List Byte × Heap) := do
  guard (n < 10 ∧ bytes.length = 4)
  let (start, s₁) ← s.exposeBytes buf .exclusive bytes
  let v := 48 + n
  let s₂ ← s₁.write start Repr.u8 v #v[.data v] rfl
  guard (s₂.restore start Repr.u8).isNone  -- one byte is not the whole view
  let cursor ← s₂.offset start 1
  let (updated, s₃) ← s₂.close start
  let (origin, s₄) ← s₃.exposeBytes buf .shared updated
  guard (s₄.read start Repr.u8).isNone
  let len ← s₄.distance cursor origin byteLayout
  let (_, s₅) ← s₄.close origin
  return (len, updated, s₅)

def twice : Option (Int × UInt8 × Int × List Byte) := do
  let (buf, s₀) ← Heap.reserve {} 16 (byteLayout.array 4)
  let (n, a, s₁) ← digit s₀ buf [.data 97, .data 98, .data 99, .data 100] 3
  let first ← (← a[0]?).numeric
  let (m, b, s₂) ← digit s₁ buf a 8
  let _ ← s₂.release buf
  return (n, first, m, b)

#guard twice == some (1, 51, 1, [.data 56, .data 98, .data 99, .data 100])
```

The first view is retired. Its cursor can still participate in subtraction
because both views belong to one live allocation. It cannot authorize a
read. Equal addresses alone do not establish a common allocation: one
allocation's end may equal another's start.

## What the model checks

[Model.lean](../backends/lean/Aeneas/Std/Heap/Model.lean) uses one array of
records. Indices are never reused. `Ptr` contains a record index (provenance)
and a numerical address. The same untyped pointer works for any access
layout. Three questions have deliberately different answers:

| Question | Evidence |
|---|---|
| Do two thin pointers compare equal? | Same numerical address. |
| Does `Heap.distance` succeed? | Same live root, in bounds or one-past, exact multiple of a positive stride. |
| Can we read or write? | Active view, sufficient range, the access's alignment and per-byte permission; typed reads also require a successful decode. |

A root reserves a range without storing its contents. `locate` pairs a
value with an aligned location; a projection uses the same root and a
checked byte offset. `expose` takes an encoding of that value. `exposeBytes`
also handles uninitialized or partially initialized storage. Opening a new
view chooses a fresh permission index, **not** a fresh address or root.
Copies of a raw pointer keep their index.

An exclusive byte has depth zero. A positive depth permits reads only.
Overlapping readers must agree on the exact symbolic byte. `borrow` suspends
raw access to a range until `endBorrow` restores it; `share` and `endShare`
adjust the depth. Restoration is checked against other active views. Even a
fully suspended view blocks storage release.

```lean
def reborrow : Option UInt8 := do
  let (x, s₀) ← Heap.reserve {} 16 byteLayout
  let (p, s₁) ← s₀.exposeBytes x .exclusive [.data 7]
  guard (s₁.exposeBytes x .shared [.data 7]).isNone
  let s₂ ← s₁.borrow p 1
  guard (s₂.close p).isNone
  guard (s₂.release x).isNone
  let (q, s₃) ← s₂.exposeBytes x .shared [.data 7]
  guard (s₃.exposeBytes x .shared [.data 8]).isNone
  guard (s₃.endBorrow p [.data 7]).isNone  -- q still reads this byte
  guard (s₃.endShare q 1).isNone          -- q cannot become a writer
  let (bytes, s₄) ← s₃.close q
  let s₅ ← s₄.endBorrow p bytes
  s₅.read p Repr.u8

#guard reborrow == some 7
```

Only a full, unaliased allocation can open an owned view. For a Box,
moving the handle keeps the pointee's place; cloning a `Box<u8>` needs
another reservation. `into_raw` corresponds to opening an owned view,
`from_raw` to closing it, **not** to freeing storage. `dealloc` closes an
owned view and releases its root. Address reuse does not revive old pointers.

[Repr.lean](../backends/lean/Aeneas/Std/Heap/Repr.lean) separates admissible
write encodings from readable representations. Decoding may ignore
uninitialized padding, but filling such bytes cannot change a decoded value.
Every pointer byte carries the pointer and a bounded lane index. Only the
complete, ordered encoding decodes as a pointer. Copy and swap preserve
these bytes; writing the same numerical byte as a scalar loses its metadata.
`readUnaligned` and `writeUnaligned` relax only the access check, never
the alignment requirement for a safe reference.

```lean
def overwriteLane : Option Bool := do
  let (slot, s₀) ← Heap.reserve {} 32 (Repr.pointer.toLayout.array 2)
  let (p, s₁) ← s₀.exposeBytes slot .owned (List.replicate 16 .uninit)
  let s₂ ← s₁.write p Repr.pointer p (Repr.pointerEncoding p) rfl
  let q ← s₂.offset p 8
  let s₃ ← s₂.copyBytes p q 8
  guard (s₃.read q Repr.pointer == some p)
  let byte ← s₃.read q Repr.u8
  let s₄ ← s₃.write q Repr.u8 byte #v[.data byte] rfl
  let lost := (s₄.read q Repr.pointer).isNone
  let s₅ ← s₄.dealloc p
  let (fresh, s₆) ← s₅.reserve 32 Repr.pointer.toLayout
  guard (fresh.address == p.address && (s₆.lookup p).isNone)
  return lost

#guard overwriteLane == some true
```

Consider a 16-byte buffer. A ninth byte is in bounds for the buffer but
not for its eight-byte prefix. A pointer stored at offset one fits, but
we cannot form a safe reference to that misaligned field.

```lean
def packed : Option Bool := do
  let word := Repr.pointer.toLayout
  let (base, s₀) ← Heap.reserve {} 32 (word.array 2)
  let first ← s₀.locate base (byteLayout.array 8) (List.replicate 8 Byte.uninit)
  guard (s₀.project first 8 byteLayout (fun bytes => bytes[8]?)).isNone
  let field ← s₀.offset base 1
  guard (s₀.locate field word base).isNone
  let (p, s₁) ← s₀.exposeBytes base .exclusive (List.replicate 16 .uninit)
  let q ← s₁.offset p 1
  let s₂ ← s₁.writeUnaligned q Repr.pointer p (Repr.pointerEncoding p) rfl
  guard (s₂.read q Repr.pointer).isNone
  return (← s₂.readUnaligned q Repr.pointer) == p

#guard packed == some true
```

## Assumptions on the translation

The model checks transitions, not the translation. It assumes the following
interface, independently of how the compiler implements it.

| The translation supplies | Why the heap cannot infer it |
|---|---|
| The target `Layout` at each storage reservation, projection and typed pointer calculation. Pass it for abstract types through generic calls and trait dispatch. Supply field offsets, slice lengths and element strides from that same layout. | A Lean value does not determine its Rust size, padding, field order or alignment. `Layout.array` uses the padded element size. |
| A matching `Repr T` at typed byte boundaries, with the target's validity, initialization and provenance rules. Carry exact snapshots where a value forgets observable bytes. | A codec's Lean laws do not establish Rust layout fidelity. Unaligned access never justifies an unaligned safe reference. |
| One reservation per live addressable storage instance. Preserve it through assignment, reborrowing, joins, calls, loops and backward updates; project within it. Distinguish fresh locals and copies from aliases. | Equal values need not occupy the same place. Repeated observations must not choose new storage. Raw pointer copies retain the same view. |
| The correct access mode, operation order and matching return at the end of each loan. Suspend inaccessible safe values, close children before parents and propagate current contents exactly once. | `Located` is not linear. The heap checks conflicts, not the provenance of a supplied safe snapshot or the lexical authority to restore it. |
| Derive each child from its actual parent, within its range and permissions. Never synthesize a view ID from an address or a table index. | A root identifies storage, not authority over all of it. `exposeBytes` checks allocation bounds, not which suspended loan authorized the exposure. |
| Ownership and lifetime events, including actual drop. Only the owner can request `.owned` or `release`; a field at offset zero does not inherit ownership. | Bounds alone cannot distinguish a full-sized field from an owner, nor a Box move from deallocation. |

For example, after `projectedWrite` restores `42`, Lean still has the old
`second` containing `7`. Re-exposing that stale value with a fresh encoding
would pass the heap checks once all views have closed. The backward update
must replace it. Keeping a canonical copy of every safe value in the heap
would make that check possible, but would also require synchronizing every
safe update with memory.

`none` rejects this candidate transition. It is neither an OOM exception nor
by itself evidence of Rust undefined behavior. A semantics that chooses
placements and encodings must account for all admissible choices and show
that feasible executions exist. An inconsistent placement is not permission
to discard a run as allocator failure.

Two distinctions matter when mapping these operations to Rust:

- `Heap.distance` is stricter than [`offset_from`](https://doc.rust-lang.org/std/primitive.pointer.html#method.offset_from).
  For non-zero-sized elements, Rust permits **equal addresses** even
  without a common allocation. Likewise, a zero-byte
  [`offset`](https://doc.rust-lang.org/std/primitive.pointer.html#method.offset)
  need not consult a live allocation. Neither exception grants access.
- A new pointer need not mean a new view. Repeated
  [`Vec::as_mut_ptr`](https://doc.rust-lang.org/std/vec/struct.Vec.html#method.as_mut_ptr)
  calls can leave both pointers usable. Keep a common active view in that
  case; retiring it on the second call would incorrectly revoke the first.

The model fixes 64-bit little-endian thin pointers. Typed zero-sized
accesses, exposed-provenance reconstruction, arbitrary allocator layouts,
interior mutability and unwinding are outside its scope. A mutable byte
loan across pointer lanes needs write history: an unchanged value does
not tell us whether a scalar write occurred. Use symbolic snapshots,
not a value-only round trip, for that case.

## Running the examples

From `backends/lean`, with the pinned Lean toolchain and `rustc`, run the
blocks in order. No generated files or changes to the default imports are
needed.

```sh
set -eu
out=$(mktemp -d)
export LEAN_PATH="$out"
mkdir -p "$out/Aeneas/Std/Heap"
for name in Repr Model; do
  lean -o "$out/Aeneas/Std/Heap/$name.olean" "Aeneas/Std/Heap/$name.lean"
done
for doc in ../../documentation/memory-model.md ../../documentation/memory-examples.md; do
  awk '/^```lean$/{p=1;next} /^```$/{p=0} p' "$doc" > "$out/Examples.lean"
  lean "$out/Examples.lean"
done
awk '/^```rust$/{p=1;next} /^```$/{p=0} p' ../../documentation/memory-model.md > "$out/examples.rs"
rustc --edition=2021 --test "$out/examples.rs" -o "$out/examples"
"$out/examples"
```

## Open design questions

1. **Who enforces loan return order?** The heap checks byte permissions;
   the translation must pair each loan with its backward continuation.
   [A fully suspended child](memory-examples.md#where-the-checks-stop)
   shows why checking for conflicting accesses alone is insufficient.
   Should the heap also record which loan authorized each child, and
   check the range and permissions it inherits?
2. **Who prevents stale snapshots?** Returning current bytes keeps ordinary
   safe updates functional, but does not invalidate old Lean values. Is a
   translation invariant enough, or should the model track which version
   of a place may next be exposed?
3. **What must generic code carry?** We pass `Layout` for placement and
   stride, and require `Repr T` only at typed byte boundaries. Are separate
   field offsets and projection functions sufficient, or should their
   agreement with the enclosing representation be part of the interface?
