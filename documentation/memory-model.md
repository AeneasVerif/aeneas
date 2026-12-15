# Storage identity without a heap lookup on every safe read

**Keep the location of a place alongside its value. Give raw code a temporary
view of its bytes.** A safe assignment changes the value, not the location.
Ending a view revokes access, not the allocation's lifetime.

This is a standalone Lean model, not a change to Aeneas extraction, its
`Result` monad or the current Rust library models. The Lean examples below
are handwritten counterparts of the Rust examples. They run against the
model; they are not a proof that the compiler produces these translations.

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

abbrev Ref8 := Located UInt8 Repr.u8.align

def observe (a b : Ref8) : Bool := a.ptr.address == b.ptr.address

def choose (x : UInt8) (flag : Bool) (ax ay : Address) : Option Bool := do
  let (px, s₁) ← Heap.reserve {} ax 1 Repr.u8.align
  let (py, s₂) ← s₁.reserve ay 1 Repr.u8.align
  let rx ← s₂.locate px Repr.u8 x
  let ry ← s₂.locate py Repr.u8 x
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
  let cursor ← s₂.offset start 1
  let (updated, s₃) ← s₂.close start
  let (origin, s₄) ← s₃.exposeBytes buf .shared updated
  guard (s₄.read start Repr.u8).isNone
  let len ← s₄.distance cursor origin 1
  let (_, s₅) ← s₄.close origin
  return (len, updated, s₅)

def twice : Option (Int × UInt8 × Int × List Byte) := do
  let (buf, s₀) ← Heap.reserve {} 16 4 Repr.u8.align
  let (n, a, s₁) ← digit s₀ buf [.data 97, .data 98, .data 99, .data 100] 3
  let first ← (← a[0]?).numeric
  let (m, b, s₂) ← digit s₁ buf a 8
  let _ ← s₂.release buf
  return (n, first, m, b)

#guard twice == some (1, 51, 1, [.data 56, .data 98, .data 99, .data 100])
```

The first view is retired. Its cursor can still participate in subtraction
because both views belong to one live allocation. It cannot authorize a
read. Address equality alone would be too weak: one allocation's end may
equal another's start.

## What the model checks

[Model.lean](../backends/lean/Aeneas/Std/Heap/Model.lean) uses one array of
records. Indices are never reused. `Ptr` contains a record index (provenance)
and a numerical address. The same untyped pointer works for any access
layout. Three questions have deliberately different answers:

| Question | Evidence |
|---|---|
| Do two thin pointers compare equal? | Same numerical address. |
| Can we subtract them? | Same live root, in bounds or one-past, exact multiple of a positive stride. |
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
  let (x, s₀) ← Heap.reserve {} 16 1 Repr.u8.align
  let (p, s₁) ← s₀.exposeBytes x .exclusive [.data 7]
  let s₂ ← s₁.borrow p 1
  let (q, s₃) ← s₂.exposeBytes x .shared [.data 7]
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
  let (slot, s₀) ← Heap.reserve {} 32 16 Repr.pointer.align
  let (p, s₁) ← s₀.exposeBytes slot .owned (List.replicate 16 .uninit)
  let s₂ ← s₁.write p Repr.pointer p (Repr.pointerEncoding p) rfl
  let q ← s₂.offset p 8
  let s₃ ← s₂.copyBytes p q 8
  guard (s₃.read q Repr.pointer == some p)
  let byte ← s₃.read q Repr.u8
  let s₄ ← s₃.write q Repr.u8 byte #v[.data byte] rfl
  let lost := (s₄.read q Repr.pointer).isNone
  let _ ← s₄.dealloc p
  return lost

#guard overwriteLane == some true
```

## Boundary with the translation

- These are **checked transitions**, not a Rust interpreter. `none` rejects
  this candidate transition, not necessarily the Rust program. In particular
  it is neither an OOM exception nor evidence of undefined behavior. The
  examples exhibit successful choices, not universal correctness.
- The caller must supply a calibrated layout, a valid encoding or justified
  snapshot, and the authority to create, suspend and return views. A
  `Located` value is not a linear capability. No check on bytes alone can
  ensure that a suspended parent is not used, that a return matches its
  loan, or that an old safe snapshot is not supplied again. The translator
  and its proofs must establish these facts, including through joins and
  backward functions.
- A reservation records the whole allocation. Field selection and subslicing
  must respect the parent place's bounds, not just the allocation's. A field
  at offset zero does not inherit ownership. Only the owner may request
  `.owned` or `release`. The translation must also decide when to end a
  storage lifetime, including after a Box move or drop.
- The model fixes 64-bit little-endian thin pointers. Typed zero-sized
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
doc=../../documentation/memory-model.md
awk '/^```lean$/{p=1;next} /^```$/{p=0} p' "$doc" > "$out/Examples.lean"
awk '/^```rust$/{p=1;next} /^```$/{p=0} p' "$doc" > "$out/examples.rs"
lean "$out/Examples.lean"
rustc --edition=2021 --test "$out/examples.rs" -o "$out/examples"
"$out/examples"
```
