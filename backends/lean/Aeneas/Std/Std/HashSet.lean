module
public import Aeneas.Std.Alloc.Alloc
public import Aeneas.Std.WP
public section

namespace Aeneas.Std

/-- Type marker for the default hash builder. Neither operation observes the seed. -/
@[rust_type "std::hash::random::RandomState" (body := .opaque)]
inductive std.hash.random.RandomState where | mk

namespace std.collections.hash.set

/-- Model of `HashSet` (<https://doc.rust-lang.org/std/collections/struct.HashSet.html>).
    Only the entries matter for emptiness. -/
@[rust_type "std::collections::hash::set::HashSet" (body := .opaque)]
structure HashSet (T S A : Type) where
  entries : List T

/-- Model of `HashSet::new` (<https://doc.rust-lang.org/std/collections/struct.HashSet.html#method.new>).
    Assumes successful initialization of the thread-local hash seed. -/
@[expose, rust_fun
  "std::collections::hash::set::{std::collections::hash::set::HashSet<@T, std::hash::random::RandomState, alloc::alloc::Global>}::new"]
def HashSet.new (T : Type) : Result (HashSet T std.hash.random.RandomState alloc.alloc.Global) :=
  .ok ⟨[]⟩

@[step]
theorem HashSet.new.spec (T : Type) : HashSet.new T ⦃ s => s = ⟨[]⟩ ⦄ := by
  simp [new]

/-- Model of `HashSet::is_empty` (<https://doc.rust-lang.org/std/collections/struct.HashSet.html#method.is_empty>). -/
@[expose, rust_fun "std::collections::hash::set::{std::collections::hash::set::HashSet<@T, @S, @A>}::is_empty"]
def HashSet.is_empty {T S A : Type} (s : HashSet T S A) : Result Bool :=
  .ok s.entries.isEmpty

@[step]
theorem HashSet.is_empty.spec {T S A : Type} (s : HashSet T S A) :
    HashSet.is_empty s ⦃ b => b = s.entries.isEmpty ⦄ := by
  simp [is_empty]

end std.collections.hash.set
end Aeneas.Std
