/- `alloc::vec::into_iter` -/
module
public import Aeneas.Std.Core.Iter
public import Aeneas.Std.Alloc.Vec
public section

namespace Aeneas.Std

open Result

@[expose, rust_type "alloc::vec::into_iter::IntoIter" (keepParams := [true, false])]
def alloc.vec.into_iter.IntoIter (T : Type u) : Type u := alloc.vec.Vec T

@[expose, rust_fun
  "alloc::vec::into_iter::{core::iter::traits::iterator::Iterator<alloc::vec::into_iter::IntoIter<@T, @A>, @T>}::next"
  (keepParams := [true, false])]
def alloc.vec.into_iter.IteratorIntoIter.next {T : Type _} (it: alloc.vec.into_iter.IntoIter T) :
  Result ((Option T) × (alloc.vec.into_iter.IntoIter T)) :=
  match h : it.val with
  | []  => ok (none, it)
  | hd :: tl => ok (hd, .from tl (by grind) )

@[reducible, rust_trait_impl
  "core::iter::traits::iterator::Iterator<alloc::vec::into_iter::IntoIter<@T, @A>, @T>"
  (keepParams := [true, false])]
impl_def core.iter.traits.iterator.IteratorVecIntoIter (T : Type _) :
  core.iter.traits.iterator.Iterator (alloc.vec.into_iter.IntoIter T) T := {
  next := alloc.vec.into_iter.IteratorIntoIter.next
  step_by := core.iter.traits.iterator.Iterator.step_by.trait_default
    (core.iter.traits.iterator.IteratorVecIntoIter T)
  enumerate := core.iter.traits.iterator.Iterator.enumerate.trait_default
    (core.iter.traits.iterator.IteratorVecIntoIter T)
  take := core.iter.traits.iterator.Iterator.take.trait_default
    (core.iter.traits.iterator.IteratorVecIntoIter T)
}

@[expose, rust_fun
  "alloc::vec::{core::iter::traits::collect::IntoIterator<alloc::vec::Vec<@T>, @T, alloc::vec::into_iter::IntoIter<@T, @A>>}::into_iter"
  (keepParams := [true, false])]
def alloc.vec.IntoIteratorVec.into_iter {T : Type _} (v: alloc.vec.Vec T) : Result (alloc.vec.into_iter.IntoIter T) := ok v

@[expose, reducible, rust_trait_impl
  "core::iter::traits::collect::IntoIterator<alloc::vec::Vec<@T>, @T, alloc::vec::into_iter::IntoIter<@T, @A>>"
  (keepParams := [true, false])]
def core.iter.traits.collect.IntoIteratorVec (T : Type _) :
  core.iter.traits.collect.IntoIterator (alloc.vec.Vec T) T
  (alloc.vec.into_iter.IntoIter T) := {
  iteratorInst := core.iter.traits.iterator.IteratorVecIntoIter T
  into_iter := alloc.vec.IntoIteratorVec.into_iter
}

/-- Iterate and collect elements into a list -/
@[expose] def alloc.vec.FromIteratorVec.iterToList
    {T : Type _} {IntoIter : Type _}
    (iterInst : core.iter.traits.iterator.Iterator IntoIter T)
    (iter : IntoIter) (acc : List T) : Result (List T) := do
  let (opt, iter) ← iterInst.next iter
  match opt with
  | none => .ok acc.reverse
  | some item => alloc.vec.FromIteratorVec.iterToList iterInst iter (item :: acc)
partial_fixpoint

/-- One-step unfolding equation for `alloc.vec.FromIteratorVec.iterToList`. -/
theorem alloc.vec.FromIteratorVec.iterToList_eq
    {T : Type _} {IntoIter : Type _}
    (iterInst : core.iter.traits.iterator.Iterator IntoIter T)
    (iter : IntoIter) (acc : List T) :
    alloc.vec.FromIteratorVec.iterToList iterInst iter acc = (do
      let (opt, iter) ← iterInst.next iter
      match opt with
      | none => .ok acc.reverse
      | some item => alloc.vec.FromIteratorVec.iterToList iterInst iter (item :: acc)) :=
  alloc.vec.FromIteratorVec.iterToList.eq_1 iterInst iter acc

@[expose, rust_fun
  "alloc::vec::{core::iter::traits::collect::FromIterator<alloc::vec::Vec<@T>, @T>}::from_iter"]
def alloc.vec.FromIteratorVec.from_iter
  {T : Type _} {I : Type _} {IntoIter : Type _}
  (IntoIteratorInst : core.iter.traits.collect.IntoIterator I T IntoIter) :
  I → Result (alloc.vec.Vec T) :=
  fun input => do
    let iter ← IntoIteratorInst.into_iter input
    let list ← alloc.vec.FromIteratorVec.iterToList IntoIteratorInst.iteratorInst iter []
    if h : list.length ≤ Usize.max then .ok (.from list h)
    else .fail .panic

@[expose, reducible, rust_trait_impl
  "core::iter::traits::collect::FromIterator<alloc::vec::Vec<@T>, @T>"]
def core.iter.traits.collect.FromIteratorVec (T : Type _) :
  core.iter.traits.collect.FromIterator (alloc.vec.Vec T) T := {
  from_iter := fun {I : Type} {IntoIter : Type}
    (IntoIteratorInst : core.iter.traits.collect.IntoIterator I T IntoIter) =>
    alloc.vec.FromIteratorVec.from_iter IntoIteratorInst
}

@[expose, rust_fun
  "alloc::vec::into_iter::{core::iter::traits::iterator::Iterator<alloc::vec::into_iter::IntoIter<@T, @A>, @T>}::map"]
def alloc.vec.into_iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.map
  {T : Type _} {A : Type _} {F : Type _}
  (_FnMutInst : core.ops.function.FnMut F T A) :
  alloc.vec.into_iter.IntoIter T → F →
  Result (core.iter.adapters.map.Map (alloc.vec.into_iter.IntoIter T) F) :=
  fun it f => .ok ⟨ it, f ⟩

end Aeneas.Std
