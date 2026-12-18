//@ [!lean] skip
//@ [lean] known-failure
//! Instantiating a type parameter with a type which contains mutable borrows.
//!
//! A generic function is translated once, from its uninstantiated signature,
//! in which the type parameters are opaque: it has no backward function for
//! the borrows hidden in its type arguments, and the updates of those borrows
//! are not propagated by its translation. We must report an error rather than
//! generate code which loses those updates.

/// The item is a mutable borrow: the write should reach whatever `I` borrows.
pub fn set_first<'a, I: Iterator<Item = &'a mut u16>>(it: &mut I) {
    if let Some(x) = it.next() {
        *x = 7;
    }
}

/// If the slice is not empty, this must set its first element to 7.
pub fn slice_set_first(s: &mut [u16]) {
    let mut it = s.iter_mut();
    set_first(&mut it);
}
