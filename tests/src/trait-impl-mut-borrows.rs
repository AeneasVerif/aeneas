//@ [!lean] skip
//@ [lean] known-failure
//! Trait implementations for types which contain mutable borrows.
//!
//! The methods of such implementations have backward functions for the
//! borrows contained in the implemented type. The declaration of the trait
//! doesn't have them, because there `Self` is an opaque type: the
//! implementation can't be given the type which the trait declaration expects.
//! We must report an error rather than generate an ill-typed instance.
use std::ops::{Deref, DerefMut};

pub struct Wrapper<'a> {
    pub x: &'a mut u32,
    pub y: &'a mut u32,
}

impl<'a> Deref for Wrapper<'a> {
    type Target = u32;

    fn deref(&self) -> &u32 {
        self.x
    }
}

/// A trait of the standard library.
impl<'a> DerefMut for Wrapper<'a> {
    fn deref_mut(&mut self) -> &mut u32 {
        self.x
    }
}

pub trait Get {
    fn get(&mut self) -> &mut u32;
}

/// A local trait.
impl<'a> Get for Wrapper<'a> {
    fn get(&mut self) -> &mut u32 {
        self.y
    }
}

/// This implementation is fine: no mutable borrows in the implemented type.
impl Get for u32 {
    fn get(&mut self) -> &mut u32 {
        self
    }
}

/// Calling the methods directly is fine.
pub fn incr(w: &mut Wrapper) {
    *w.deref_mut() += 1;
    *w.get() += 1;
}
