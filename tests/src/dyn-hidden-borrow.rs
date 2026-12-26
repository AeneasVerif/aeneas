//@ [!lean] skip
//@ [lean] known-failure
//@ charon-args=--opaque=crate::put --opaque=crate::bump
//! A trait object can hide a mutable borrow. Aeneas ignores the lifetimes of trait objects, so it
//! must reject a signature which lets a function move a mutable borrow from its inputs into a
//! trait object: the borrow would have no backward value.
//!
//! `put` is such a function. `x` stays borrowed through `slot` after the call, and `bump` changes
//! it: after `with_bump`, `x` is 1, and after `without_bump`, `x` is 0.

pub trait Tr {
    fn bump(&mut self);
}

pub struct C<'a>(&'a mut u32);

impl<'a> Tr for C<'a> {
    fn bump(&mut self) {
        *self.0 += 1;
    }
}

/// Opaque: stores the borrow `x` in the trait object of `slot`.
pub fn put<'s, 'a>(slot: &'s mut Box<dyn Tr + 'a>, x: &'a mut u32) {
    *slot = Box::new(C(x));
}

/// Opaque: changes `x` through the trait object.
pub fn bump(slot: &mut Box<dyn Tr + '_>) {
    slot.bump()
}

pub fn with_bump<'s, 'a>(slot: &'s mut Box<dyn Tr + 'a>, x: &'a mut u32) {
    put(slot, x);
    bump(slot);
}

pub fn without_bump<'s, 'a>(slot: &'s mut Box<dyn Tr + 'a>, x: &'a mut u32) {
    put(slot, x);
}

#[cfg(test)]
mod tests {
    use super::*;

    struct Nop;

    impl Tr for Nop {
        fn bump(&mut self) {}
    }

    #[test]
    fn hidden_borrow() {
        let mut x = 0;
        let mut slot: Box<dyn Tr + '_> = Box::new(Nop);
        with_bump(&mut slot, &mut x);
        drop(slot);
        assert_eq!(x, 1);

        let mut y = 0;
        let mut slot: Box<dyn Tr + '_> = Box::new(Nop);
        without_bump(&mut slot, &mut y);
        drop(slot);
        assert_eq!(y, 0);
    }
}
