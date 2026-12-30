//@ [!lean] skip
//@ [lean] known-failure
//@ charon-args=--opaque=crate::make_s --opaque=crate::bump_s
//! A trait object stored in a field can hide a mutable borrow. The object must
//! not be translated as a value with no backward function for that borrow.

pub trait Tr {
    fn bump(&mut self);
}

pub struct C<'a>(&'a mut u32);

impl Tr for C<'_> {
    fn bump(&mut self) {
        *self.0 += 1;
    }
}

pub struct S<'a> {
    pub inner: Box<dyn Tr + 'a>,
}

/// Opaque: moves the mutable borrow of `x` into `S`.
pub fn make_s<'a>(x: &'a mut u32) -> S<'a> {
    S {
        inner: Box::new(C(x)),
    }
}

/// Opaque: changes `x` through the object stored in `S`.
pub fn bump_s(s: &mut S<'_>) {
    s.inner.bump();
}

pub fn with_bump() -> u32 {
    let mut x = 0;
    let mut s = make_s(&mut x);
    bump_s(&mut s);
    drop(s);
    x
}

pub fn without_bump() -> u32 {
    let mut x = 0;
    let s = make_s(&mut x);
    drop(s);
    x
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hidden_borrow_changes_result() {
        assert_eq!(with_bump(), 1);
        assert_eq!(without_bump(), 0);
    }
}
