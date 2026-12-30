//@ [!lean] skip
//@ [lean] known-failure
//@ charon-args=--opaque=crate::make_s --opaque=crate::bump_s
//! A shared trait object can mutate a hidden mutable borrow through RefCell.

pub trait Tr {
    fn bump(&self);
}

pub struct C<'a>(std::cell::RefCell<&'a mut u32>);

impl Tr for C<'_> {
    fn bump(&self) {
        **self.0.borrow_mut() += 1;
    }
}

pub struct S<'a> {
    pub inner: &'a (dyn Tr + 'a),
}

pub fn make_s<'a>(x: &'a mut u32) -> S<'a> {
    S {
        inner: Box::leak(Box::new(C(std::cell::RefCell::new(x)))),
    }
}

pub fn bump_s(s: &S<'_>) {
    s.inner.bump();
}

pub fn with_bump() -> u32 {
    let mut x = 0;
    let s = make_s(&mut x);
    bump_s(&s);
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
    #[test]
    fn bump_visible_after_drop() {
        assert_eq!(super::with_bump(), 1);
        assert_eq!(super::without_bump(), 0);
    }
}
