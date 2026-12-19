//@ [!lean] skip
//! Which of `eq` and `ne` the standard library calls. An implementation whose `ne` isn't `!eq`, or
//! whose `eq` isn't symmetric, breaks the contract of `PartialEq`, but it is safe code and the
//! result is deterministic: `Vec == Vec` is `self[..] == other[..]`, which compares the elements
//! with `ne`; `Box != Box` forwards to the contents' `ne`; and `slice.contains(x)` evaluates
//! `*y == *x` for the elements `y`. The expected values come from a native run.
#![feature(register_tool)]
#![register_tool(verify)]

/// `ne` always answers `true`
pub struct Odd(pub u32);
impl PartialEq for Odd {
    fn eq(&self, o: &Odd) -> bool {
        self.0 == o.0
    }
    fn ne(&self, _o: &Odd) -> bool {
        true
    }
}

/// `ne` always answers `false`
pub struct Never(pub u32);
impl PartialEq for Never {
    fn eq(&self, o: &Never) -> bool {
        self.0 == o.0
    }
    fn ne(&self, _o: &Never) -> bool {
        false
    }
}

/// `eq` isn't symmetric
pub struct Le(pub u32);
impl PartialEq for Le {
    fn eq(&self, o: &Le) -> bool {
        self.0 <= o.0
    }
}

pub fn vec_eq<T: PartialEq>(x: T, y: T) -> bool {
    let mut v = Vec::new();
    v.push(x);
    let mut w = Vec::new();
    w.push(y);
    v == w
}

pub fn vec_ne<T: PartialEq>(x: T, y: T) -> bool {
    let mut v = Vec::new();
    v.push(x);
    let mut w = Vec::new();
    w.push(y);
    v != w
}

#[verify::test]
fn vec_calls_ne() {
    assert!(!vec_eq(Odd(1), Odd(1)));
    assert!(vec_ne(Odd(1), Odd(1)));
    assert!(vec_eq(Never(1), Never(2)));
    assert!(!vec_ne(Never(1), Never(2)));
    // No override: as usual
    assert!(vec_eq(1u32, 1u32));
    assert!(!vec_eq(1u32, 2u32));
    assert!(vec_ne(1u32, 2u32));
}

#[verify::test]
fn vec_lengths() {
    // No element is compared if the lengths differ, or if there are none
    let mut v = Vec::new();
    v.push(Never(1));
    let w: Vec<Never> = Vec::new();
    assert!(v != w);
    assert!(!(v == w));
    let e1: Vec<Odd> = Vec::new();
    let e2: Vec<Odd> = Vec::new();
    assert!(e1 == e2);
}

pub fn generic_ne<T: PartialEq>(x: T, y: T) -> bool {
    x != y
}

#[verify::test]
fn box_forwards_ne() {
    assert!(Box::new(Odd(1)) == Box::new(Odd(1)));
    assert!(Box::new(Odd(1)) != Box::new(Odd(1)));
    assert!(!(Box::new(Never(1)) != Box::new(Never(2))));
}

#[verify::test]
fn box_forwards_ne_generic() {
    assert!(generic_ne(Box::new(Odd(1)), Box::new(Odd(1))));
    assert!(!generic_ne(Box::new(Never(1)), Box::new(Never(2))));
}

#[verify::test]
fn slice_and_array_call_ne() {
    let a = [Odd(1), Odd(2)];
    let b = [Odd(1), Odd(2)];
    assert!(!(a == b));
    assert!(a != b);
    let s: &[Never] = &[Never(1)];
    let t: &[Never] = &[Never(2)];
    assert!(s == t);
    assert!(!(s != t));
}

#[verify::test]
fn contains_order() {
    let s: &[Le] = &[Le(3), Le(5)];
    assert!(s.contains(&Le(4))); // 3 <= 4
    assert!(!s.contains(&Le(2)));
    assert!(s.contains(&Le(9)));
}
