//@ [!lean] skip
//@ [lean] subdir=AssertKnownCondition
//! Assertions whose condition is known when Aeneas evaluates them: `assert!(false)`, or a
//! `matches!` on values built in the same function. The operand of the assertion is moved, and
//! it used to be evaluated a second time when its value was a literal ("There should be no
//! bottoms in the value").
//!
//! The functions which panic are checked in `tests/lean/AssertKnownCondition/Properties.lean`.
#![feature(register_tool)]
#![register_tool(verify)]

pub struct W<T> {
    pub x: T,
    pub n: u32,
}

pub fn dec<T>(w: W<T>) -> Result<W<T>, u8> {
    if w.n == 0 {
        Err(0)
    } else {
        Ok(W { x: w.x, n: w.n - 1 })
    }
}

#[verify::test]
pub fn literal_true() {
    assert!(true);
}

pub fn literal_false() {
    assert!(false);
}

pub fn literal_false_if(b: bool) -> u32 {
    if b {
        assert!(false);
    }
    3
}

/// All the paths panic
pub fn always_false(b: bool) -> u32 {
    if b {
        assert!(false);
    } else {
        assert!(!true);
    }
    3
}

/// The code after the failed assertion is not reached
pub fn false_after_write(x: &mut u32, b: bool) {
    *x = 1;
    if b {
        assert!(false);
        *x = 2;
    }
}

/// Panics if `n > 0`
pub fn loop_false(n: u32) -> u32 {
    let mut i = 0;
    while i < n {
        assert!(false);
        i += 1;
    }
    i
}

pub fn loop_true(n: u32) -> u32 {
    let mut i = 0;
    while i < n {
        assert!(true);
        i += 1;
    }
    i
}

#[verify::test]
pub fn test_loops() {
    assert!(loop_false(0) == 0);
    assert!(loop_true(4) == 4);
}

#[verify::test]
pub fn matches_ref_literal() {
    let x = 12;
    let o = Some(&x);
    assert!(matches!(o, Some(&12)));
    assert!(!matches!(o, Some(&13)));
    let o: Option<&u32> = None;
    assert!(!matches!(o, Some(&12)));
}

pub fn matches_ref_literal_wrong() {
    let x = 12;
    let o = Some(&x);
    assert!(matches!(o, Some(&13)));
}

#[verify::test]
pub fn matches_struct_literal() {
    let r: Result<W<u32>, u8> = Ok(W { x: 7, n: 2 });
    assert!(matches!(r, Ok(W { x: 7, n: 2 })));
    assert!(!matches!(r, Err(_)));
    assert!(matches!(dec(W { x: 7u32, n: 0 }), Err(0)));
}

/// One arm checks the fields of the matched value, the other one always panics
pub fn check_fields(r: Result<W<u32>, u8>) {
    match r {
        Ok(w) => assert!(w.x == 7 && w.n == 1),
        Err(_) => assert!(false),
    }
}

#[verify::test]
pub fn fields() {
    match dec(W { x: 7u32, n: 2 }) {
        Ok(w) => assert!(w.x == 7 && w.n == 1),
        Err(_) => assert!(false),
    }
    check_fields(dec(W { x: 7, n: 2 }));
}
