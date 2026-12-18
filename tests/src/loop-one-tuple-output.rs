//@ [!lean] skip
//@ [lean] known-failure
#![feature(register_tool)]
#![register_tool(verify)]
//! Regression test: a loop whose only output (after filtering) has a tuple type.
//!
//! `filter_loop_useless_inputs_outputs` removes the outputs of a loop which the
//! loop does not change (here `n`, computed from the initial input). If one
//! output remains and its type is a tuple, the arguments of the `break`s are
//! decomposed according to their type, as in `simplify_loop_output_conts`, but
//! `output_tys` of the loop keeps a single element: the analysis of the loop
//! finds one output and two arguments and stops with an internal error.
//!
//! The guards compare the fields one by one: the equality of tuples is opaque
//! in the model, which would make the tests noncomputable.

pub fn by_value(mut acc: (u32, u32), n: u32) -> ((u32, u32), u32) {
    let mut k: u32 = 0;
    while k < n {
        acc = (acc.1, acc.0);
        k += 1;
    }
    (acc, n)
}

pub fn by_mut_ref(r: &mut (u32, u32), n: u32) -> u32 {
    let mut k: u32 = 0;
    while k < n {
        r.0 = k;
        k += 1;
    }
    n
}

pub fn three_fields(mut acc: (u32, u32, u32), n: u32) -> ((u32, u32, u32), u32) {
    let mut k: u32 = 0;
    while k < n {
        acc = (acc.2, acc.0, acc.1);
        k += 1;
    }
    (acc, n)
}

#[verify::test]
pub fn test_by_value() {
    let ((a, b), n) = by_value((1, 2), 3);
    assert!(a == 2 && b == 1 && n == 3);
    let ((a, b), n) = by_value((1, 2), 0);
    assert!(a == 1 && b == 2 && n == 0);
    let ((a, b), n) = by_value((5, 9), 1);
    assert!(a == 9 && b == 5 && n == 1);
    let ((a, b), n) = by_value((5, 9), 2);
    assert!(a == 5 && b == 9 && n == 2);
}

#[verify::test]
pub fn test_by_mut_ref() {
    let mut t = (5, 6);
    let n = by_mut_ref(&mut t, 0);
    assert!(n == 0 && t.0 == 5 && t.1 == 6);
    let n = by_mut_ref(&mut t, 1);
    assert!(n == 1 && t.0 == 0 && t.1 == 6);
    let n = by_mut_ref(&mut t, 2);
    assert!(n == 2 && t.0 == 1 && t.1 == 6);
    let n = by_mut_ref(&mut t, 3);
    assert!(n == 3 && t.0 == 2 && t.1 == 6);
}

#[verify::test]
pub fn test_three_fields() {
    let ((a, b, c), n) = three_fields((1, 2, 3), 1);
    assert!(a == 3 && b == 1 && c == 2 && n == 1);
    let ((a, b, c), n) = three_fields((10, 20, 30), 0);
    assert!(a == 10 && b == 20 && c == 30 && n == 0);
    let ((a, b, c), n) = three_fields((10, 20, 30), 2);
    assert!(a == 20 && b == 30 && c == 10 && n == 2);
}
