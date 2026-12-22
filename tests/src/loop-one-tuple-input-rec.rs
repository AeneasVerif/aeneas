//@ [!lean] skip
//@ [lean] aeneas-args=-loops-to-rec
//@ [lean] known-failure
#![feature(register_tool)]
#![register_tool(verify)]
//! Regression test: a loop whose only input has a tuple type, translated to a recursive function.
//!
//! The same functions as `loop-one-tuple-input.rs`: with `-loops-to-rec` the `continue` becomes a
//! call of the loop function, and its arguments are those of the decomposition.
//!
//! The arguments of a `continue` are decomposed by their type
//! (`opt_destruct_loop_result_decompose_outputs`). When the loop has a single input and that
//! input is a tuple, the decomposition gives one element per field while the loop has one input:
//! the analysis of the loop (`compute_loop_input_output_rel`) finds one input and two arguments
//! and stops with an internal error. The loop has a single input from the start (`by_value`,
//! `by_mut_ref`), or it has one after `filter_loop_useless_inputs_outputs` removes the inputs the
//! loop does not change (`k` in `filtered_by_value`, `filtered_by_mut_ref`). The input can also
//! be a nested tuple (`nested`), or come from a call (`by_call`), which the decomposition binds
//! with a `let`.
//!
//! The guards compare the fields one by one: the equality of tuples is opaque in the model,
//! which would make the tests noncomputable.

pub fn by_value(mut acc: (u32, u32)) -> (u32, u32) {
    while acc.0 < 4 {
        acc = (acc.0 + 1, acc.1);
    }
    acc
}

pub fn by_mut_ref(r: &mut (u32, u32)) {
    while r.0 < 4 {
        r.0 += 1;
    }
}

pub fn filtered_by_value(mut acc: (u32, u32), x: u32) -> ((u32, u32), u32) {
    let k: u32 = 4;
    while acc.0 < k {
        acc = (acc.0 + 1, acc.1);
    }
    (acc, x)
}

pub fn filtered_by_mut_ref(r: &mut (u32, u32), x: u32) -> u32 {
    let k: u32 = 4;
    while r.0 < k {
        r.0 += 1;
    }
    x
}

pub fn nested(mut acc: ((u32, u32), u32)) -> ((u32, u32), u32) {
    while acc.1 < 4 {
        acc = ((acc.0 .1, acc.0 .0), acc.1 + 1);
    }
    acc
}

fn step(t: (u32, u32)) -> (u32, u32) {
    (t.0 + 1, t.1)
}

pub fn by_call(mut acc: (u32, u32)) -> (u32, u32) {
    while acc.0 < 4 {
        acc = step(acc);
    }
    acc
}

#[verify::test]
pub fn test_by_value() {
    let (a, b) = by_value((0, 8));
    assert!(a == 4 && b == 8);
    let (a, b) = by_value((1, 7));
    assert!(a == 4 && b == 7);
    let (a, b) = by_value((5, 7));
    assert!(a == 5 && b == 7);
    let (a, b) = by_value((9, 8));
    assert!(a == 9 && b == 8);
}

#[verify::test]
pub fn test_by_mut_ref() {
    let mut t = (0, 7);
    by_mut_ref(&mut t);
    assert!(t.0 == 4 && t.1 == 7);
    let mut t = (1, 8);
    by_mut_ref(&mut t);
    assert!(t.0 == 4 && t.1 == 8);
    let mut t = (5, 7);
    by_mut_ref(&mut t);
    assert!(t.0 == 5 && t.1 == 7);
}

#[verify::test]
pub fn test_filtered_by_value() {
    let ((a, b), x) = filtered_by_value((2, 7), 5);
    assert!(a == 4 && b == 7 && x == 5);
    let ((a, b), x) = filtered_by_value((3, 8), 6);
    assert!(a == 4 && b == 8 && x == 6);
    let ((a, b), x) = filtered_by_value((5, 7), 5);
    assert!(a == 5 && b == 7 && x == 5);
}

#[verify::test]
pub fn test_filtered_by_mut_ref() {
    let mut t = (0, 7);
    let x = filtered_by_mut_ref(&mut t, 5);
    assert!(x == 5 && t.0 == 4 && t.1 == 7);
    let mut t = (1, 8);
    let x = filtered_by_mut_ref(&mut t, 6);
    assert!(x == 6 && t.0 == 4 && t.1 == 8);
    let mut t = (5, 7);
    let x = filtered_by_mut_ref(&mut t, 5);
    assert!(x == 5 && t.0 == 5 && t.1 == 7);
}

#[verify::test]
pub fn test_nested() {
    let ((a, b), c) = nested(((1, 2), 0));
    assert!(a == 1 && b == 2 && c == 4);
    let ((a, b), c) = nested(((1, 2), 1));
    assert!(a == 2 && b == 1 && c == 4);
    let ((a, b), c) = nested(((3, 9), 3));
    assert!(a == 9 && b == 3 && c == 4);
    let ((a, b), c) = nested(((3, 9), 5));
    assert!(a == 3 && b == 9 && c == 5);
}

#[verify::test]
pub fn test_by_call() {
    let (a, b) = by_call((0, 8));
    assert!(a == 4 && b == 8);
    let (a, b) = by_call((1, 7));
    assert!(a == 4 && b == 7);
    let (a, b) = by_call((5, 7));
    assert!(a == 5 && b == 7);
}
