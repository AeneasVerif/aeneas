//@ [!lean] skip
//@ [lean] known-failure
#![feature(register_tool)]
#![register_tool(verify)]
//! Regression test for https://github.com/AeneasVerif/aeneas/issues/1186.
//!
//! With `--index-to-function-calls`, `rows[0][j]` first borrows `rows`, an array of borrows. Until
//! Charon ends that temporary after its statement, it lives across the loop, and the translation
//! stops with `unsupported nested borrows`. Once it ends after its statement, the loop translates,
//! given the handling of a borrow of a borrow tested in `loop-shared-borrow-of-borrow.rs`.

/// The example of the issue: an array of two slices of `a`, read in a loop.
pub fn array_of_slices(a: &[u16], n: usize) -> u16 {
    let rows: [&[u16]; 2] = [&a[0..n], &a[n..2 * n]];
    let mut acc: u16 = 0;
    for j in 0..n {
        acc = acc.wrapping_add(rows[0][j]).wrapping_add(rows[1][j]);
    }
    acc
}

#[verify::test]
pub fn test_array_of_slices() {
    let a = [1u16, 2, 3, 4];
    assert!(array_of_slices(&a, 0) == 0);
    assert!(array_of_slices(&a, 1) == 3);
    assert!(array_of_slices(&a, 2) == 10);
    let b = [65535u16, 7, 1, 0];
    assert!(array_of_slices(&b, 2) == 7);
    let c = [65535u16, 7, 0, 0];
    assert!(array_of_slices(&c, 2) == 6);
    let d = [1u16, 2, 3, 4, 5, 6];
    assert!(array_of_slices(&d, 3) == 21);
    let e: [u16; 0] = [];
    assert!(array_of_slices(&e, 0) == 0);
}
