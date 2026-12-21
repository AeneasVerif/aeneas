//@ [!lean] skip
//@ [lean] known-failure
#![feature(register_tool)]
#![register_tool(verify)]
//! Regression test for https://github.com/AeneasVerif/aeneas/issues/1513.
//!
//! With `--index-to-function-calls`, `w[i] = x` becomes a borrow of `w`, an `index_mut` call and a
//! write through its result. Until Charon ends these temporaries after the statement, they live
//! to the function's exits, so the `&mut` loan on `w` goes into a later loop, where `w[j]` takes a
//! shared borrow, and the translation stops with `Unimplemented` at the loop's join.

/// The example of the issue: one indexed write, then a loop that reads the array.
pub fn write_then_loop(x: u32) -> u32 {
    let mut w = [0u32; 2];
    w[0] = x;
    let mut s = 0;
    let mut j = 0;
    while j < 2 {
        s += w[j];
        j += 1;
    }
    s
}

fn row(i: usize) -> [u32; 2] {
    [i as u32, 1]
}

/// The shape the issue describes: `w[i] = row(..)` at the top of an outer loop's body, then an
/// inner loop that reads `w[i][j]`. Two elements are read after the loop: one that the loop wrote
/// and one of the row it never writes.
pub fn outer_write_inner_read(n: usize) -> u32 {
    let mut w = [[0u32; 2]; 3];
    let mut s = 0u32;
    let mut i = 0;
    while i < 2 {
        w[i] = row(i + n);
        let mut j = 0;
        while j < 2 {
            s = s.wrapping_add(w[i][j]);
            j += 1;
        }
        i += 1;
    }
    s.wrapping_add(w[0][0]).wrapping_add(w[2][1])
}

#[verify::test]
pub fn test_write_then_loop() {
    assert!(write_then_loop(7) == 7);
    assert!(write_then_loop(0) == 0);
    assert!(write_then_loop(8) == 8);
    assert!(write_then_loop(4294967295) == 4294967295);
}

#[verify::test]
pub fn test_outer_write_inner_read() {
    assert!(outer_write_inner_read(0) == 3);
    assert!(outer_write_inner_read(5) == 18);
    assert!(outer_write_inner_read(2147483648) == 2147483651);
    assert!(outer_write_inner_read(3221225472) == 1073741827);
}
