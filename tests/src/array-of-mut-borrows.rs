//@ [!lean] skip
//@ [lean] known-failure
#![feature(register_tool)]
#![register_tool(verify)]
//! Arrays of mutable borrows built in a function body, and copies of an array
//! of shared borrows of mutable borrows. The values in a body have types with
//! erased regions, and the interpreter asks the type analysis whether these
//! types contain borrows.

pub fn read_first(x: &mut u32) -> u32 {
    let a = [x];
    *a[0]
}

#[verify::test]
pub fn test_read_first() {
    let mut x = 7;
    assert!(read_first(&mut x) == 7);
    assert!(x == 7);
}

pub fn first_minus_second(x: &mut u32, y: &mut u32) -> u32 {
    let a = [x, y];
    *a[0] - *a[1]
}

#[verify::test]
pub fn test_first_minus_second() {
    let mut x = 9;
    let mut y = 4;
    assert!(first_minus_second(&mut x, &mut y) == 5);
    assert!(x == 9);
    assert!(y == 4);
}

pub fn read_option(x: &mut u32) -> u32 {
    let a = [Some(x)];
    match &a[0] {
        Some(r) => **r,
        None => 0,
    }
}

#[verify::test]
pub fn test_read_option() {
    let mut x = 3;
    assert!(read_option(&mut x) == 3);
    assert!(x == 3);
}

pub fn read_if(x: &mut u32, b: bool) -> u32 {
    let a = [x];
    let p = if b { *a[0] } else { 0 };
    p + 1
}

#[verify::test]
pub fn test_read_if() {
    let mut x = 6;
    assert!(read_if(&mut x, true) == 7);
    assert!(read_if(&mut x, false) == 1);
    assert!(x == 6);
}

pub fn sum_in_loop(x: &mut u32, n: u32) -> u32 {
    let mut acc = 0u32;
    for _ in 0..n {
        let a = [&mut *x];
        acc = acc.wrapping_add(*a[0]);
    }
    acc
}

#[verify::test]
pub fn test_sum_in_loop() {
    let mut x = 3;
    assert!(sum_in_loop(&mut x, 4) == 12);
    assert!(sum_in_loop(&mut x, 1) == 3);
    assert!(sum_in_loop(&mut x, 0) == 0);
    assert!(x == 3);
}

// No guard: with `-checks`, building the argument in a test stops at the typing
// invariant, which has no case for an array of borrows in a region abstraction.
pub fn sum_copies<'a, 'b>(a: [&'a &'b mut u32; 2]) -> u32 {
    let b = a;
    let c = a;
    (**b[0]).wrapping_add(**c[1])
}
