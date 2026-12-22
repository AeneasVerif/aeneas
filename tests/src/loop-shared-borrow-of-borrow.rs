//@ [!lean] skip
//@ [lean] known-failure
#![feature(register_tool)]
#![register_tool(verify)]
//! A loop body calls a function that returns a shared borrow of a shared
//! borrow (`&'a &'b u32`) and drops the result before the iteration ends. At
//! the loop join, the region abstraction of the call has no loan left, but its
//! ended shared loan still holds the inner borrow.

pub fn get<'a, 'b>(a: &'a [&'b u32; 1]) -> &'a &'b u32 {
    &a[0]
}

pub fn sum_array(x: &u32, n: u32) -> u32 {
    let a = [x];
    let mut acc = 0u32;
    for _ in 0..n {
        let r = get(&a);
        acc = acc.wrapping_add(**r);
    }
    acc
}

#[verify::test]
pub fn test_sum_array() {
    assert!(sum_array(&7, 3) == 21);
    assert!(sum_array(&7, 0) == 0);
}

pub fn first<'a, 'b>(p: &'a (&'b u32, &'b u32)) -> &'a &'b u32 {
    &p.0
}

pub fn sum_tuple(x: &u32, y: &u32, n: u32) -> u32 {
    let p = (x, y);
    let mut acc = 0u32;
    for _ in 0..n {
        let r = first(&p);
        acc = acc.wrapping_add(**r);
    }
    acc
}

#[verify::test]
pub fn test_sum_tuple() {
    assert!(sum_tuple(&5, &100, 2) == 10);
}

pub struct Wrapper<'b> {
    pub r: &'b u32,
}

pub fn field<'a, 'b>(w: &'a Wrapper<'b>) -> &'a &'b u32 {
    &w.r
}

pub fn sum_struct(x: &u32, n: u32) -> u32 {
    let w = Wrapper { r: x };
    let mut acc = 0u32;
    for _ in 0..n {
        let r = field(&w);
        acc = acc.wrapping_add(**r);
    }
    acc
}

#[verify::test]
pub fn test_sum_struct() {
    assert!(sum_struct(&4, 5) == 20);
}

pub fn get_opt<'a, 'b>(a: &'a [&'b u32; 1]) -> Option<&'a &'b u32> {
    Some(&a[0])
}

pub fn sum_option(x: &u32, n: u32) -> u32 {
    let a = [x];
    let mut acc = 0u32;
    for _ in 0..n {
        if let Some(r) = get_opt(&a) {
            acc = acc.wrapping_add(**r);
        }
    }
    acc
}

#[verify::test]
pub fn test_sum_option() {
    assert!(sum_option(&9, 2) == 18);
}
