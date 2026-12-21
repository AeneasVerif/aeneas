//@ [!lean] skip
//@ [lean] subdir=VecMethods
#![feature(register_tool)]
#![register_tool(verify)]
//! Tests for the Lean models of `Vec` methods (`Vec::is_empty`, `Vec::pop`).
//!
//! `new_is_empty` and `pushed_is_empty` are the examples of the documentation of
//! `Vec::is_empty` (<https://doc.rust-lang.org/std/vec/struct.Vec.html#method.is_empty>).
//!
//! `pop_example` is the example of the documentation of `Vec::pop`
//! (<https://doc.rust-lang.org/std/vec/struct.Vec.html#method.pop>), with `push` in place of
//! `vec!`.

pub fn new_is_empty() -> bool {
    let v: Vec<i32> = Vec::new();
    v.is_empty()
}

#[verify::test]
pub fn test_new_is_empty() {
    assert!(new_is_empty());
}

pub fn pushed_is_empty() -> bool {
    let mut v = Vec::new();
    v.push(1);
    v.is_empty()
}

#[verify::test]
pub fn test_pushed_is_empty() {
    assert!(!pushed_is_empty());
}

/// `is_empty` guarding an index: the first element, or `default` for an empty vector.
pub fn first_or(v: &Vec<u32>, default: u32) -> u32 {
    if v.is_empty() {
        default
    } else {
        v[0]
    }
}

#[verify::test]
pub fn test_first_or() {
    let mut v = Vec::new();
    assert_eq!(first_or(&v, 7), 7);
    v.push(3);
    assert_eq!(first_or(&v, 7), 3);
}

pub fn pop_example() -> (Option<i32>, Vec<i32>) {
    let mut vec = Vec::new();
    vec.push(1);
    vec.push(2);
    vec.push(3);
    let last = vec.pop();
    (last, vec)
}

#[verify::test]
pub fn test_pop_example() {
    let (last, vec) = pop_example();
    assert!(matches!(last, Some(3)));
    assert!(vec.len() == 2);
    assert!(vec[0] == 1);
    assert!(vec[1] == 2);
}

/// `pop` on an empty vector: `None`, and the vector stays empty.
pub fn pop_empty() -> (Option<i32>, Vec<i32>) {
    let mut vec = Vec::new();
    let last = vec.pop();
    (last, vec)
}

#[verify::test]
pub fn test_pop_empty() {
    let (last, vec) = pop_empty();
    assert!(last.is_none());
    assert!(vec.is_empty());
}

/// `pop` then `push` of the popped element: the vector does not change.
pub fn pop_push(v: &mut Vec<u32>) {
    if let Some(x) = v.pop() {
        v.push(x)
    }
}

#[verify::test]
pub fn test_pop_push() {
    let mut v = Vec::new();
    pop_push(&mut v);
    assert!(v.is_empty());
    v.push(3);
    v.push(4);
    pop_push(&mut v);
    assert!(v.len() == 2);
    assert!(v[0] == 3);
    assert!(v[1] == 4);
}

/// `pop` in a loop, until the vector is empty: the elements of `v`, last to first.
pub fn pop_all(v: &mut Vec<u32>) -> Vec<u32> {
    let mut out = Vec::new();
    while let Some(x) = v.pop() {
        out.push(x);
    }
    out
}

#[verify::test]
pub fn test_pop_all() {
    let mut v = Vec::new();
    v.push(1);
    v.push(2);
    v.push(3);
    let out = pop_all(&mut v);
    assert!(v.is_empty());
    assert!(out.len() == 3);
    assert!(out[0] == 3);
    assert!(out[1] == 2);
    assert!(out[2] == 1);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn vec_methods() {
        test_new_is_empty();
        test_pushed_is_empty();
        test_first_or();
        test_pop_example();
        test_pop_empty();
        test_pop_push();
        test_pop_all();
    }
}
