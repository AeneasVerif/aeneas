//@ [!lean] skip
//@ [lean] known-failure
#![feature(register_tool)]
#![register_tool(verify)]
//! Regression test: a loop turned into a recursive function, followed by
//! another loop.
//!
//! `loops_to_recursive` turns a loop into a recursive function when one of its
//! inputs decreases structurally at every `continue`, as the list does in
//! `list_then_loop`. Such a loop has no `Loop` node left, so it gets no
//! definition for its body: the function then has fewer loop body definitions
//! than loops, and a later loop's body must be looked up through its loop
//! identifier, not by its position in the list.
//!
//! A loop that never continues passes the same test vacuously: in
//! `then_loop`, `b` is always true, so the `break` is always taken.

pub enum List {
    Cons(u32, Box<List>),
    Nil,
}

pub fn list_then_loop(mut l: &List, m: u32) -> u32 {
    let mut len = 0;
    while let List::Cons(_, tl) = l {
        len += 1;
        l = tl;
    }
    let mut i = 0;
    while i < m {
        i += 1;
    }
    len + i
}

pub fn then_loop(n: u32) -> u32 {
    let b = true;
    for _ in 0..n {
        if b {
            break;
        }
    }
    let mut i = 0;
    while i < n {
        i += 1;
    }
    i
}

pub fn inner_then_loop(n: u32) -> u32 {
    let mut b = true;
    let mut i = 0;
    while i < n {
        let r = &mut b;
        for _ in 0..n {
            if *r {
                break;
            }
        }
        i += 1;
    }
    let mut j = 0;
    while j < n {
        j += 1;
    }
    i + j
}

#[verify::test]
pub fn test_list_then_loop() {
    let l = List::Cons(1, Box::new(List::Cons(2, Box::new(List::Nil))));
    assert_eq!(list_then_loop(&List::Nil, 0), 0);
    assert_eq!(list_then_loop(&l, 3), 5);
}

#[verify::test]
pub fn test_then_loop() {
    assert_eq!(then_loop(0), 0);
    assert_eq!(then_loop(3), 3);
}

#[verify::test]
pub fn test_inner_then_loop() {
    assert_eq!(inner_then_loop(0), 0);
    assert_eq!(inner_then_loop(3), 6);
}
