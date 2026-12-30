//@ [!lean] skip
#![feature(register_tool)]
#![register_tool(verify)]
//! Regression test for https://github.com/AeneasVerif/aeneas/issues/1633
//!
//! The Lean backend printed the negation of a boolean as `¬ b`. That is
//! `Not (b = true)`, a `Prop`: Lean reads it as a `Bool` only where it already
//! expects one. When two branches are joined into one `let`, Lean gives the
//! joined value the type of one branch (the `else` branch of an `if`, the first
//! arm of a `match`). If a negation is there, the value has type `Prop`, and
//! its later use as a `Bool` fails to type-check.

/// The negation is the `else` branch of an `if`.
pub fn else_branch(b: bool, c: bool) -> u32 {
    let v = if c { b } else { !b };
    if v {
        1
    } else {
        0
    }
}

/// The negation is in the `else` branch, as a component of a tuple (#1633).
pub fn tuple_in_if(flag: bool, c: bool) -> bool {
    let (b, n) = if c { (flag, 0u8) } else { (!flag, 1u8) };
    if n == 0 {
        false
    } else {
        b
    }
}

/// The negation is in the first arm of a `match`.
pub fn match_arm(x: u32, b: bool, c: bool) -> u32 {
    let v = match x {
        0 => !b,
        _ => c,
    };
    if v {
        1
    } else {
        0
    }
}

/// The negation is the second component of a tuple in the first arm.
pub fn tuple_in_match_arm(x: u32, b: bool, c: bool) -> bool {
    let (u, v) = match x {
        0 => (1u32, !b),
        _ => (2u32, c),
    };
    v && u > 0
}

fn id(x: bool) -> bool {
    x
}

/// The negation is the `else` value of an `if` that has no `else` in the source.
pub fn join_after_call(b: bool, c: bool, x: u32) -> u32 {
    let mut v = !b;
    if c {
        v = id(b);
    }
    if v {
        x + 1
    } else {
        x
    }
}

#[verify::test]
pub fn test_bool_not() {
    assert_eq!(else_branch(false, false), 1);
    assert_eq!(else_branch(true, false), 0);
    assert_eq!(else_branch(false, true), 0);
    assert_eq!(else_branch(true, true), 1);
    assert_eq!(tuple_in_if(false, false), true);
    assert_eq!(tuple_in_if(true, false), false);
    assert_eq!(tuple_in_if(false, true), false);
    assert_eq!(tuple_in_if(true, true), false);
    assert_eq!(match_arm(0, false, false), 1);
    assert_eq!(match_arm(0, true, false), 0);
    assert_eq!(match_arm(0, false, true), 1);
    assert_eq!(match_arm(0, true, true), 0);
    assert_eq!(match_arm(1, false, false), 0);
    assert_eq!(match_arm(1, true, false), 0);
    assert_eq!(match_arm(1, false, true), 1);
    assert_eq!(match_arm(1, true, true), 1);
    assert_eq!(match_arm(2, false, false), 0);
    assert_eq!(match_arm(2, true, false), 0);
    assert_eq!(match_arm(2, false, true), 1);
    assert_eq!(match_arm(2, true, true), 1);
    assert_eq!(tuple_in_match_arm(0, false, false), true);
    assert_eq!(tuple_in_match_arm(0, true, false), false);
    assert_eq!(tuple_in_match_arm(0, false, true), true);
    assert_eq!(tuple_in_match_arm(0, true, true), false);
    assert_eq!(tuple_in_match_arm(1, false, false), false);
    assert_eq!(tuple_in_match_arm(1, true, false), false);
    assert_eq!(tuple_in_match_arm(1, false, true), true);
    assert_eq!(tuple_in_match_arm(1, true, true), true);
    assert_eq!(tuple_in_match_arm(2, false, false), false);
    assert_eq!(tuple_in_match_arm(2, true, false), false);
    assert_eq!(tuple_in_match_arm(2, false, true), true);
    assert_eq!(tuple_in_match_arm(2, true, true), true);
    assert_eq!(join_after_call(false, false, 3), 4);
    assert_eq!(join_after_call(true, false, 3), 3);
    assert_eq!(join_after_call(false, true, 3), 3);
    assert_eq!(join_after_call(true, true, 3), 4);
    assert_eq!(match_arm(3, false, false), 0);
    assert_eq!(match_arm(3, true, false), 0);
    assert_eq!(tuple_in_match_arm(3, false, false), false);
    assert_eq!(join_after_call(false, false, 10), 11);
    assert_eq!(join_after_call(true, false, 10), 10);
}
