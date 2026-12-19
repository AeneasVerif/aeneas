//@ [!lean] skip
#![feature(register_tool)]
#![register_tool(verify)]
//! Regression test for https://github.com/AeneasVerif/aeneas/issues/920 and
//! https://github.com/AeneasVerif/aeneas/issues/1279
//!
//! In Lean, a comparison (`a < b`, `a = b`, etc.) is a `Prop`: Lean reads it as
//! a `Bool` only where it already expects one. Where the type is not known (a
//! branch joined into a `let`, a component of a tuple there, an argument of a
//! generic function), the value has type `Prop`, and its later use as a `Bool`
//! fails to type-check.

/// The comparison is the `else` branch of an `if`.
pub fn else_branch(a: u32, b: u32, c: bool) -> u32 {
    let v = if c { true } else { a < b };
    if v {
        1
    } else {
        0
    }
}

/// The example in the comment of #920: a `match` on a boolean, which is an
/// `if` in the model.
pub fn match_arms(flag: bool, a: i64, b: i64) -> u32 {
    let past = match flag {
        true => a < b,
        false => a > b,
    };
    if past {
        1
    } else {
        0
    }
}

pub enum Kind {
    Less,
    Any,
}

/// The comparison is the first arm of a `match`.
pub fn first_arm(k: Kind, a: u32, b: u32) -> u32 {
    let v = match k {
        Kind::Less => a < b,
        Kind::Any => true,
    };
    if v {
        1
    } else {
        0
    }
}

/// The comparison is in the `else` branch, as a component of a tuple.
pub fn tuple_in_if(a: u32, b: u32, c: bool) -> bool {
    let (x, n) = if c { (true, 0u8) } else { (a >= b, 1u8) };
    if n == 0 {
        false
    } else {
        x
    }
}

pub struct Access {
    pub start: u64,
    pub size: u64,
}

impl Access {
    pub fn end(&self) -> u64 {
        self.start + self.size
    }

    /// The example of #1279.
    pub fn overlaps(&self, other: &Access) -> bool {
        !(self.end() <= other.start || self.start >= other.end())
    }
}

fn id<T>(x: T) -> T {
    x
}

/// The comparison is the argument of a generic function.
pub fn generic_arg(a: u32, b: u32) -> u32 {
    let v = id(a < b);
    if v {
        1
    } else {
        0
    }
}

/// The comparison is under `Some`, in the `else` branch.
pub fn some_in_if(a: u32, b: u32, c: bool) -> u32 {
    let o = if c { None } else { Some(a < b) };
    match o {
        Some(true) => 1,
        _ => 0,
    }
}

/// An equality of two comparisons, in the `else` branch.
pub fn eq_of_comparisons(a: i64, b: i64) -> u32 {
    let same = a == 0 || (a > 0) == (b > 0);
    if same {
        1
    } else {
        0
    }
}

fn is_three(a: u32) -> bool {
    a == 3
}

/// The comparison is the `else` value of an `if` that has no `else` in the source.
pub fn join_after_call(a: u32, b: u32, c: bool) -> u32 {
    let mut v = a < b;
    if c {
        v = is_three(a);
    }
    if v {
        1
    } else {
        0
    }
}

/// A comparison of two comparisons: its operands must be booleans.
pub fn lt_of_comparisons(a: u32, b: u32) -> bool {
    (a < b) < (b < 7)
}

fn pick(x: bool, n: u32) -> u32 {
    if x {
        n
    } else {
        0
    }
}

/// Positions where the type is known, or where Lean accepts a `Prop`: an
/// assertion, an argument, the condition of an `if`, an operand of `&` or
/// `|`, a component of the returned tuple.
pub fn known_positions(a: u32, b: u32, c: bool) -> (bool, u32) {
    assert!(a <= b);
    let n = pick(a < b, a);
    if (a == b) & c {
        (a != b, n)
    } else {
        ((a < b) | c, n)
    }
}

#[verify::test]
pub fn test_bool_compare() {
    assert_eq!(else_branch(1, 2, false), 1);
    assert_eq!(else_branch(2, 2, false), 0);
    assert_eq!(else_branch(2, 1, false), 0);
    assert_eq!(else_branch(1, 2, true), 1);
    assert_eq!(else_branch(2, 2, true), 1);
    assert_eq!(else_branch(2, 1, true), 1);
    assert_eq!(match_arms(true, 1, 2), 1);
    assert_eq!(match_arms(true, 2, 2), 0);
    assert_eq!(match_arms(true, 2, 1), 0);
    assert_eq!(match_arms(false, 1, 2), 0);
    assert_eq!(match_arms(false, 2, 2), 0);
    assert_eq!(match_arms(false, 2, 1), 1);
    assert_eq!(first_arm(Kind::Less, 1, 2), 1);
    assert_eq!(first_arm(Kind::Less, 2, 2), 0);
    assert_eq!(first_arm(Kind::Less, 2, 1), 0);
    assert_eq!(first_arm(Kind::Any, 1, 2), 1);
    assert_eq!(first_arm(Kind::Any, 2, 2), 1);
    assert_eq!(first_arm(Kind::Any, 2, 1), 1);
    assert_eq!(tuple_in_if(3, 2, false), true);
    assert_eq!(tuple_in_if(2, 2, false), true);
    assert_eq!(tuple_in_if(1, 2, false), false);
    assert_eq!(tuple_in_if(3, 2, true), false);
    assert_eq!(tuple_in_if(2, 2, true), false);
    assert_eq!(tuple_in_if(1, 2, true), false);
    let a = Access { start: 0, size: 5 };
    let b = Access { start: 3, size: 2 };
    assert_eq!(a.overlaps(&b), true);
    let b = Access { start: 5, size: 2 };
    assert_eq!(a.overlaps(&b), false);
    let a = Access { start: 4, size: 2 };
    let b = Access { start: 3, size: 2 };
    assert_eq!(a.overlaps(&b), true);
    let a = Access { start: 5, size: 2 };
    assert_eq!(a.overlaps(&b), false);
    assert_eq!(generic_arg(1, 2), 1);
    assert_eq!(generic_arg(2, 2), 0);
    assert_eq!(generic_arg(2, 1), 0);
    assert_eq!(some_in_if(1, 2, false), 1);
    assert_eq!(some_in_if(2, 2, false), 0);
    assert_eq!(some_in_if(2, 1, false), 0);
    assert_eq!(some_in_if(1, 2, true), 0);
    assert_eq!(some_in_if(2, 2, true), 0);
    assert_eq!(some_in_if(2, 1, true), 0);
    assert_eq!(eq_of_comparisons(0, -5), 1);
    assert_eq!(eq_of_comparisons(0, 5), 1);
    assert_eq!(eq_of_comparisons(3, 4), 1);
    assert_eq!(eq_of_comparisons(1, 4), 1);
    assert_eq!(eq_of_comparisons(3, 1), 1);
    assert_eq!(eq_of_comparisons(3, 0), 0);
    assert_eq!(eq_of_comparisons(3, -4), 0);
    assert_eq!(eq_of_comparisons(1, -5), 0);
    assert_eq!(eq_of_comparisons(-3, -4), 1);
    assert_eq!(join_after_call(1, 2, false), 1);
    assert_eq!(join_after_call(2, 2, false), 0);
    assert_eq!(join_after_call(2, 1, false), 0);
    assert_eq!(join_after_call(3, 9, true), 1);
    assert_eq!(join_after_call(3, 3, true), 1);
    assert_eq!(join_after_call(3, 0, true), 1);
    assert_eq!(join_after_call(4, 9, true), 0);
    assert_eq!(join_after_call(4, 4, true), 0);
    assert_eq!(join_after_call(4, 0, true), 0);
    assert_eq!(lt_of_comparisons(5, 3), true);
    assert_eq!(lt_of_comparisons(8, 3), true);
    assert_eq!(lt_of_comparisons(3, 3), true);
    assert_eq!(lt_of_comparisons(1, 3), false);
    assert_eq!(lt_of_comparisons(1, 8), false);
    assert_eq!(lt_of_comparisons(9, 8), false);
    assert_eq!(lt_of_comparisons(9, 7), false);
    let (x, n) = known_positions(1, 2, true);
    assert_eq!(x, true);
    assert_eq!(n, 1);
    let (x, n) = known_positions(2, 2, true);
    assert_eq!(x, false);
    assert_eq!(n, 0);
    let (x, n) = known_positions(1, 2, false);
    assert_eq!(x, true);
    assert_eq!(n, 1);
    let (x, n) = known_positions(2, 2, false);
    assert_eq!(x, false);
    assert_eq!(n, 0);
    assert_eq!(else_branch(5, 9, false), 1);
    assert_eq!(match_arms(true, 5, 9), 1);
    assert_eq!(match_arms(false, 9, 5), 1);
    assert_eq!(first_arm(Kind::Less, 5, 9), 1);
    assert_eq!(tuple_in_if(5, 9, false), false);
    let a = Access { start: 6, size: 1 };
    let b = Access { start: 3, size: 5 };
    assert_eq!(a.overlaps(&b), true);
    assert_eq!(generic_arg(5, 9), 1);
    assert_eq!(some_in_if(5, 9, false), 1);
    assert_eq!(eq_of_comparisons(-2, 5), 0);
    assert_eq!(join_after_call(2, 9, true), 0);
    assert_eq!(join_after_call(5, 9, false), 1);
    assert_eq!(lt_of_comparisons(6, 6), true);
    assert_eq!(lt_of_comparisons(5, 6), false);
    let (x, n) = known_positions(3, 5, true);
    assert_eq!(x, true);
    assert_eq!(n, 3);
}
