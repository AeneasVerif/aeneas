//@ [!lean] skip
//! The Lean backend prints the comparisons and `!` as propositions (`x = y`, `¬ b`). When the
//! expected type is unknown (e.g., `let b ← if .. then ok true else ok (x = y)`), Lean infers
//! `b : Prop` and the uses of `b` as a `Bool` fail.
#![feature(register_tool)]
#![register_tool(verify)]

/// A join whose branches return `ok true` and `ok (x = y)`
pub fn fits(token: u8) -> bool {
    !((token & 0x0F) == 0x0F || (token & 0xF0) == 0xF0)
}

/// `&&` (the join returns `ok false` and `ok (x < y)`), then the result is negated
pub fn not_in_range(x: u32, lo: u32, hi: u32) -> bool {
    !(lo <= x && x < hi)
}

/// The comparisons in a tuple returned by a join
pub fn cmp_pair(x: u8, y: u8, b: bool) -> (bool, u8) {
    let (c, n) = if b { (x == y, 1) } else { (x > y, 2) };
    (!c, n)
}

/// A comparison computed in a match
pub fn cmp_match(x: Option<u16>, y: u16) -> bool {
    let c = match x {
        Some(v) => v >= y,
        None => true,
    };
    c ^ (y == 0)
}

pub fn id<T>(t: T) -> T {
    t
}

/// A comparison given to a polymorphic function
pub fn generic_arg(x: u8, y: u8) -> bool {
    let c = id(x == y);
    !c
}

pub fn generic_pair(x: u8, y: u8) -> bool {
    let (a, _) = id((x < y, 1u8));
    !a
}

pub fn unwrap_or_cmp(x: u8, y: u8) -> bool {
    let c = Some(x == y).unwrap_or(false);
    let d = id(c);
    !d
}

#[verify::test]
fn test_fits() {
    assert!(fits(0x00));
    assert!(fits(0x3E));
    assert!(!fits(0x0F));
    assert!(!fits(0xF0));
    assert!(!fits(0xFF));
    assert!(fits(0xEE));
}

#[verify::test]
fn test_not_in_range() {
    assert!(!not_in_range(5, 1, 10));
    assert!(not_in_range(10, 1, 10));
    assert!(not_in_range(0, 1, 10));
}

#[verify::test]
fn test_cmp() {
    let (c, n) = cmp_pair(3, 3, true);
    assert!(!c && n == 1);
    let (c, n) = cmp_pair(3, 4, true);
    assert!(c && n == 1);
    let (c, n) = cmp_pair(4, 3, false);
    assert!(!c && n == 2);
    let (c, n) = cmp_pair(3, 3, false);
    assert!(c && n == 2);
    assert!(cmp_match(Some(5), 3));
    assert!(!cmp_match(Some(2), 3));
    assert!(cmp_match(None, 3));
    assert!(!cmp_match(None, 0));
}

#[verify::test]
fn test_generic() {
    assert!(!generic_arg(3, 3));
    assert!(generic_arg(3, 4));
    assert!(!generic_pair(3, 4));
    assert!(generic_pair(4, 3));
    assert!(!unwrap_or_cmp(7, 7));
    assert!(unwrap_or_cmp(7, 8));
}
