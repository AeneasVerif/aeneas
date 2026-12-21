//@ [!lean] skip
//! Booleans bound to the result of a branching expression.
//!
//! In Lean, we extract comparisons to propositions, which are coerced to
//! booleans when the expected type is known. If a variable is bound to an
//! `if then else` whose branches are comparisons, Lean may infer that it is
//! a proposition, and then fails to decide it: we check that we annotate
//! the variable with its type.

pub fn same_sign(a: i64, b: i64) -> u32 {
    let same = a == 0 || (a > 0) == (b > 0);
    if same {
        1
    } else {
        0
    }
}

pub fn zero_or_positive(a: i64, b: i64) -> u32 {
    let p = if a == 0 { true } else { b > 0 };
    if p {
        1
    } else {
        0
    }
}
