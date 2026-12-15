//@ [!lean] skip
//! Exercises builtin functions and trait impls (also tested with `-emit-json` via `make test-emit-json`).

/// Builtin registered in the OCaml table.
pub fn wrapping(a: u8, b: u8) -> u8 {
    a.wrapping_add(b)
}

/// Builtin registered with a Lean attribute, which drops the allocator parameter.
pub fn push(v: &mut Vec<u32>, x: u32) {
    v.push(x)
}

/// Builtin which can't fail.
pub fn swap(a: &mut u32, b: &mut u32) {
    core::mem::swap(a, b)
}

/// Builtin which needs a builtin trait impl (`Ord` for `u16`).
pub fn smaller(a: u16, b: u16) -> u16 {
    core::cmp::min(a, b)
}
