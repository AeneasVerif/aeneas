//@ [!borrow-check] skip
//! Drops of values which contain mutable borrows and whose type implements
//! `Drop`: the drop code updates the borrowed values (see issue #1410).
//!
//! We only borrow-check this file: the Lean model of `Drop` does not support
//! implementations for types which contain mutable borrows yet.

pub struct Guard<'a> {
    r: &'a mut u32,
}

impl<'a> Drop for Guard<'a> {
    fn drop(&mut self) {
        *self.r += 1;
    }
}

/// The drop of `_g` increments `*x`: this returns the old value plus one.
pub fn drop_guard(x: &mut u32) -> u32 {
    {
        let _g = Guard { r: x };
    }
    *x
}

pub struct Outer<'a> {
    guard: Guard<'a>,
    n: u32,
}

/// The drop of `_o` drops the field `guard`, which increments `*x`.
pub fn drop_outer(x: &mut u32) -> u32 {
    {
        let _o = Outer {
            guard: Guard { r: x },
            n: 0,
        };
    }
    *x
}

/// The guards are dropped in the reverse order of their declaration.
pub fn drop_two_guards(x: &mut u32, y: &mut u32) -> u32 {
    {
        let _g = Guard { r: x };
        let _h = Guard { r: y };
    }
    *x + *y
}

/// The guard is returned, not dropped.
pub fn move_guard(x: &mut u32) -> Guard<'_> {
    let g = Guard { r: x };
    let h = g;
    h
}
