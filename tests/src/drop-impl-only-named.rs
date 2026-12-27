//@ [!borrow-check] skip
//@ [borrow-check] known-failure
//@ charon-args=--start-from=crate::start
//! Drops in generic functions, of values whose types only the callers name: no
//! other item that Charon translates mentions the implementations of `Drop`.
//! Aeneas must reject the calls whose type arguments have drop code (see issue
//! #1410).

use std::mem::ManuallyDrop;

/// The drop of `_x` is a no-op in the translation.
fn consume<T>(x: ManuallyDrop<T>) {
    let _x = ManuallyDrop::into_inner(x);
}

pub struct Bomb;

impl Drop for Bomb {
    fn drop(&mut self) {
        panic!()
    }
}

pub struct HasBomb {
    pub bomb: Bomb,
}

pub struct Guard<'a> {
    r: &'a mut u32,
}

impl<'a> Drop for Guard<'a> {
    fn drop(&mut self) {
        *self.r = 0;
    }
}

pub struct Point {
    pub x: u32,
}

mod start {
    use super::*;

    pub fn consume_bomb(x: ManuallyDrop<Bomb>) {
        consume(x)
    }

    pub fn consume_field(x: ManuallyDrop<HasBomb>) {
        consume(x)
    }

    pub fn consume_guard(x: ManuallyDrop<Guard<'_>>) {
        consume(x)
    }

    /// The drop of `Point` runs no code.
    pub fn consume_point(x: ManuallyDrop<Point>) {
        consume(x)
    }
}
