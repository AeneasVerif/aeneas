//@ [!borrow-check] skip
//@ [borrow-check] known-failure
//! Drops that Aeneas rejects: they run code that Aeneas can not translate.
//! Translating them as no-ops would be unsound (see issue #1410).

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

/// The drop code panics if `v >= 100`.
pub struct Counter {
    v: u32,
}

impl Drop for Counter {
    fn drop(&mut self) {
        assert!(self.v < 100);
    }
}

/// Panics if `v >= 100`, when `_c` is dropped.
pub fn drop_counter(v: u32) -> u32 {
    {
        let _c = Counter { v };
    }
    v
}

pub struct Outer {
    counter: Counter,
    n: u32,
}

/// Dropping `_o` drops its field `counter`.
pub fn drop_outer(v: u32) -> u32 {
    {
        let _o = Outer {
            counter: Counter { v },
            n: 0,
        };
    }
    v
}

/// The drop of an enumeration whose variant has a field which implements
/// `Drop`.
pub fn drop_option(v: u32) -> u32 {
    {
        let _o = Some(Counter { v });
    }
    v
}

/// The drop of a vector whose elements implement `Drop`.
pub fn drop_vec(v: Vec<Counter>) -> u32 {
    0
}

pub fn consume<T>(_x: T) {}

/// `consume` drops its argument: we can not instantiate `T` with `Counter`.
pub fn consume_counter(v: u32) -> u32 {
    consume(Counter { v });
    v
}

/// A trait with a default method which drops `self`.
pub trait Consume: Sized {
    fn consume(self) {}
}

impl Consume for Counter {}

/// The default method `consume` drops the counter.
pub fn consume_default_method(v: u32) -> u32 {
    Counter { v }.consume();
    v
}

/// A trait object may hide a type which implements `Drop`.
pub fn drop_dyn(x: Box<dyn Fn() -> u32>) -> u32 {
    0
}
