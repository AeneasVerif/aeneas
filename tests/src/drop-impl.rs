//@ [!lean] skip
//! Drops of values whose type implements `Drop`. Aeneas translates them as
//! calls to `Drop::drop` (see issue #1410).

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

/// Dropping `_t` drops its field `.1`.
pub fn drop_tuple_with_counter(v: u32) -> u32 {
    {
        let _t = (0u32, Counter { v });
    }
    v
}

/// The assignment drops the old value of `*p`.
pub fn reassign(p: &mut Counter, v: u32) {
    *p = Counter { v };
}

/// The counter is returned, not dropped.
pub fn make_counter(v: u32) -> Counter {
    let c = Counter { v };
    let d = c;
    d
}

/// The counter is dropped at the end of the inner block if `b` is true, and
/// at the end of the outer block otherwise.
pub fn drop_in_branch(b: bool, v: u32) -> u32 {
    {
        let c = Counter { v };
        if b {
            let _d = c;
        }
    }
    v
}

/// A generic implementation of `Drop`.
pub struct Wrapper<T> {
    x: T,
    n: u32,
}

impl<T> Drop for Wrapper<T> {
    fn drop(&mut self) {
        assert!(self.n < 100);
    }
}

pub fn drop_wrapper<T>(w: Wrapper<T>) -> u32 {
    0
}

pub fn drop_wrapper_u32(n: u32) -> u32 {
    {
        let _w = Wrapper { x: 0u32, n };
    }
    n
}

pub struct NoDrop {
    n: u32,
    v: Vec<u32>,
}

/// Dropping a value whose type does not implement `Drop` (and whose fields
/// have no drop code) does nothing.
pub fn drop_no_drop(n: u32) -> u32 {
    {
        let _x = NoDrop { n, v: Vec::new() };
    }
    n
}

pub fn drop_tuple(x: (u32, Option<Vec<u32>>)) -> u32 {
    x.0
}

/// Dropping a value of a generic type: Aeneas checks at the instantiation
/// sites that the type parameter is instantiated with a type without drop
/// code.
pub fn drop_generic<T>(_x: T) -> u32 {
    0
}

pub struct Pair<T> {
    x: T,
    n: u32,
}

pub fn drop_pair<T>(p: Pair<T>) -> u32 {
    p.n
}

pub fn call_drop_generic(v: Vec<u32>) -> u32 {
    drop_generic(1u32) + drop_generic(v) + drop_pair(Pair { x: true, n: 0 })
}
