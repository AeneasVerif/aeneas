//@ [!lean] skip
//! Drops that Aeneas translates as no-ops: they run no code with effects.

/// The drop code panics if `v >= 100`.
pub struct Counter {
    v: u32,
}

impl Drop for Counter {
    fn drop(&mut self) {
        assert!(self.v < 100);
    }
}

/// The counter is returned, not dropped.
pub fn make_counter(v: u32) -> Counter {
    let c = Counter { v };
    let d = c;
    d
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
