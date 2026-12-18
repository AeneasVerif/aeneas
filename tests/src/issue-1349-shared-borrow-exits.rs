//@ [!lean] skip
//@ [lean] known-failure
//! Test for issue https://github.com/AeneasVerif/aeneas/issues/1349
//!
//! One loop exit returns `None` and another `Some(r)` with `r` a shared
//! borrow. The join types the borrow with a region that the new abstraction
//! does not own. With `-checks` (which the test runner passes) the sanity
//! check of `Invariants.ml` that a shared borrow lives in a region its
//! abstraction owns fails; without it the join fails with "Could not match
//! the contexts".

pub fn find(r: &u64, n: u64) -> Option<&u64> {
    let mut i = 0u64;
    loop {
        if i >= n {
            break None;
        }
        if i % 7 == 3 {
            break Some(r);
        }
        i += 1;
    }
}
