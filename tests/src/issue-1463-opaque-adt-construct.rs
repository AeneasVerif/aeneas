//@ [!lean] skip
//@ [lean] known-failure
//@ charon-args=--opaque=crate::ext
// Issue: https://github.com/AeneasVerif/aeneas/issues/1463
//
// Building a value of an opaque type. Aeneas does not know the fields of an
// opaque type, so it must report an error for the function instead of
// aborting the whole translation with an uncaught exception.

/// Models an external crate: its types are opaque.
pub mod ext {
    pub enum Alg {
        A,
        B,
    }
}

pub fn make_enum() -> ext::Alg {
    ext::Alg::B
}
