//@ [!lean] skip
//@ [lean] known-failure
//@ charon-args=--opaque=crate::ext
// Issue: https://github.com/AeneasVerif/aeneas/issues/1647
//
// Reading a field of a value whose type is opaque. Aeneas does not know the
// fields of an opaque type, so it must reject the access with an error that
// names the type.

/// Models an external crate: its types are opaque.
pub mod ext {
    pub struct Wrapper(pub u8);
}

pub fn read_field(w: ext::Wrapper) -> u8 {
    w.0
}
