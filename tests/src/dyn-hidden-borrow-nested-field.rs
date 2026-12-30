//@ [!lean] skip
//@ [lean] known-failure
//! A container around a trait object does not make its lifetime observable to
//! Aeneas's backward type analysis.

pub trait Tr {}

pub struct Nested<'a> {
    pub inner: Option<(u8, Box<dyn Tr + 'a>)>,
}
