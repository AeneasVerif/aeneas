//@ [!lean] skip
//@ [lean] known-failure
//@ charon-args=--start-from=crate::dup
//! The derived `Clone` of a recursive type clones a `Box<Term>` with the impl being derived. When
//! the start items only call the method `clone`, Charon may not translate the impl. The
//! translation of `clone` must then fail alone, and the other items must still be extracted.
#[derive(Clone)]
pub enum Term {
    Name(u64),
    Pair(Box<Term>, Box<Term>),
}

pub fn dup(t: &Term) -> Term {
    t.clone()
}
