//@ [!lean] skip
//@ [lean] aeneas-args=-choice-funs choice_opaque::entropy,choice_opaque::{choice_opaque::Source}::sample,choice_opaque::Draw::draw,choice_opaque::{choice_opaque::Pair<u8,u16>}::sample
//! An opaque function is deterministic unless the user declares that it may
//! make choices (option `-choice-funs`): we can not look at its body.
#![feature(register_tool)]
#![register_tool(verify)]

/// Declared with `-choice-funs`: it may make choices.
#[verify::opaque]
pub fn entropy() -> u8 {
    0
}

/// Not declared: it is deterministic.
#[verify::opaque]
pub fn config() -> u8 {
    0
}

pub struct Source(u8);

impl Source {
    /// Declared with `-choice-funs`.
    #[verify::opaque]
    pub fn sample(&mut self) -> u8 {
        self.0
    }
}

/// The two calls are not merged, and the function may make choices.
pub fn two_entropy() -> (u8, u8) {
    (entropy(), entropy())
}

/// The two calls are merged, and the function is deterministic.
pub fn two_config() -> (u8, u8) {
    (config(), config())
}

/// The effect propagates through a method.
pub fn two_samples(s: &mut Source) -> (u8, u8) {
    (s.sample(), s.sample())
}

/// No implementation of this trait in the crate makes choices: the method is
/// declared with `-choice-funs`, so that an implementation in another crate
/// can.
pub trait Draw {
    fn draw(&mut self) -> u8;

    /// The effect propagates through a default method.
    fn draw_two(&mut self) -> (u8, u8) {
        (self.draw(), self.draw())
    }
}

/// Not declared: the method is deterministic.
pub trait Read {
    fn read(&self) -> u8;
}

impl Draw for Source {
    fn draw(&mut self) -> u8 {
        self.0
    }
}

pub struct Os;

/// The method `draw` is declared with `-choice-funs`: this implementation is
/// opaque, so it may make choices.
impl Draw for Os {
    #[verify::opaque]
    fn draw(&mut self) -> u8 {
        0
    }
}

/// The two calls are not merged, and the function may make choices.
pub fn two_os_draws(o: &mut Os) -> (u8, u8) {
    (o.draw(), o.draw())
}

impl Read for Source {
    fn read(&self) -> u8 {
        self.0
    }
}

/// The two calls are not merged, and the function may make choices.
pub fn two_draws<D: Draw>(d: &mut D) -> (u8, u8) {
    (d.draw(), d.draw())
}

/// The two calls are merged, and the function is deterministic.
pub fn two_reads<R: Read>(r: &R) -> (u8, u8) {
    (r.read(), r.read())
}

/// A variable named `pure` does not capture the `pure` which ends the function.
pub fn keep(pure: u8) -> (u8, u8) {
    (entropy(), pure)
}

/// A type parameter named as the type of the computations which make choices
/// does not capture it.
pub fn keep_generic<ITree, RustEffect, ChoiceEffect>(
    x: ITree,
    y: RustEffect,
    z: ChoiceEffect,
) -> (u8, ITree, RustEffect, ChoiceEffect) {
    (entropy(), x, y, z)
}

pub struct Pair<A, B>(A, B);

impl Pair<u8, u16> {
    /// Declared with `-choice-funs`, by a pattern which contains a comma.
    #[verify::opaque]
    pub fn sample(&self) -> u8 {
        self.0
    }
}

/// The two calls are not merged, and the function may make choices.
pub fn two_pair_samples(p: &Pair<u8, u16>) -> (u8, u8) {
    (p.sample(), p.sample())
}

/// A test which makes choices: we do not generate a unit test for it (its
/// result depends on the choices).
#[verify::test]
pub fn smoke() {
    let _ = entropy();
}

/// A deterministic test: we generate a unit test for it.
#[verify::test]
pub fn smoke_det() {
    let _ = two_det_helper();
}

fn two_det_helper() -> u8 {
    1
}
