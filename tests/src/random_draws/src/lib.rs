//! Functions which draw random bytes: their models make choices (see
//! `backends/lean/Aeneas/Std/Random.lean`).
use rand_core::{OsRng, RngCore, TryRngCore};

/// A byte from the operating system
pub fn byte() -> u8 {
    let mut b = [0u8; 1];
    OsRng.unwrap_err().fill_bytes(&mut b);
    b[0]
}

/// Two identical calls which draw are two draws
pub fn two() -> (u8, u8) {
    let x = byte();
    let y = byte();
    (x, y)
}

/// Same as [two], with a function of the library
pub fn two_words_try() -> (u32, u32) {
    let a = match OsRng.try_next_u32() {
        Ok(x) => x,
        Err(_) => 0,
    };
    let b = match OsRng.try_next_u32() {
        Ok(x) => x,
        Err(_) => 0,
    };
    (a, b)
}

pub fn incr(x: u32) -> u32 {
    x + 1
}

/// Two identical calls which do not draw are still merged
pub fn two_det(x: u32) -> (u32, u32) {
    let a = incr(x);
    let b = incr(x);
    (a, b)
}

/// A trait of the crate, with an implementation which draws ([Os]) and one
/// which does not ([Fixed])
pub trait ByteSource {
    fn byte(&mut self) -> u8;
    fn zero(&self) -> u8 {
        0
    }
}

pub struct Os;

impl ByteSource for Os {
    fn byte(&mut self) -> u8 {
        let mut b = [0u8; 1];
        OsRng.unwrap_err().fill_bytes(&mut b);
        b[0]
    }
}

pub struct Fixed(pub u8);

impl ByteSource for Fixed {
    fn byte(&mut self) -> u8 {
        self.0
    }
}

pub fn use_source<S: ByteSource>(s: &mut S) -> u8 {
    s.byte().wrapping_add(s.zero())
}

pub fn use_os() -> u8 {
    let mut o = Os;
    o.byte()
}

pub fn use_fixed() -> u8 {
    let mut f = Fixed(3);
    f.byte()
}

/// A trait whose default method draws
pub trait MyRng: RngCore {
    fn draw(&mut self) -> u32 {
        self.next_u32()
    }
}

pub fn draw_my<S: MyRng>(s: &mut S) -> u32 {
    s.draw()
}

/// A loop whose body draws
pub fn xor_draws<R: RngCore>(rng: &mut R, n: u32) -> u32 {
    let mut acc = 0u32;
    let mut i = 0u32;
    while i < n {
        acc ^= rng.next_u32();
        i += 1;
    }
    acc
}

/// A loop which draws from the operating system: the number of bytes equal to
/// `b` among `n` draws
pub fn count_eq(b: u8, n: u32) -> u32 {
    let mut count = 0u32;
    let mut i = 0u32;
    while i < n {
        if byte() == b {
            count += 1;
        }
        i += 1;
    }
    count
}

/// The number of draws equal to zero among `n` draws
pub fn count_zeros<R: RngCore>(rng: &mut R, n: u32) -> u32 {
    let mut count = 0u32;
    let mut i = 0u32;
    while i < n {
        if rng.next_u32() == 0 {
            count += 1;
        }
        i += 1;
    }
    count
}
