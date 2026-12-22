//@ [!lean] skip

pub trait Strategy {
    fn apply<T, F: Fn(T, u32) -> u32>(&self, init: T, f: F, x: u32) -> u32;

    fn apply_unit<F: Fn(u32) -> u32>(&self, f: F, x: u32) -> u32 {
        self.apply((), |_, v| f(v), x)
    }

    fn apply_zero(&self, x: u32) -> u32 {
        self.apply((), |_, v| v + 1, x)
    }
}

pub struct Seq;

impl Strategy for Seq {
    fn apply<T, F: Fn(T, u32) -> u32>(&self, init: T, f: F, x: u32) -> u32 {
        f(init, x)
    }
}

pub fn run(s: &Seq, x: u32) -> u32 {
    s.apply_unit(|v| v + 1, x) + s.apply_zero(x)
}
