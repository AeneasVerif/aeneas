//@ [!lean] skip
//! Aggregates whose type mentions `'static` (e.g. `Gen::<&'static A>(x)`), passed to a function.
#![feature(register_tool)]
#![register_tool(verify)]

pub struct A(pub u32);
pub struct Gen<T>(pub T);
pub struct Two<T, U> {
    pub a: T,
    pub b: U,
}
pub enum E<T> {
    X(T),
    Y(T, T),
    Z,
}

pub trait Get {
    fn get(&self) -> u32;
}
impl Get for &'static A {
    fn get(&self) -> u32 {
        self.0
    }
}
impl<T: Get> Get for Gen<T> {
    fn get(&self) -> u32 {
        self.0.get() + 1
    }
}
impl<T: Get> Get for E<T> {
    fn get(&self) -> u32 {
        match self {
            E::X(x) => x.get(),
            E::Y(x, y) => x.get() * 10 + y.get(),
            E::Z => 0,
        }
    }
}

pub fn run<T: Get>(x: T) -> u32 {
    x.get()
}
pub fn id<T>(x: T) -> T {
    x
}

pub fn generic() -> u32 {
    run(Gen::<&'static A>(&A(7)))
}
pub fn from_arg(x: &'static A) -> Gen<&'static A> {
    id(Gen::<&'static A>(x))
}
pub fn array(x: &'static A, y: &'static A) -> u32 {
    let a = [Gen::<&'static A>(x), Gen::<&'static A>(y)];
    a[0].0 .0 * 10 + a[1].0 .0
}
pub fn variant() -> u32 {
    run(E::<&'static A>::Y(&A(3), &A(4)))
}
pub fn join(b: bool) -> u32 {
    let e = if b {
        E::<&'static A>::X(&A(5))
    } else {
        E::<&'static A>::Z
    };
    run(e)
}
pub fn in_loop(n: u32, x: &'static A, y: &'static A) -> u32 {
    let mut g = Gen::<&'static A>(x);
    let mut i = 0;
    while i < n {
        g = id(Gen::<&'static A>(y));
        i += 1;
    }
    run(g)
}
pub fn mixed<'a>(x: &'a A) -> u32 {
    let t = id(Two::<&'static A, &'a A> { a: &A(3), b: x });
    t.a.0 * 10 + t.b.0
}

#[verify::test]
fn test_static_aggregates() {
    assert!(generic() == 8);
    assert!(from_arg(&A(7)).0 .0 == 7);
    assert!(array(&A(3), &A(4)) == 34);
    assert!(variant() == 34);
    assert!(join(true) == 5);
    assert!(join(false) == 0);
    assert!(in_loop(0, &A(3), &A(4)) == 4);
    assert!(in_loop(2, &A(3), &A(4)) == 5);
    assert!(mixed(&A(4)) == 34);
}

// Mutable borrows
pub struct W<'a>(pub &'a mut u32);

pub fn incr<'a>(w: W<'a>) -> W<'a> {
    *w.0 += 1;
    w
}
pub fn incr_static(w: W<'static>) -> W<'static> {
    *w.0 += 1;
    w
}
pub fn mut_static(x: &'static mut u32) -> W<'static> {
    incr_static(incr(W::<'static>(x)))
}
