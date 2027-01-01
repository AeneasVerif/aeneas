//@ [!lean] skip

trait Trait {
    fn get(&self) -> u32;
}

impl Trait for u32 {
    fn get(&self) -> u32 {
        *self
    }
}

impl Trait for bool {
    fn get(&self) -> u32 {
        *self as u32
    }
}

fn bool_to_trait(b: bool) -> impl Trait {
    b
}

fn mk_trait(b: bool) -> Box<dyn Trait> {
    if b {
        Box::new(b)
    } else {
        Box::new(0)
    }
}

trait Into<T> {
    fn into(self) -> T;
}

// Checking that nothing wrong happens when mixing type variable indices
fn mk_into<U, V, T: Into<V> + 'static, W: Into<V> + 'static>(
    b: bool,
    x: T,
    y: W,
) -> Box<dyn Into<V>> {
    if b {
        Box::new(x)
    } else {
        Box::new(y)
    }
}

// The trait object is below a mutable borrow which has its lifetime: the backward function gives
// it back.
fn touch_dyn(_d: &mut dyn Trait, _x: &mut u32) {}

// The lifetime of the trait object is not the lifetime of `_x`: `_x` can not go in the trait
// object.
fn touch_box<'a>(_b: &mut Box<dyn Trait + 'a>, _x: &mut u32) {}

// The trait object is below a shared borrow.
fn read_box<'a>(_b: &Box<dyn Trait + 'a>, _x: &'a mut u32) {}

trait Trivial {}

fn dyn_closure(_: impl Trivial) {
    let f = |x: u32| -> u32 { x };
}
