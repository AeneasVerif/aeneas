//@ [!lean] skip

pub fn take_unit_mut(_u: &mut (), x: u32) -> u32 {
    x + 1
}

pub fn call_take_unit_mut(x: u32) -> u32 {
    let mut u = ();
    take_unit_mut(&mut u, x)
}

pub fn take_generic_mut<T>(_t: &mut T, x: u32) -> u32 {
    x + 1
}

pub fn call_generic_with_unit(x: u32) -> u32 {
    let mut u = ();
    take_generic_mut(&mut u, x)
}

pub fn call_fn_with_unit_mut<F: Fn(u32, &mut (), u32) -> u32>(f: F, x: u32, y: u32) -> u32 {
    let mut u = ();
    f(x, &mut u, y)
}

pub fn use_closure_with_unit_mut(x: u32, y: u32) -> u32 {
    call_fn_with_unit_mut(|a, _, b| a + b, x, y)
}
