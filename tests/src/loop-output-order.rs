//@ [!lean] skip
//! The loops below output two backward functions. After the loop, one is applied
//! to a value which the loop outputs (Aeneas moves this call into the loop: it
//! becomes a fresh output value), and the other is applied to a value computed
//! after the loop (Aeneas keeps it as an output of the loop).

fn next(x: &mut u32) -> &mut u32 {
    x
}

/// `a` must be given back the value of `x`, and `b` the value `i + 1`.
pub fn update_second(a: &mut u32, b: &mut u32, n: u32) {
    let mut x = a;
    let mut y = b;
    let mut i = 0;
    while i < n {
        x = next(x);
        y = next(y);
        i += 1;
    }
    *y = i + 1;
}

/// The kept backward function is used in the backward function of the caller.
pub fn return_second<'a>(a: &'a mut u32, b: &'a mut u32, n: u32) -> &'a mut u32 {
    let mut x = a;
    let mut y = b;
    let mut i = 0;
    while i < n {
        x = next(x);
        y = next(y);
        i += 1;
    }
    y
}

/// The same with slices.
pub fn update_second_slice(a: &mut [u32], b: &mut [u32], n: u32) {
    let mut x = a;
    let mut y = b;
    let mut i = 0;
    while i < n {
        x = &mut x[1..];
        y = &mut y[1..];
        i += 1;
    }
    y[0] = 1;
}
