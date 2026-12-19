//@ [!lean] skip
//! `for` loops over slices with an early exit (`break`, `return`, `?`).
#![feature(register_tool)]
#![register_tool(verify)]

/// The first element below `t` (`break`).
pub fn first_below(xs: &[u8], t: u8) -> u8 {
    let mut w = 0;
    for x in xs {
        w = *x;
        if w < t {
            break;
        }
    }
    w
}

/// The index of the first element equal to `t` (`return` inside the loop).
pub fn position(xs: &[u32], t: u32) -> Option<usize> {
    let mut i = 0;
    for x in xs {
        if *x == t {
            return Some(i);
        }
        i += 1;
    }
    None
}

fn check(x: u32) -> Result<u32, ()> {
    if x < 100 {
        Ok(x)
    } else {
        Err(())
    }
}

/// The sum of the elements, failing on the first large one (`?`).
pub fn sum_checked(xs: &[u32]) -> Result<u32, ()> {
    let mut s = 0;
    for x in xs {
        s += check(*x)?;
    }
    Ok(s)
}

/// Increment the elements until the first zero (`break`, mutable slice).
pub fn incr_until_zero(xs: &mut [u32]) {
    for x in xs.iter_mut() {
        if *x == 0 {
            break;
        }
        *x += 1;
    }
}

#[verify::test]
fn test_first_below() {
    assert!(first_below(&[5, 4, 2, 7], 3) == 2);
    assert!(first_below(&[5, 4], 3) == 4);
}

#[verify::test]
fn test_position() {
    assert!(position(&[5, 4, 2, 7], 2).unwrap_or(9) == 2);
    assert!(position(&[5, 4], 3).is_none());
}

#[verify::test]
fn test_sum_checked() {
    assert!(sum_checked(&[1, 2, 3]).unwrap_or(0) == 6);
    assert!(sum_checked(&[1, 200, 3]).unwrap_or(7) == 7);
}

#[verify::test]
fn test_incr_until_zero() {
    let mut a = [1, 2, 0, 3];
    incr_until_zero(&mut a);
    assert!(a[0] == 2 && a[1] == 3 && a[2] == 0 && a[3] == 3);
}
