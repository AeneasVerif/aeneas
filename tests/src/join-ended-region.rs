//@ [!lean] skip
#![feature(register_tool)]
#![register_tool(verify)]
//! Matching on a value which borrows from a call argument, when the region of the call ends
//! in one branch only (the branch where the value holds no borrow). The join used to consider
//! this region as ended, which caused an internal error ("markers remaining after collapse").

fn get(x: &u32) -> Option<&u32> {
    Some(x)
}

// Issue #1504
pub fn by_ref(x: &u32) -> u32 {
    let d = match get(x) {
        None => true,
        Some(_) => false,
    };
    if d {
        1
    } else {
        0
    }
}

// Issue #1369
pub fn sum_present(xs: &[u32], n: usize) -> u32 {
    let mut acc: u32 = 0;
    let mut i: usize = 0;
    while i < n {
        if let Some(x) = xs.get(i) {
            acc = acc.wrapping_add(*x);
        }
        i += 1;
    }
    acc
}

pub struct Buf {
    pub data: [u8; 4],
    pub fail: bool,
}

pub fn get_data(b: &mut Buf) -> Result<&[u8], u32> {
    if b.fail {
        Err(1)
    } else {
        Ok(&b.data)
    }
}

pub fn get_twice(b: &mut Buf) -> u32 {
    let x = match get_data(b) {
        Ok(s) => s[0] as u32,
        Err(e) => e,
    };
    b.data[0] = 3;
    let y = match get_data(b) {
        Ok(s) => s[0] as u32,
        Err(e) => e,
    };
    x + y
}

#[verify::test]
fn test_by_ref() {
    assert!(by_ref(&0) == 0);
}

#[verify::test]
fn test_sum_present() {
    let xs = [1u32, 2, 3];
    assert!(sum_present(&xs, 2) == 3);
    assert!(sum_present(&xs, 5) == 6);
}

#[verify::test]
fn test_get_twice() {
    let mut b = Buf {
        data: [7, 0, 0, 0],
        fail: false,
    };
    assert!(get_twice(&mut b) == 10);
    assert!(b.data[0] == 3);
    let mut b = Buf {
        data: [7, 0, 0, 0],
        fail: true,
    };
    assert!(get_twice(&mut b) == 2);
}
