//@ [!lean] skip
//@ [lean] known-failure
//! Test for issue https://github.com/AeneasVerif/aeneas/issues/930
//!
//! The `next` of the `for` loop leaves an abstraction whose borrow of the
//! iterator has ended: it holds an ended projector of loans. The join of the
//! two branches of the `match` matches this abstraction with itself, and the
//! matcher has no case for ended projectors.
#![feature(register_tool)]
#![register_tool(verify)]

pub fn test(pts: &[u16]) -> Result<usize, ()> {
    for _i in pts {
        return Err(());
    }
    let v: Vec<u8> = match pts.len() as u64 {
        1 => Vec::new(),
        _ => Vec::new(),
    };
    Ok(v.len())
}

#[verify::test]
pub fn test_empty() {
    let a: [u16; 0] = [];
    match test(&a) {
        Ok(n) => assert!(n == 0),
        Err(()) => panic!(),
    }
}

#[verify::test]
pub fn test_one() {
    let a: [u16; 1] = [7];
    match test(&a) {
        Ok(_) => panic!(),
        Err(()) => (),
    }
}
