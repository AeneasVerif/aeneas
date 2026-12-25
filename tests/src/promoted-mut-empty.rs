//@ [!lean] skip
// Reading the whole promoted constant `&mut []` used to copy a mutable borrow.
#![feature(register_tool)]
#![register_tool(verify)]

pub fn empty<'a>() -> &'a mut [u8] {
    &mut []
}

pub fn empty_len() -> usize {
    let e: &mut [u32] = &mut [];
    e.len()
}

pub struct M<'a>(pub &'a mut [u8]);

impl<'a> M<'a> {
    pub fn clear(&mut self) {
        self.0 = &mut [];
    }
}

#[verify::test]
fn test_empty() {
    assert!(empty().len() == 0);
    assert!(empty_len() == 0);
    let mut a = [1u8, 2];
    let mut m = M(&mut a);
    m.clear();
    assert!(m.0.len() == 0);
    a[0] = 3;
    assert!(a[0] == 3);
}
