//@ [!lean] skip
//@ [lean] known-failure
//! An array of structs that hold a mutable borrow, built in a function body
//! and returned: not supported yet.

pub struct WrapMut<'a> {
    pub r: &'a mut u32,
}

pub fn wrap<'a>(x: &'a mut u32) -> [WrapMut<'a>; 1] {
    [WrapMut { r: x }]
}
