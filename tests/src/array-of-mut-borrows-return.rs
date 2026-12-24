//@ [!lean] skip
//@ [lean] known-failure
//! An array of mutable borrows built in a function body and returned: not
//! supported yet.

pub fn wrap<'a>(x: &'a mut u32) -> [&'a mut u32; 1] {
    [x]
}
