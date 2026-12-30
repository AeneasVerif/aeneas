//@ [!lean] skip
//@ [lean] known-failure
//! The loop of issue #929 without the array index: the inner borrow of a shared
//! borrow of a shared borrow (`&'a &'b u32`) is carried out of the loop. This is
//! an unsupported case of nested borrows.

pub fn get<'a, 'b>(a: &'a [&'b u32; 1]) -> &'a &'b u32 {
    &a[0]
}

pub fn last(x: &u32, n: u32) -> Option<&u32> {
    let a = [x];
    let mut last = None;
    for _ in 0..n {
        let r = get(&a);
        last = Some(*r);
    }
    last
}
