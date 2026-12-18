//@ [!lean] skip
//@ [lean] known-failure
// A loop over a user iterator whose type has a lifetime parameter. The
// abstraction introduced by the join of the loop contexts holds the shared
// borrow of the slice which `It` stores, and gives it the type of a
// borrow whose region the abstraction does not own.

pub struct It<'a> {
    s: &'a [u64],
    i: usize,
}

impl<'a> Iterator for It<'a> {
    type Item = &'a u64;

    fn next(&mut self) -> Option<&'a u64> {
        if self.i < self.s.len() {
            let r = &self.s[self.i];
            self.i += 1;
            Some(r)
        } else {
            None
        }
    }
}

pub fn sum_for(xs: &[u64]) -> u64 {
    let mut n = 0u64;
    for x in (It { s: xs, i: 0 }) {
        n = n.wrapping_add(*x);
    }
    n
}

pub fn sum_while_let(xs: &[u64]) -> u64 {
    let mut n = 0u64;
    let mut it = It { s: xs, i: 0 };
    while let Some(x) = it.next() {
        n = n.wrapping_add(*x);
    }
    n
}
