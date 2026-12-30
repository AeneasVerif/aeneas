//@ [!lean] skip
//@ [lean] subdir=HashSet
#![feature(register_tool)]
#![register_tool(verify)]

use std::collections::HashSet;

pub fn is_empty(set: &HashSet<i32>) -> bool {
    set.is_empty()
}

pub fn new_is_empty() -> bool {
    is_empty(&HashSet::new())
}

#[verify::test]
pub fn test_new_is_empty() {
    assert!(new_is_empty());
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hash_set() {
        test_new_is_empty();
        let mut set = HashSet::new();
        set.insert(1);
        assert!(!is_empty(&set));
    }
}
