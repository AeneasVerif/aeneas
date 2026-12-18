//@ [!lean] skip
//@ [lean] known-failure
//! Test for issue https://github.com/AeneasVerif/aeneas/issues/1282
//!
//! `get_mut` of a lock guard returns a mutable borrow whose abstraction holds
//! an ended projector of loans with a consumed (empty) entry. The `for` loop
//! after `drop(node)` joins contexts which both hold it. The lock is opaque,
//! so the model cannot be run: the test has no guard.
#![feature(register_tool)]
#![register_tool(verify)]

use std::marker::PhantomData;
use std::mem;

#[verify::opaque]
pub struct RwLock<T> {
    marker: PhantomData<T>,
}

#[verify::opaque]
pub struct RwLockWriteGuard<'a, T> {
    marker: PhantomData<&'a mut T>,
}

impl<T> RwLock<T> {
    #[verify::opaque]
    pub fn write(&self) -> RwLockWriteGuard<'_, T> {
        unimplemented!()
    }
}

impl<T> RwLockWriteGuard<'_, T> {
    #[verify::opaque]
    pub fn get_mut(&mut self) -> &mut T {
        unimplemented!()
    }
}

pub struct Node {
    pub children: Vec<u32>,
}

pub fn revoke_children(node_ref: &RwLock<Node>) -> u32 {
    let mut node = node_ref.write();

    let children = mem::take(&mut node.get_mut().children);
    drop(node); // Release the lock before looping

    let mut sum = 0;
    for child in children {
        sum += child;
    }
    sum
}
