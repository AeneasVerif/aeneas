//@ [!lean] skip
#![feature(register_tool)]
#![register_tool(verify)]
//! Test for issue https://github.com/AeneasVerif/aeneas/issues/1395
//!
//! A `&mut` loan is still live when a loop starts, so the values behind it
//! become region abstraction inputs. A fieldless value (`None`) written through
//! that borrow has nothing to consume, and the pure translation fills the gap
//! with `()`. For `Option<()>` that is `some ()` in Lean, which type-checks:
//! the Rust value is `None`.

fn touch(_a: &mut [Option<()>; 2]) {}

pub fn array(n: u32) -> [Option<()>; 2] {
    let mut a = [Some(()), Some(())];
    a[0] = None;
    let mut i = 0;
    while i < n {
        touch(&mut a);
        i += 1;
    }
    a
}

fn peek(_x: &Option<()>) {}

pub fn borrowed_local(n: u32) -> Option<()> {
    let mut x = Some(());
    let r = &mut x;
    *r = None;
    let mut i = 0;
    while i < n {
        peek(&x);
        i += 1;
    }
    x
}

// Guards: the Lean runs these with `#guard`, so the value of each function is checked.
#[verify::test]
fn test_array() {
    assert!(matches!(array(0), [None, Some(())]));
    assert!(matches!(array(1), [None, Some(())]));
}

#[verify::test]
fn test_borrowed_local() {
    assert!(matches!(borrowed_local(0), None));
    assert!(matches!(borrowed_local(2), None));
}
