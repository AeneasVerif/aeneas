//@ [!lean] skip
#![feature(register_tool)]
#![register_tool(verify)]
//! A loop whose body is `return match .. { .. => continue, .. }` (the shape of std's
//! `inlined_slow_read_byte`): the match arms which return are moved after the loop.

pub enum Status {
    Again,
    Failed(u32),
}

impl Status {
    pub fn is_again(&self) -> bool {
        matches!(self, Status::Again)
    }
}

pub fn read(n: u32) -> Result<u32, Status> {
    if n < 3 {
        Err(Status::Again)
    } else if n == 10 {
        Err(Status::Failed(n))
    } else {
        Ok(n - 3)
    }
}

pub fn read_value(mut n: u32) -> Option<Result<u32, Status>> {
    loop {
        return match read(n) {
            Ok(0) => None,
            Ok(x) => Some(Ok(x)),
            Err(ref e) if e.is_again() => {
                n += 1;
                continue;
            }
            Err(e) => Some(Err(e)),
        };
    }
}

#[verify::test]
pub fn test_read_value() {
    assert!(matches!(read_value(0), None));
    assert!(matches!(read_value(5), Some(Ok(2))));
    assert!(matches!(read_value(10), Some(Err(Status::Failed(10)))));
}
