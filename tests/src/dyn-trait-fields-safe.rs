//@ [!lean] skip
//! These trait objects cannot move an untracked mutable borrow out of a field.

pub trait Tr {}

pub struct StaticObject {
    pub inner: Box<dyn Tr + 'static>,
}

pub struct SharedObject {
    pub inner: &'static (dyn Tr + 'static),
}

pub struct MutableObject<'a> {
    pub inner: &'a mut (dyn Tr + 'a),
}

pub fn wrap_static(inner: Box<dyn Tr + 'static>) -> StaticObject {
    StaticObject { inner }
}

pub fn roundtrip_shared(x: SharedObject) -> SharedObject {
    x
}

pub fn roundtrip_mut<'a>(x: MutableObject<'a>) -> MutableObject<'a> {
    x
}
