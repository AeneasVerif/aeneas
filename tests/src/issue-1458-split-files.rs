//@ [!lean] skip
//@ [lean] subdir=Issue1458SplitFiles
//@ [lean] aeneas-args=-split-files
#![feature(register_tool)]
#![register_tool(verify)]

//! Regression test for issue #1458 under `-split-files`: cross-shadowing
//! between root-level opaque declarations (`TypesExternal` / `FunsExternal`)
//! and declarations inside `namespace <ns>` (`Types` / `Funs`).

pub struct Holder {
    pub v: u32,
}

impl Holder {
    #[verify::opaque]
    pub fn rec(x: u32) -> u32 {
        x + 1
    }
}

// Top-level (unprefixed) caller inside `namespace <ns>` referencing an `AtRoot`
// opaque declaration whose name collides with `<ns>.Holder.rec`.
pub fn top_caller(x: u32) -> u32 {
    Holder::rec(x)
}

#[verify::opaque]
pub fn ext_fn(x: u32) -> u32 {
    x + 10
}

pub mod m {
    pub fn ext_fn(x: u32) -> u32 {
        x + 999
    }

    pub fn call_ext_fn(x: u32) -> u32 {
        super::ext_fn(x)
    }

    pub fn call_holder_rec(x: u32) -> u32 {
        super::Holder::rec(x)
    }
}

pub struct TransT {
    pub val: u32,
}

pub mod m2 {
    #[verify::opaque]
    pub struct TransT {
        pub dummy: bool,
    }

    // In `FunsExternal_Template.lean` (at Lean root with `open <ns>`),
    // `m2.TransT` at root shadows `<ns>.TransT` unless qualified.
    #[verify::opaque]
    pub fn use_outer_trans(t: &super::TransT) -> u32 {
        t.val + 2
    }
}

pub fn call_use_outer_trans(t: &TransT) -> u32 {
    m2::use_outer_trans(t)
}

// Cross-space captures under default `-split-files` (`AtRoot` <-> `InNamespace`):
// - `AtRoot` `issue_1458_split_files.r3_fn` captures `AtRoot` `r3_fn` inside `namespace <ns>`.
// - `AtRoot` `issue_1458_split_files.m4.r4_fn` captures `InNamespace` `r4_fn` inside `m4.call_r4`.
// - In `FunsExternal_Template.lean`, `InNamespace` `<ns>.m5.RootOpaqueT` and
//   `<ns>.m6.OuterTransT` capture `AtRoot` `RootOpaqueT` and `InNamespace` `OuterTransT`.
// - Under `open <ns>` at root, `AtRoot` `AmbT` and `AtRoot` `<ns>.AmbT` are ambiguous.
// - An opaque `AtRoot` type `issue_1458_split_files.OpaqueRecHolder` concretized as
//   a `structure` in `TypesExternal.lean` generates `.rec` and `.mk` at `<ns>.OpaqueRecHolder.*`.

#[verify::opaque]
pub fn r3_fn(x: u32) -> u32 {
    x + 1
}

pub fn call_r3(x: u32) -> u32 {
    r3_fn(x)
}

pub fn r4_fn(x: u32) -> u32 {
    x + 1
}

pub mod m4 {
    pub fn call_r4(x: u32) -> u32 {
        super::r4_fn(x)
    }
}

#[verify::opaque]
pub struct RootOpaqueT {
    pub a: u32,
}

pub mod m5 {
    pub struct RootOpaqueT {
        pub b: bool,
    }
}

pub struct OuterTransT {
    pub a: u32,
}

pub mod m6 {
    pub struct OuterTransT {
        pub b: bool,
    }
}

#[verify::opaque]
pub struct AmbT {
    pub a: u32,
}

#[verify::opaque]
pub fn use_amb_root(t: &AmbT) -> u32 {
    t.a + 5
}

pub fn mk(x: u32) -> u32 {
    x + 7
}

pub fn rec(x: u32) -> u32 {
    x + 8
}

#[allow(non_snake_case)]
pub mod OpaqueRecHolder {
    pub fn call_outer_mk_and_rec(x: u32) -> u32 {
        crate::mk(x) + crate::rec(x)
    }
}

pub mod issue_1458_split_files {
    #[verify::opaque]
    pub fn r3_fn(x: u32) -> u32 {
        x + 999
    }

    pub mod m4 {
        #[verify::opaque]
        pub fn r4_fn(x: u32) -> u32 {
            x + 999
        }
    }

    pub mod m5 {
        #[verify::opaque]
        pub fn use_root_opaque(t: &crate::RootOpaqueT) -> u32 {
            t.a + 3
        }
    }

    pub mod m6 {
        #[verify::opaque]
        pub fn use_outer_trans6(t: &crate::OuterTransT) -> u32 {
            t.a + 4
        }
    }

    #[verify::opaque]
    pub struct AmbT {
        pub b: bool,
    }

    #[verify::opaque]
    pub struct OpaqueRecHolder {
        pub x: u32,
    }
}

pub fn call_r5(t: &RootOpaqueT) -> u32 {
    issue_1458_split_files::m5::use_root_opaque(t)
}

pub fn call_r6(t: &OuterTransT) -> u32 {
    issue_1458_split_files::m6::use_outer_trans6(t)
}

pub fn call_r7(t: &AmbT) -> u32 {
    use_amb_root(t)
}
