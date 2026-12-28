//@ [!lean] skip
//@ [lean] subdir=Issue1458SplitFilesNs
//@ [lean] aeneas-args=-split-files -namespace issue_1458_ns.sub
#![feature(register_tool)]
#![register_tool(verify)]

//! Regression test for issue #1458 under `-split-files` with a multi-segment
//! `-namespace issue_1458_ns.sub`: parent namespace prefix captures between
//! `AtRoot` and `InNamespace` declarations.

#[verify::opaque]
pub fn f(x: u32) -> u32 {
    x + 1
}

// Under `namespace issue_1458_ns.sub`, Lean probes `issue_1458_ns.sub.f` then
// `issue_1458_ns.f` before `_root_.f`; `AtRoot` `issue_1458_ns.f` would capture it.
pub fn call_r1(x: u32) -> u32 {
    f(x)
}

// Transparent `InNamespace` `g` has global name `issue_1458_ns.sub.g`.
pub fn g(x: u32) -> u32 {
    x + 999
}

pub mod sub {
    #[verify::opaque]
    pub fn g(x: u32) -> u32 {
        x + 1
    }
}

// Under `namespace issue_1458_ns.sub`, calling `AtRoot` `sub.g` probes
// `issue_1458_ns.sub.sub.g`, then parent `issue_1458_ns` + `sub.g` = `issue_1458_ns.sub.g`!
pub fn call_r2(x: u32) -> u32 {
    sub::g(x)
}

pub struct OuterT {
    pub v: u32,
}

#[verify::opaque]
pub struct RootT {
    pub v: u32,
}

pub mod issue_1458_ns {
    #[verify::opaque]
    pub fn f(x: u32) -> u32 {
        x + 999
    }

    #[verify::opaque]
    pub struct OuterT {
        pub dummy: bool,
    }

    #[verify::opaque]
    pub struct RootT {
        pub dummy: bool,
    }

    // In `FunsExternal_Template.lean` (at Lean root with `open issue_1458_ns.sub`),
    // `issue_1458_ns.OuterT` and `issue_1458_ns.RootT` capture both parameter types.
    #[verify::opaque]
    pub fn use_both(o: &crate::OuterT, r: &crate::RootT) -> u32 {
        o.v + r.v
    }
}

pub fn call_use_both(o: &OuterT, r: &RootT) -> u32 {
    issue_1458_ns::use_both(o, r)
}
