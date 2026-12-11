//@ [!lean] skip
#![feature(register_tool)]
#![register_tool(verify)]

//! Regression test for issue #1458: Lean namespace shadowing when a declaration
//! inside a submodule, impl block, or trait shares a suffix with an outer
//! declaration.

// ============================================================================
// Case 1 (#1458): submodule function shadowing a root function
// ============================================================================

pub fn f(x: u32) -> u32 {
    x + 1
}

pub mod m {
    pub fn f(x: u32) -> u32 {
        super::f(x)
    }
}

#[verify::test]
pub fn test_case1_submodule_same_name() {
    assert!(m::f(5) == 6);
}

// ============================================================================
// Case 2 (#1458): trait impl associated const shadowing a root const
// ============================================================================

pub const LEN: usize = 12;

pub struct S;

pub trait Consts {
    const LEN: usize;
}

impl Consts for S {
    const LEN: usize = LEN;
}

#[verify::test]
pub fn test_case2_assoc_const() {
    assert!(S::LEN == 12);
}

// ============================================================================
// Case 3 (#1458): silent miscompilation via structural recursion capture
// ============================================================================

pub enum List<T> {
    Cons(T, Box<List<T>>),
    Nil,
}

pub fn len<T>(l: &List<T>) -> u32 {
    match l {
        List::Nil => 100,
        List::Cons(_, t) => 1 + len(t),
    }
}

pub mod n {
    use super::List;

    pub fn len<T>(l: &List<T>) -> u32 {
        match l {
            List::Nil => 0,
            List::Cons(_, t) => super::len(t),
        }
    }
}

#[verify::test]
pub fn test_case3_silent_recursion_capture() {
    let l = List::Cons(1u32, Box::new(List::Nil));
    assert!(n::len(&l) == 100);
}

// ============================================================================
// S1: silent miscompilation without recursion (distinct caller name)
// ============================================================================

pub fn f1(x: u32) -> u32 {
    x + 1
}

pub mod m1 {
    pub fn f1(x: u32) -> u32 {
        x + 100
    }

    pub fn g(x: u32) -> u32 {
        super::f1(x)
    }
}

#[verify::test]
pub fn test_s1_silent_sibling_capture() {
    assert!(m1::g(5) == 6);
}

// ============================================================================
// S2: type and struct field capture
// ============================================================================

pub struct T {
    pub val: u32,
}

pub mod m2 {
    pub struct T {
        pub other: bool,
    }

    pub struct WrapRoot {
        pub inner: super::T,
    }

    pub fn use_root_t(x: super::T) -> u32 {
        x.val
    }

    pub fn make_wrap(v: u32) -> WrapRoot {
        WrapRoot {
            inner: super::T { val: v },
        }
    }
}

#[verify::test]
pub fn test_s2_type_and_field_capture() {
    assert!(m2::use_root_t(T { val: 42 }) == 42);
    let w = m2::make_wrap(7);
    assert!(w.inner.val == 7);
}

// ============================================================================
// S3: nested non-root module shadowing (p::p::h calling p::h)
// ============================================================================

pub mod p {
    pub fn h(x: u32) -> u32 {
        x + 10
    }

    pub mod p {
        pub fn h(x: u32) -> u32 {
            super::h(x)
        }
    }
}

#[verify::test]
pub fn test_s3_nested_non_root_module() {
    assert!(p::p::h(5) == 15);
}

// ============================================================================
// S4: struct field projector capturing a root function
// ============================================================================

pub fn helper(x: u32) -> u32 {
    x + 3
}

pub struct HasField {
    pub helper: u32,
}

impl HasField {
    pub fn call_root(&self) -> u32 {
        helper(self.helper)
    }
}

#[verify::test]
pub fn test_s4_field_projector_capture() {
    let s = HasField { helper: 42 };
    assert!(s.call_root() == 45);
}

// ============================================================================
// S5: trait declaration and trait impl captured by submodule trait
// ============================================================================

pub trait Tr {
    fn tag(&self) -> u32;
}

pub mod m3 {
    pub trait Tr {
        fn other(&self) -> bool;
    }

    pub struct LocalImpl;

    impl super::Tr for LocalImpl {
        fn tag(&self) -> u32 {
            77
        }
    }

    pub fn call_root_tr<X: super::Tr>(x: &X) -> u32 {
        x.tag()
    }
}

#[verify::test]
pub fn test_s5_trait_decl_and_impl_capture() {
    let x = m3::LocalImpl;
    assert!(m3::call_root_tr(&x) == 77);
}

// ============================================================================
// S6: submodule named identically to the crate namespace
// ============================================================================

pub mod issue_1458_namespace_shadowing {
    pub fn f(x: u32) -> u32 {
        x + 1000
    }

    pub fn call_root_f(x: u32) -> u32 {
        super::f(x)
    }
}

#[verify::test]
pub fn test_s6_crate_named_submodule() {
    assert!(issue_1458_namespace_shadowing::call_root_f(5) == 6);
}

// ============================================================================
// S7: trait default method captured by trait method projector
// ============================================================================

pub fn default_helper(x: u32) -> u32 {
    x + 20
}

pub trait WithDefault {
    fn default_helper(&self, x: u32) -> u32 {
        default_helper(x)
    }
}

pub struct DefaultImpl;

impl WithDefault for DefaultImpl {}

#[verify::test]
pub fn test_s7_trait_default_method_capture() {
    let d = DefaultImpl;
    assert!(d.default_helper(5) == 25);
}

// ============================================================================
// S8: struct constructor capture (RecPair.mk vs m4.RecPair.mk)
// ============================================================================

pub struct RecPair {
    pub a: u32,
    pub next: Option<Box<RecPair>>,
}

pub mod m4 {
    pub struct RecPair {
        pub x: bool,
        pub next: Option<Box<RecPair>>,
    }

    pub fn mk_root(a: u32) -> super::RecPair {
        super::RecPair { a, next: None }
    }
}

#[verify::test]
pub fn test_s8_struct_constructor_capture() {
    let p = m4::mk_root(3);
    assert!(p.a == 3);
}

// ============================================================================
// S9: enum variant capture in expressions and match patterns
// ============================================================================

pub enum Color {
    Red(u32),
    Blue,
}

pub mod m5 {
    pub enum Color {
        Red(bool),
        Blue,
    }

    pub fn mk_root(v: u32) -> super::Color {
        super::Color::Red(v)
    }

    pub fn match_root(c: super::Color) -> u32 {
        match c {
            super::Color::Red(n) => n + 1,
            super::Color::Blue => 0,
        }
    }
}

#[verify::test]
pub fn test_s9_enum_variant_capture() {
    let c = m5::mk_root(9);
    assert!(m5::match_root(c) == 10);
}

// ============================================================================
// S10: trait implementation reference capture
// ============================================================================

pub trait Tagged {
    fn id() -> u32;
}

pub struct RootS;

impl Tagged for RootS {
    fn id() -> u32 {
        11
    }
}

pub fn get_id<X: Tagged>() -> u32 {
    X::id()
}

pub mod m6 {
    pub struct RootS;

    impl super::Tagged for RootS {
        fn id() -> u32 {
            99
        }
    }

    pub fn call_root_impl() -> u32 {
        super::get_id::<super::RootS>()
    }
}

#[verify::test]
pub fn test_s10_trait_impl_ref_capture() {
    assert!(m6::call_root_impl() == 11);
}

// ============================================================================
// S11: recursive struct (inductive + field projectors + simp lemmas)
// ============================================================================

pub mod m7 {
    pub struct T {
        pub bad: bool,
    }

    pub struct RecWrap {
        pub inner: super::T,
        pub next: Option<Box<RecWrap>>,
    }

    pub fn unwrap_val(r: &RecWrap) -> u32 {
        r.inner.val
    }
}

#[verify::test]
pub fn test_s11_recursive_struct_projectors_and_lemmas() {
    let r = m7::RecWrap {
        inner: T { val: 88 },
        next: None,
    };
    assert!(m7::unwrap_val(&r) == 88);
}

// ============================================================================
// S12: self-recursive + shadowed root call, and mutual recursion across modules
// ============================================================================

pub fn count_down(n: u32) -> u32 {
    n + 50
}

pub mod m8 {
    pub fn count_down(n: u32) -> u32 {
        if n == 0 {
            super::count_down(0)
        } else {
            count_down(n - 1) + 1
        }
    }
}

pub fn ping(n: u32) -> u32 {
    if n == 0 {
        100
    } else {
        m9::ping(n - 1)
    }
}

pub mod m9 {
    pub fn ping(n: u32) -> u32 {
        if n == 0 {
            1
        } else {
            super::ping(n - 1)
        }
    }
}

#[verify::test]
pub fn test_s12_recursion_and_mutual_recursion() {
    assert!(m8::count_down(3) == 53);
    assert!(m9::ping(1) == 100);
    assert!(m9::ping(2) == 1);
}

// ============================================================================
// S13: Lean auto-generated structure/inductive auxiliary name (`rec`)
// ============================================================================

pub fn rec(x: u32) -> u32 {
    x + 4
}

pub struct HasRec {
    pub v: u32,
}

impl HasRec {
    pub fn call_root_rec(&self) -> u32 {
        rec(self.v)
    }
}

#[verify::test]
pub fn test_s13_auto_generated_rec_capture() {
    let h = HasRec { v: 10 };
    assert!(h.call_root_rec() == 14);
}

// ============================================================================
// S14: multi-segment references to Lean auto-generated inductive suffixes
//      (`Foo.rec`, `MultiEnum.ctorElim`)
// ============================================================================

pub struct MultiFoo;

impl MultiFoo {
    pub fn rec(x: u32) -> u32 {
        x + 11
    }
}

pub struct MultiEnum;

impl MultiEnum {
    #[allow(non_snake_case)]
    pub fn ctorElim(x: u32) -> u32 {
        x + 13
    }
}

pub mod m10 {
    pub struct MultiFoo {
        pub v: u32,
    }

    pub enum MultiEnum {
        A,
        B(u32),
    }

    pub fn caller(x: u32) -> u32 {
        super::MultiFoo::rec(x) + super::MultiEnum::ctorElim(x)
    }
}

#[verify::test]
pub fn test_s14_multi_segment_auto_suffixes() {
    assert!(m10::caller(5) == 34);
}

// ============================================================================
// S15: enum `@[discriminant]` generated `read_discriminant` capture
// ============================================================================

pub fn read_discriminant(x: u32) -> u32 {
    x + 17
}

pub enum DiscrEnum {
    A,
    B(u32),
}

impl DiscrEnum {
    pub fn call_outer_read_discriminant(&self) -> u32 {
        read_discriminant(5)
    }
}

#[verify::test]
pub fn test_s15_enum_read_discriminant_capture() {
    let e = DiscrEnum::B(1);
    assert!(e.call_outer_read_discriminant() == 22);
}

// ============================================================================
// S16: constructor/variant auto-generated sub-constants (`inj`, `elim`)
// ============================================================================

#[allow(non_snake_case)]
pub mod Palette {
    pub mod Crimson {
        pub fn inj(x: u32) -> u32 {
            x + 19
        }

        pub fn elim(x: u32) -> u32 {
            x + 21
        }
    }
}

pub mod m11 {
    pub enum Palette {
        Crimson(u32),
        Azure,
    }

    pub fn caller(x: u32) -> u32 {
        crate::Palette::Crimson::inj(x) + crate::Palette::Crimson::elim(x)
    }
}

#[verify::test]
pub fn test_s16_constructor_sub_constants_capture() {
    assert!(m11::caller(5) == 50);
}

// ============================================================================
// S17: recursive struct field projector `_simpLemma_` capture
// ============================================================================

pub mod simp_field {
    #[allow(non_snake_case)]
    pub fn _simpLemma_(x: u32) -> u32 {
        x + 23
    }
}

pub mod m12 {
    pub struct RecNode {
        pub simp_field: u32,
        pub next: Option<Box<RecNode>>,
    }

    impl RecNode {
        pub fn call_outer_simp(&self) -> u32 {
            crate::simp_field::_simpLemma_(self.simp_field)
        }
    }
}

#[verify::test]
pub fn test_s17_recursive_struct_simp_lemma_capture() {
    let r = m12::RecNode {
        simp_field: 7,
        next: None,
    };
    assert!(r.call_outer_simp() == 30);
}

// ============================================================================
// S18: Lean `def` reserved equational/cases theorem capture (`eq_def`, `fun_cases`)
// ============================================================================

pub fn eq_def(x: u32) -> u32 {
    x + 29
}

pub fn fun_cases(x: u32) -> u32 {
    x + 31
}

pub fn def_prefix(x: u32) -> u32 {
    x + 1
}

pub mod def_prefix {
    pub fn caller(x: u32) -> u32 {
        super::eq_def(x) + super::fun_cases(x)
    }
}

#[verify::test]
pub fn test_s18_def_reserved_theorems_capture() {
    assert!(def_prefix::caller(5) == 70);
}

// ============================================================================
// Positive witness: unshadowed references must remain unqualified
// ============================================================================

pub fn plain_callee(x: u32) -> u32 {
    x + 2
}

pub mod plain_mod {
    pub fn plain_caller(x: u32) -> u32 {
        super::plain_callee(x)
    }
}

#[verify::test]
pub fn test_positive_witness_unshadowed() {
    assert!(plain_mod::plain_caller(5) == 7);
}
