//@ [!lean] skip
//! In Lean, a local variable shadows the namespaces which have the same name:
//! if there is a local variable `state`, then `state.Account` is elaborated as
//! a projection of this variable rather than as a reference to the definition
//! `state.Account`. We check that we rename such variables.

pub mod state {
    pub struct Account {
        pub balance: u32,
    }

    pub enum Kind {
        Empty,
        Full,
    }

    pub fn zero() -> u32 {
        0
    }
}

/// The input has the same name as the module, and we refer to the module in
/// the signature and in the body.
pub fn mk_account(state: u32) -> state::Account {
    state::Account { balance: state }
}

/// We match over the variants of a type defined in the module (the patterns
/// refer to the module) and call a function defined in the module.
pub fn kind_to_u32(state: state::Kind, full: u32) -> u32 {
    match state {
        state::Kind::Empty => state::zero(),
        state::Kind::Full => full,
    }
}

/// The variable is introduced by a let-binding.
pub fn add_zero(x: u32) -> u32 {
    let state = x;
    state + state::zero()
}

/// The variable is a field projection away from the module's type.
pub fn balance(state: &state::Account) -> u32 {
    state.balance
}
