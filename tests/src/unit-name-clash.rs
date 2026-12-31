//@ [!lean] skip
//@ [lean] known-failure
//@ no-check-output

// A Rust type named Unit must collide with Lean's built-in Unit instead of
// shadowing the unit type used in the translation of `f`.
pub enum Unit {
    Day,
}

pub fn f() {}
