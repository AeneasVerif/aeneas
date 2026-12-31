import SignedRemOverflow

open Aeneas.Std signed_rem_overflow

-- Rust's #[verify::test] checks for success; check the failing translations directly.
#guard (rem_i32 core.num.I32.MIN (-1)#i32).match matches .vis (.fail .integerOverflow) _
#guard (rem_i8 core.num.I8.MIN (-1)#i8).match matches .vis (.fail .integerOverflow) _
#guard (rem_i32 1#i32 0#i32).match matches .vis (.fail .divisionByZero) _
