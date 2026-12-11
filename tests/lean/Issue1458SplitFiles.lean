import Issue1458SplitFiles.Funs

open Aeneas Aeneas.Std Result

namespace issue_1458_split_files

#guard (top_caller 5#u32).reducesTo 6#u32
#guard (m.call_ext_fn 5#u32).reducesTo 15#u32
#guard (m.call_holder_rec 5#u32).reducesTo 6#u32
#guard (call_use_outer_trans { val := 40#u32 }).reducesTo 42#u32
#guard (call_r3 5#u32).reducesTo 6#u32
#guard (m4.call_r4 5#u32).reducesTo 6#u32
#guard (call_r5 { a := 10#u32 }).reducesTo 13#u32
#guard (call_r6 { a := 10#u32 }).reducesTo 14#u32
#guard (call_r7 { a := 10#u32 }).reducesTo 15#u32
#guard (OpaqueRecHolder.call_outer_mk_and_rec 5#u32).reducesTo 25#u32

end issue_1458_split_files
