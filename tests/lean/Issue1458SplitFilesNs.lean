import Issue1458SplitFilesNs.Funs

open Aeneas Aeneas.Std Result

namespace issue_1458_ns.sub

#guard (call_r1 5#u32).reducesTo 6#u32
#guard (call_r2 5#u32).reducesTo 6#u32
#guard (call_use_both { v := 10#u32 } { v := 32#u32 }).reducesTo 42#u32

end issue_1458_ns.sub
