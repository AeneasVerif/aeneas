-- Direct type-level verification of the generated `FunsExternal_Template.lean`
-- axiom signatures under `-namespace issue_1458_ns.sub`.
import Issue1458SplitFilesNs.FunsExternal_Template

open Aeneas Aeneas.Std Result

example :
    (_root_.issue_1458_ns.use_both
        : _root_.issue_1458_ns.sub.OuterT → _root_.RootT → Result Std.U32)
      = _root_.issue_1458_ns.use_both := rfl
