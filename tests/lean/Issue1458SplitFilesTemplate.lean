-- Direct type-level verification of the generated `FunsExternal_Template.lean`
-- axiom signatures (independent of handwritten `FunsExternal.lean`).
import Issue1458SplitFiles.FunsExternal_Template

open Aeneas Aeneas.Std Result

example :
    (_root_.m2.use_outer_trans : _root_.issue_1458_split_files.TransT → Result Std.U32)
      = _root_.m2.use_outer_trans := rfl

example :
    (_root_.use_amb_root : _root_.AmbT → Result Std.U32)
      = _root_.use_amb_root := rfl

example :
    (_root_.issue_1458_split_files.m5.use_root_opaque : _root_.RootOpaqueT → Result Std.U32)
      = _root_.issue_1458_split_files.m5.use_root_opaque := rfl

example :
    (_root_.issue_1458_split_files.m6.use_outer_trans6
        : _root_.issue_1458_split_files.OuterTransT → Result Std.U32)
      = _root_.issue_1458_split_files.m6.use_outer_trans6 := rfl
