-- Concrete definitions matching `FunsExternal_Template.lean`.
module
public import Aeneas
public import Issue1458SplitFiles.Types
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
open issue_1458_split_files

def Holder.rec (x : Std.U32) : Result Std.U32 :=
  x + 1#u32

def ext_fn (x : Std.U32) : Result Std.U32 :=
  x + 10#u32

def m2.use_outer_trans
  (t : _root_.issue_1458_split_files.TransT) : Result Std.U32 :=
  t.val + 2#u32

def r3_fn (x : Std.U32) : Result Std.U32 :=
  x + 1#u32

def use_amb_root (t : _root_.AmbT) : Result Std.U32 :=
  t.a + 5#u32

def issue_1458_split_files.r3_fn (x : Std.U32) : Result Std.U32 :=
  x + 999#u32

def issue_1458_split_files.m4.r4_fn (x : Std.U32) : Result Std.U32 :=
  x + 999#u32

def issue_1458_split_files.m5.use_root_opaque
  (t : _root_.RootOpaqueT) : Result Std.U32 :=
  t.a + 3#u32

def issue_1458_split_files.m6.use_outer_trans6
  (t : _root_.issue_1458_split_files.OuterTransT) : Result Std.U32 :=
  t.a + 4#u32
