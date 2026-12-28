-- Concrete definitions matching `FunsExternal_Template.lean`.
module
public import Aeneas
public import Issue1458SplitFilesNs.Types
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
open issue_1458_ns.sub

def f (x : Std.U32) : Result Std.U32 :=
  x + 1#u32

def sub.g (x : Std.U32) : Result Std.U32 :=
  x + 1#u32

def issue_1458_ns.f (x : Std.U32) : Result Std.U32 :=
  x + 999#u32

def issue_1458_ns.use_both
  (o : _root_.issue_1458_ns.sub.OuterT) (r : _root_.RootT) : Result Std.U32 :=
  o.v + r.v
