-- Concrete definitions matching `TypesExternal_Template.lean`.
module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error

structure m2.TransT where
  dummy : Bool

structure RootOpaqueT where
  a : Std.U32

structure AmbT where
  a : Std.U32

structure issue_1458_split_files.AmbT where
  b : Bool

structure issue_1458_split_files.OpaqueRecHolder where
  x : Std.U32
