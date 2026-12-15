-- Concrete definitions matching `TypesExternal_Template.lean`.
module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error

structure RootT where
  v : Std.U32

structure issue_1458_ns.OuterT where
  dummy : Bool

structure issue_1458_ns.RootT where
  dummy : Bool
