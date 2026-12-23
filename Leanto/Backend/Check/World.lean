import Leanto.Backend.Data
/-!
# What a printer says of a module

The types and functions of a module and the names that its text gives them, for the check that the text is what was proved
(Leanto/Backend/Text.lean).
-/
namespace Leanto.Backend.Check
open Lean Meta Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data)

structure World where
  types : List (String × Data)
  sigs : Sigs
  fns : List (String × String)
  field : String → String
  /-- a constructor's name -/
  variant : String → String := id
  /-- names that no variable is given -/
  used : List String := []
/-- What is done with the text of each function, given its proved tree. -/
abbrev Look := World → String → JFn → String → MetaM Unit

end Leanto.Backend.Check
