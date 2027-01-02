import Lean
/-! How a generated file names what other models' files have. -/
namespace Leanto.Backend
open Lean

structure Links where
  /-- functions of the program, by their names there: `RatesMod.stepCore` -/
  fns : List (String × String) := []
  /-- the import that has a type -/
  types : List (Name × String) := []
  /-- the imports that there can be, and their paths; the file has those that it names -/
  imports : List (String × String) := []
/-- What `n`, of the type `c`'s file, is called. -/
def Links.named (L : Links) (c : Name) (n : String) : String := match L.types.lookup c with | some g => g ++ "." ++ n | none => n

end Leanto.Backend
