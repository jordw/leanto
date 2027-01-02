import LeantoFiles.TypeScript
import Leanto.Backend.TypeScript.Model
import Leanto.Backend.Check.Quote
import Leanto.Backend.TypeScript.TS
import Leanto.Backend.TypeScript.RtTree
/-!
# rt.ts

`rtText` is the runtime that gen writes beside generated code: the text of `rtFile` (RtTree.lean), and after it marks.ts. `rt` is that
tree's functions, and the theorems (RuntimeProof.lean) are about it: a change to a function of the tree is a change to what they say. marks.ts is
by hand, and trusted: what it does with an object's mark, and the message of an error, are no part of the trees, and the model gives its
functions their meaning (`eval`).
-/
namespace Leanto.Backend.TypeScript
open Check.Read (Fun)
open Lean

/-- The runtime, as gen writes it. -/
def rtText : String := rtFile.text ++ "\n" ++ LeantoFiles.TypeScript.marks

elab "rt_functions" : term => do
  unless rtFile.odd.isEmpty do throwError "rt.ts can't be written: {rtFile.odd}"
  return toExpr rtFile.functions

/-- The functions of rt.ts. -/
def rt : List Fun := rt_functions

end Leanto.Backend.TypeScript
