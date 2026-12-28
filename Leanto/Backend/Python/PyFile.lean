import Leanto.Backend.Python.PyTree
import Leanto.Backend.Python.PyParts
import Leanto.Backend.Dyn.Stmts
/-!
# What a Python file is compared with
-/
namespace Leanto.Backend.Python.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)
open Check.Read Leanto.Backend.Tree Leanto.Backend.Dyn.Tree

/-- Python has no `switch` that the versions it is written for know: a chain of tests. -/
def how : How where
  before c ss := Parts.parted (ty c) (c.vars.map (·.1) ++ c.unset) ss
  switch r c k as d := chain r c wr k as d
  -- (an annotation without a value does nothing)
  declares := false

end Leanto.Backend.Python.Tree
