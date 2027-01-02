import Leanto.Backend.Dyn.Stmts
import Leanto.Backend.Go.GoPrint
/-!
# Trees as text: what Ruby, Python and Java have in common
-/
namespace Leanto.Backend.Dyn.Layout
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data freeName)

def lines (s : String) : List String := s.splitOn "\n"
/-- `head(a, b)`, on one line if that is not long; or each argument on a line of its own, after `by_`, with `after` behind the last. -/
def call (by_ after : String) (head : String) (args : List String) : String :=
  let one := s!"{head}({", ".intercalate args})"
  if one.length ≤ 110 && !one.contains '\n' then one
  else head ++ "(\n" ++ ",\n".intercalate (args.map fun a => by_ ++ a.replace "\n" ("\n" ++ by_)) ++ after ++ ")"

/-- The variables that a function declares, with the type of each: a name may be there more than once, of other types. -/
def declared (how : Tree.How) (types : List (String × Data)) (c : Tree.Cx) (f : JFn) (ts : List Ty) : List (String × Ty) :=
  let ps := f.params.zip ts
  ps ++ Tree.scan how types { c with vars := ps.map fun (x, t) => (x, x, t) } f.body
/-- The variables of `f`, whose types are those of `ts`: in the tree, in the language (`name`: what it would call one), and their types.
None is in `used`. -/
def localsOf (how : Tree.How) (name : String → String) (types : List (String × Data)) (c : Tree.Cx) (used : List String) (f : JFn) (ts : List Ty) : List (String × String × Ty) :=
  (declared how types c f ts).foldl (init := []) fun ls (x, t) =>
    if ls.any (·.1 == x) then ls else ls ++ [(x, freeName (used ++ (ls.map (·.2.1)).reverse) (name x), t)]

end Leanto.Backend.Dyn.Layout
