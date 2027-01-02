import Leanto.Backend.Python.PyText
import Leanto.Frontend.TwinRun
import tests.fixtures.small.Fixtures.CallbacksOrder
import Examples.Cart
import Examples.Money
import tests.fixtures.small.MutateTree
/-!
# Theorems about whole Python files

The kernel proves of the file that has `f` and `g` that a call of each, under the name that the host calls, gives what Lean gives. And a file
that was changed is refused.
-/
open Lean Meta Elab Command Term Leanto.Frontend Leanto.Backend.Python Leanto.Backend.Check.Code

namespace Small.FilePy

/-- The file with the item `i` changed. -/
def put (f : PyFile) (i : Nat) (x : PyItem) : PyFile := { f with items := f.items.set i x }
/-- Without the checks that refuse what the host passes in. -/
def unchecked (f : PyFile) : PyFile :=
  let bare (b : List S) : List S := b.filter fun
    -- (or nothing, where the change left that out)
    | .ifS _ [] [] => false
    | .ifS _ [.run (.call (.id "raise") _)] [] => false
    | _ => true
  { f with items := f.items.map fun | .func d g ts r => .func d { g with body := bare g.body } ts r | .record d n ps fs cs => .record d n ps fs (bare cs) | x => x }
/-- Every file that has one thing in a function or a class changed. -/
def changed (f : PyFile) : List (String × PyFile) := f.items.zipIdx.flatMap fun (x, i) => match x with
  | .func d g ts r => (Fun.mutants g).map fun (w, h) => (s!"{g.name}: {w}", put f i (.func d h (ts.take h.params.length) r))
  | .record d n ps fs cs => (bodies cs).map fun (w, cs) => (s!"{n}: {w}", put f i (.record d n ps fs cs))
  | _ => []

elab "#file_py " ids:ident+ : command => liftTermElabM <| withoutModifyingEnv do
  let roots ← ids.toList.mapM fun i => realizeGlobalConstNoOverloadWithInfo i.raw
  let base := roots.head! ++ `pyFile
  let (st, all) ← HostTwin.translateWith base roots true
  let (file, pub) ← moduleText st roots
  let pub := pub.map fun (f, n, _) => (f, n)
  proveAll base st false
  let cfg := Leanto.Backend.cfgOf st
  let (thms, bad) ← proveFile file cfg base st all roots pub
  unless bad.isEmpty && thms.length == all.length do throwError "{thms.length} of {all.length}; not covered: {bad}\n{file.text}"

  let taken (f : PyFile) : TermElabM Bool := return (← proveFile f cfg (base ++ `changed) st all roots pub (look := true)).2.isEmpty
  let refused (what : String) (f : PyFile) : TermElabM Unit := do if ← taken f then throwError "taken: {what}\n{f.text}"
  let more (x : PyItem) : PyFile := { file with items := file.items ++ [x] }
  let other (n : String) (b : List S) : PyItem := .func [] ⟨n, [("x", "")], b⟩ [.simple "int"] (.simple "int")
  -- a function or a class twice, one that isn't the program's, names that are Python's or none, and no function
  refused "a name of Python's" (more (.alias [] "int" [] (.simple "str")))
  refused "a name that is code" (more (.alias [] "T = int; x" [] (.simple "int")))
  refused "code in __all__" { file with all := file.all ++ ["f(1)"] }
  refused "a function twice" { file with items := file.items ++ file.items.filter (· matches .func ..) }
  refused "another function" (more (other "other" [.ret (.id "x")]))
  refused "another runtime" { file with rt := ".." }
  refused "no function" {}
  refused "a comment that ends" (more (.alias ["a\nx = 1"] "T" [] (.simple "int")))
  refused "a type that isn't declared" { file with notes := [], items := file.items.map fun | .func d g ts r => .func d { g with body := .decl "q" "int; x = 1" none :: g.body } ts r | x => x }
  for (x, i) in file.items.zipIdx do if let .record d n ps fs cs := x then
    refused "a class twice" (more x)
    refused "a field more" (put file i (.record d n ps (fs ++ [("more", .simple "int")]) cs))
    refused "a field less" (put file i (.record d n ps (fs.drop 1) cs))
    refused "a class that changes what it is given" (put file i (.record d n ps fs (.set "self" (.int 0) :: cs)))
  -- one thing for another, wherever there is one; but what a refused argument is told isn't what the theorems are about, nor is a check that
  -- is left out
  let all := changed file
  let mut n : Nat := 0
  for (w, f) in all do if ← taken f then (unless (unchecked f).text == (unchecked file).text do refused w f) else n := n + 1
  if n < 20 then throwError m!"only {n} refused"

#file_py Examples.Cart.subtotal Examples.Cart.tierPct
#file_py Small.Fixtures.CallbacksOrder.andOrder Small.Fixtures.CallbacksOrder.argOrder Small.Fixtures.CallbacksOrder.ifOrder
#file_py Examples.Money.splitCharge

end Small.FilePy
