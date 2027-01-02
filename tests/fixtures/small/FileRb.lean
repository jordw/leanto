import Leanto.Backend.Ruby.RbText
import Leanto.Frontend.TwinRun
import tests.fixtures.small.Fixtures.CallbacksOrder
import tests.fixtures.small.Fixtures.Unions
import Examples.Cart
import Examples.Consent
import Examples.Money
import tests.fixtures.small.MutateTree
/-!
# Theorems about whole Ruby files

As FilePy.lean: the kernel proves of the file that has `f` and `g` that a call of each, under the name that the host calls, gives what Lean gives.
And a file that was changed is refused.
-/
open Lean Meta Elab Command Term Leanto.Frontend Leanto.Backend.Ruby Leanto.Backend.Check.Code

namespace Small.FileRb

/-- Without the checks that refuse what the host passes in. -/
partial def bare (f : RbFile) : RbFile := { f with fns := f.fns.map fun (d, g) => (d, { g with body := g.body.filter (!· matches .run _) }) }
/-- Every file that has one thing in a method or a class changed. -/
def changed (f : RbFile) : List (String × RbFile) :=
  ((oneOf (fun (d, g) => (Fun.mutants g).map fun (w, h) => (s!"{g.name}: {w}", (d, h))) f.fns).map fun (w, fns) => (w, { f with fns })) ++
  ((oneOf (fun g => (Fun.mutants g).map fun (w, h) => (s!"{g.name}: {w}", h)) f.hidden).map fun (w, hidden) => (w, { f with hidden }))
/-- The file with each class changed as `h` does. -/
def classes (h : RbClass → RbClass) (f : RbFile) : RbFile := { f with items := f.items.map fun | .cls c => .cls (h c) | .union d n cs => .union d n (cs.map h) | i => i }

elab "#file_rb " ids:ident+ : command => liftTermElabM <| withoutModifyingEnv do
  let roots ← ids.toList.mapM fun i => realizeGlobalConstNoOverloadWithInfo i.raw
  let base := roots.head! ++ `rbFile
  let (st, all) ← HostTwin.translateWith base roots true
  let (file, pub) ← moduleText st roots ["Shop", "Api"]
  let pub := pub.map fun (f, n) => (f.name, n)
  proveAll base st false
  let cfg := Leanto.Backend.cfgOf st
  let (thms, bad) ← proveFile file cfg base st all roots pub
  unless bad.isEmpty && thms.length == all.length do throwError "{thms.length} of {all.length}; not covered: {bad}\n{file.text}"

  let taken (f : RbFile) : TermElabM Bool := return (← proveFile f cfg (base ++ `changed) st all roots pub (look := true)).2.isEmpty
  let refused (what : String) (f : RbFile) : TermElabM Unit := do if ← taken f then throwError "taken: {what}\n{f.text}"
  let more (i : RbItem) : RbFile := { file with items := file.items ++ [i] }
  let other (n : String) (b : List S) : List String × Fun := ([], ⟨n, [("x", "")], b⟩)
  -- names that are Ruby's or none, what the file's module or another file has, and no method
  refused "a name that is code" (more (.cls { name := "T; X = 1; class Y" }))
  refused "a module that is code" { file with modules := ["Shop", "Api; exit"] }
  refused "another Rt" (more (.cls { name := "Rt" }))
  refused "a module called Rt" { file with modules := ["Rt", "Api"] }
  refused "a value that is code" (more (.enum [] "T" ["a].freeze; exit; [:b"]))
  refused "a comment that ends" (more (.enum ["a\nexit"] "T" ["a"]))
  refused "another runtime" { file with rt := "../rt" }
  refused "one file more" { file with requires := [("::Other", "other")] }
  refused "a file that is code" { file with requires := [("::Other", "#{exit}")] }
  refused "no method" { modules := file.modules }
  refused "a method that isn't the program's" { file with fns := file.fns ++ [other "other" [.ret (.id "x")]] }
  refused "a method that no others can call" { file with fns := file.fns.drop 1, hidden := (file.fns.take 1).map (·.2) }
  refused "the methods twice" { file with fns := file.fns ++ file.fns }
  refused "a form that Ruby hasn't" { file with fns := file.fns ++ [other "other" [.brk]] }
  if file.items.any (!· matches .enum ..) then
    refused "the types twice" { file with items := file.items ++ file.items }
    let change (what : String) (h : RbClass → RbClass) : TermElabM Unit := do
      let f := classes h file
      if f.text == file.text then throwError "no change: {what}"
      refused what f
    change "a field more" fun c => { c with fields := "more" :: c.fields, inits := .id "more" :: c.inits }
    change "a field that is another" fun c => { c with fields := c.fields.map (· ++ "x") }
    change "a field less" fun c => { c with fields := c.fields.drop 1, inits := c.inits.drop 1 }
    change "a class that changes what it is given" fun c => { c with inits := c.inits.map fun _ => .id "nil" }
    change "a class of another name" fun c => { c with name := c.name ++ "X" }
    change "a class of another module" fun c => { c with of := some "Other" }
  -- one thing for another, wherever there is one; but that a check is left out isn't what the theorems are about, nor what its error says
  let mut n : Nat := 0
  for (w, f) in changed file do if ← taken f then (unless (bare f).text == (bare file).text do refused w f) else n := n + 1
  if n < 20 then throwError m!"only {n} refused"

#file_rb Examples.Cart.subtotal Examples.Cart.tierPct
#file_rb Small.Fixtures.CallbacksOrder.andOrder Small.Fixtures.CallbacksOrder.argOrder Small.Fixtures.CallbacksOrder.ifOrder
#file_rb Examples.Money.splitCharge
#file_rb Small.Fixtures.Unions.cmdSize Small.Fixtures.Unions.cmdTotal

end Small.FileRb
