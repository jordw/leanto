import Leanto.Backend.Go.GoText
import Leanto.Frontend.TwinRun
import tests.fixtures.small.Fixtures.CallbacksOrder
import Examples.Cart
import Examples.Money
import tests.fixtures.small.MutateGo
/-!
# Theorems about whole Go files

As FileRust.lean: the kernel proves of the file that has `f` and `g` that a call of each, under the name that the host calls, gives what Lean gives.
And a file that was changed is refused.
-/
open Lean Meta Elab Command Term Leanto.Frontend Leanto.Backend.Go

namespace Small.FileGo
open Ast (Item Ty S E)

/-- Without the checks that refuse what the host passes in. -/
def unchecked (f : GoFile) : GoFile :=
  let bare (b : List S) : List S := b.filter fun
    -- (or nothing, where the change left that out)
    | .ifS none _ [] [] | .ifS none _ [.run (.call (.name ["panic"] []) _ _)] [] => false
    | _ => true
  { f with items := f.items.map fun | .fn g => .fn { g with body := bare g.body } | x => x }

elab "#file_go " ids:ident+ : command => liftTermElabM <| withoutModifyingEnv do
  let roots ← ids.toList.mapM fun i => realizeGlobalConstNoOverloadWithInfo i.raw
  let base := roots.head! ++ `goFile
  let (st, all) ← HostTwin.translateWith base roots false
  let (file, pub) ← moduleText st roots "p"
  let pub := pub.map fun (f, n, _) => (f, n)
  proveAll base st false
  let (thms, bad) ← proveFile file (cfgOf st) base st all roots pub
  unless bad.isEmpty && thms.length == all.length do throwError "{thms.length} of {all.length}; not covered: {bad}\n{file.text}"
  let taken (f : GoFile) : TermElabM Bool := return (← proveFile f (cfgOf st) (base ++ `changed) st all roots pub (look := true)).2.isEmpty
  let refused (what : String) (f : GoFile) : TermElabM Unit := do if ← taken f then throwError "taken: {what}\n{f.text}"
  let more (x : Item) : GoFile := { file with items := file.items ++ [x] }
  let u8 : Ty := .name "uint8"
  let fn (n : String) (b : List S) : Ast.Fn := { name := n, params := [("x", u8)], rets := [u8], body := b }
  -- code that runs before any call, a function twice, one that isn't the program's, names that are Go's or none, and no function
  refused "a variable of the file" (more (.var [] "x" u8))
  refused "a constant of the file" (more (.const [] "x" (.int 1)))
  refused "an init" (more (.fn { name := "init", params := [], rets := [], body := [.run (.call (.id "panic") [.int 1] false)] }))
  refused "a method" (more (.fn { recv := some ("", .name "T"), name := "String", params := [], rets := [.name "string"], body := [.ret [.str ""]] }))
  refused "a type of a known name" (more (.struct [] "uint8" [] []))
  refused "a name of Go's" (more (.enum [] "T" ["true"]))
  refused "a name that is code" (more (.struct [] "T struct{}; var x" [] []))
  refused "a comment that ends" (more (.struct ["a\nvar x = 1"] "T" [] []))
  refused "a function twice" { file with items := file.items ++ file.items.filter (· matches .fn _) }
  refused "another function" (more (.fn (fn "other" [.ret [.id "x"]])))
  refused "a form that the model has no word for" (more (.fn (fn "other" [.brk])))
  refused "another runtime" { file with rt := "leanto/rt2" }
  refused "a package that isn't known" { file with imports := [("other", "leanto/other")] }
  refused "no function" {}
  -- one thing for another, wherever there is one; but what a refused argument is told isn't what the theorems are about, nor is a check that
  -- is left out
  let mut n : Nat := 0
  for (x, i) in file.items.zipIdx do if let .fn g := x then
    for (w, h) in goMutants g do
      let f := { file with items := file.items.set i (.fn h) }
      if ← taken f then (unless (unchecked f).text == (unchecked file).text do refused s!"{g.name}: {w}" f) else n := n + 1
  if n < 20 then throwError m!"only {n} refused"

#file_go Examples.Cart.subtotal Examples.Cart.tierPct
#file_go Small.Fixtures.CallbacksOrder.andOrder Small.Fixtures.CallbacksOrder.argOrder Small.Fixtures.CallbacksOrder.ifOrder
#file_go Examples.Money.splitCharge

end Small.FileGo
