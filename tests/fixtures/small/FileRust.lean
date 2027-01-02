import Leanto.Backend.Rust.RustText
import Leanto.Frontend.TwinRun
import tests.fixtures.small.Fixtures.CallbacksOrder
import Examples.Cart
import Examples.Consent
import Examples.Money
import tests.fixtures.small.MutateRust
/-!
# Theorems about whole Rust files

`#file_rust f g`: the kernel proves of the file that has `f` and `g` that a call of each, under the name that the
host calls, gives what Lean gives. And a file that was changed is refused: one that does something else, or has an item that is none of a generated file.
-/
open Lean Meta Elab Command Term Leanto.Frontend Leanto.Backend.Rust

namespace Small.FileRust

elab "#file_rust " ids:ident+ : command => liftTermElabM <| withoutModifyingEnv do
  let roots ← ids.toList.mapM fun i => realizeGlobalConstNoOverloadWithInfo i.raw
  let base := roots.head! ++ `rustFile
  let (st, all) ← HostTwin.translateWith base roots true
  let (file, pub) ← moduleText st roots
  let pub := pub.map fun (f, n, _) => (f, n)
  proveAll base st false
  let (thms, bad) ← proveFile file (cfgOf st) base st all roots pub
  unless bad.isEmpty && thms.length == all.length do throwError "{thms.length} of {all.length}; not covered: {bad}"
  let refused (what : String) (f : RsFile) : TermElabM Unit := do
    if (← proveFile f (cfgOf st) (base ++ `changed) st all roots pub (look := true)).2.isEmpty then throwError "taken: {what}\n{f.text}"
  let more (i : RsItem) : RsFile := { file with items := file.items ++ [i] }
  let other (n x : String) : RsItem := .fn { pub := false, params := [(.bind false x, .path ["u8"])], ret := .path ["u8"], fn := ⟨n, [x], false, .mk [] (some (.path [x]))⟩ }
  -- an item that is none of a file, one that frees what it shouldn't, a function twice, one that isn't the program's, and none
  refused "an implementation" (more (.type (.impl [] [] [] (some (.path ["Clone"])) (.path ["X"]) [] [] [])))
  refused "what frees a value that needs none" (more (.free (.impl [] [] [] (some (.path ["Drop"])) (.path ["X"]) [] [] [])))
  refused "a function twice" { file with items := file.items ++ file.items.filter (· matches .fn _) }
  refused "another function" (more (other "other" "x"))
  refused "a name that is code" (more (other "other" "x: u8, y"))
  refused "a word of Rust" (more (other "fn" "x"))
  refused "a type of Rust's name" (more (.type (.enum [] [] [] true "Option" [] [([], "A", .none)])))
  refused "a comment that ends" (more (.type (.enum ["a\nuse x;"] [] [] true "Other" [] [([], "A", .none)])))
  refused "no function" {}
  -- one thing for another, wherever there is one
  let mut n : Nat := 0
  for (i, k) in file.items.zipIdx do if let .fn g := i then for (w, h) in Small.rustMutants g.fn do
    refused s!"{g.fn.name}: {w}" { file with items := file.items.set k (.fn { g with fn := h }) }
    n := n + 1
  if n < 20 then throwError m!"only {n} changes"

#file_rust Examples.Cart.subtotal Examples.Cart.tierPct
#file_rust Small.Fixtures.CallbacksOrder.andOrder Small.Fixtures.CallbacksOrder.argOrder Small.Fixtures.CallbacksOrder.ifOrder
#file_rust Examples.Money.splitCharge
-- (it has a pair, whose fields are `0` and `1`)
set_option maxHeartbeats 4000000 in
#file_rust Examples.Consent.applyEvidence

end Small.FileRust
