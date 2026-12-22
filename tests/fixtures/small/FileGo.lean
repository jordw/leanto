import Leanto.Backend.Go.GoText
import Leanto.Frontend.TwinRun
import tests.fixtures.small.Fixtures.CallbacksOrder
import Examples.Cart
import Examples.Money
/-!
# Theorems about whole Go files

As FileRust.lean: the kernel proves of the text of the file that has `f` and `g` that a call of each, under the name that the host
calls, gives what Lean gives. And a file that was changed is refused.
-/
open Lean Meta Elab Command Term Leanto.Frontend Leanto.Backend.Go

namespace Small.FileGo

elab "#file_go " ids:ident+ : command => liftTermElabM <| withoutModifyingEnv do
  let roots ← ids.toList.mapM fun i => realizeGlobalConstNoOverloadWithInfo i.raw
  let base := roots.head! ++ `goFile
  let (st, all) ← HostTwin.translateWith base roots false
  let (text, pub) ← moduleText st roots "p"
  let pub := pub.map fun (f, n, _) => (f, n)
  proveAll base st false
  let (thms, bad) ← proveText text (cfgOf st) base st all roots pub
  unless bad.isEmpty && thms.length == all.length do throwError "{thms.length} of {all.length}; not covered: {bad}"
  let refused (what text : String) : TermElabM Unit := do
    if (← proveText text (cfgOf st) (base ++ `changed) st all roots pub).2.isEmpty then throwError "taken: {what}\n{text}"
  -- a line in no function, code that runs before any call, a function twice, one that isn't the program's, and none
  refused "a stray line" (text ++ "var x uint8 = 1\n")
  refused "an init" (text ++ "func init() {\n\tpanic(1)\n}\n")
  refused "a word to the compiler" (text ++ "//go:linkname x y\n")
  refused "a method" (text ++ "func (x T) String() string { return \"\" }\n")
  refused "another type of a known name" (text ++ "type uint8 = uint16\n")
  refused "a name of Go's" (text ++ "const (\n\ttrue T = iota\n)\n")
  refused "a function twice" (text ++ "\n".intercalate ((text.splitOn "\n").dropWhile fun l => !(l.startsWith "func " && !l.startsWith "func (")))
  refused "another function" (text ++ "func other(x uint8) uint8 {\n\treturn x\n}\n")
  refused "another runtime" (text.replace "leanto/rt" "leanto/rt2")
  refused "no function" "package p\n"
  -- one operator or number for another, wherever there is one
  for (a, b) in [(" + ", " - "), (" < ", " <= "), ("rt.NatOf(0)", "rt.NatOf(1)"), (" && ", " || "), ("return ", "_ = "), (".Tail", ".Head"), (".Add(", ".Sub("), (" == nil", " != nil")] do
    let ps := text.splitOn a
    for i in [1:ps.length] do refused s!"{a} as {b}" (a.intercalate (ps.take i) ++ b ++ a.intercalate (ps.drop i))

#file_go Examples.Cart.subtotal Examples.Cart.tierPct
#file_go Small.Fixtures.CallbacksOrder.andOrder Small.Fixtures.CallbacksOrder.argOrder Small.Fixtures.CallbacksOrder.ifOrder
#file_go Examples.Money.splitCharge

end Small.FileGo
