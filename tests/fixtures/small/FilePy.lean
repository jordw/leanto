import Leanto.Backend.Python.PyText
import Leanto.Frontend.TwinRun
import tests.fixtures.small.Fixtures.CallbacksOrder
import Examples.Cart
import Examples.Money
/-!
# Theorems about whole Python files

As FileGo.lean: the kernel proves of the text of the file that has `f` and `g` that a call of each, under the name that the host
calls, gives what Lean gives. And a file that was changed is refused.
-/
open Lean Meta Elab Command Term Leanto.Frontend Leanto.Backend.Python

namespace Small.FilePy

elab "#file_py " ids:ident+ : command => liftTermElabM <| withoutModifyingEnv do
  let roots ← ids.toList.mapM fun i => realizeGlobalConstNoOverloadWithInfo i.raw
  let base := roots.head! ++ `pyFile
  let (st, all) ← HostTwin.translateWith base roots true
  let (text, pub) ← moduleText st roots
  let pub := pub.map fun (f, n, _) => (f, n)
  proveAll base st false
  let cfg := Leanto.Backend.TypeScript.cfgOf st
  let (thms, bad) ← proveText text cfg base st all roots pub
  unless bad.isEmpty && thms.length == all.length do throwError "{thms.length} of {all.length}; not covered: {bad}\n{text}"

  let refused (what text : String) : TermElabM Unit := do
    if (← proveText text cfg (base ++ `changed) st all roots pub).2.isEmpty then throwError "taken: {what}\n{text}"
  -- a line in no function, code that runs with the module, a function or a class twice, one that isn't the program's, and none
  refused "a stray line" (text ++ "x = 1\n")
  refused "code of the module" (text ++ "print(1)\n")
  refused "a word to the reader of the file" ("# coding: latin-1\n" ++ text)
  refused "a carriage return" (text ++ "# \rx = 1\n")
  refused "code after a type" (text ++ "type T = int; x = 1\n")
  refused "code in __all__" (text ++ "__all__ = [\n    print(1),\n]\n")
  refused "a name of Python's" (text ++ "type int = str\n")
  let from_ (w : String) := "\n".intercalate ((text.splitOn "\n").dropWhile fun l => !l.startsWith w)
  refused "a function twice" (text ++ from_ "def ")
  refused "another function" (text ++ "def other(x: int) -> int:\n    return x\n")
  refused "a function changed after" (text ++ "@rt.cached\ndef other(x: int) -> int:\n    return x\n")
  refused "another runtime" (text.replace "from . import rt" "from .. import rt")
  refused "no function" "from . import rt\n"
  if (text.splitOn "@rt.record").length > 1 then
    refused "a class twice" (text ++ from_ "@rt.record")
    refused "a class of another kind" (text.replace "@rt.record\n" "")
    refused "a field more" (text.replace "\n\n    def __post_init__" "\n    more: int\n\n    def __post_init__")
    refused "a field that has a value" (text.replace ": int\n" ": int = 0\n")
    refused "a class that changes what it is given" (text.replace "(self) -> None:\n" "(self) -> None:\n        self = 0\n")
  -- one operator or number for another, wherever there is one
  for (a, b) in [(" + ", " - "), (" < ", " <= "), ("(0, ", "(1, "), (" is None", " is not None"), ("return ", "x_ = "), ("[1]", "[0]"), (" or ", " and "), ("type(", "len("), (" not in ", " in ")] do
    let ps := text.splitOn a
    for i in [1:ps.length] do refused s!"{a} as {b}" (a.intercalate (ps.take i) ++ b ++ a.intercalate (ps.drop i))

#file_py Examples.Cart.subtotal Examples.Cart.tierPct
#file_py Small.Fixtures.CallbacksOrder.andOrder Small.Fixtures.CallbacksOrder.argOrder Small.Fixtures.CallbacksOrder.ifOrder
#file_py Examples.Money.splitCharge

end Small.FilePy
