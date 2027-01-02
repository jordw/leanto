import tests.fixtures.small.CustodyTS
import Leanto.Backend.TypeScript.TextProof
/-!
# What the check of a file and the model of JavaScript refuse

Trees of what JavaScript doesn't load, or takes for something else than it looks like, and code whose meaning the model leaves
open. None of it is anything that gen writes.
-/
open Lean Meta Elab Command Leanto.Core Leanto.Frontend Leanto.Backend Leanto.Backend.TypeScript
open Leanto.Backend.Check.Code (X S Fun)

namespace Small.LooseTS
-- `x₁` is no name in JavaScript
#guard !isName "x₁" && isName "α" && !isName "return" && isName "x1" && !isName "1x"

def a : X := .id "a"
def b : X := .id "b"
def c : X := .id "c"
-- what TypeScript could take for types is in parentheses
#guard X.text (clear (.bin "<" a (.cond (.bin ">" b (.bin "+" a c)) b c))) == "a < ((!(b <= (a + c))) ? b : c)"
#guard X.text (clear (.bin "<" a (.cond (.bin ">" b c) b c))) == "a < ((b > c) ? b : c)"
#guard X.text (.call (.id "f") [.bin "<" a b, .bin ">" c (.cond a b c)]) == "f((a < b), c > (a ? b : c))"
#guard X.text (.bin "&&" (.bin "<" a b) (.bin ">" c (.cond a b c))) == "(a < b) && (c > (a ? b : c))"

def loads (body : List S) (files : List (String × File) := []) : Bool :=
  let f : Fun := ⟨"f", [("a", ""), ("xs", "")], body⟩
  Fun.ok ⟨[f], rt, fun _ _ => none, files⟩ f
def switch (x : S) : S := .switch a [([.str "x"], none, [x])] (some [.brk])
#guard loads [.loop [.brk], .ret a]
#guard !loads [.brk, .ret a]
#guard !loads [.ifS (.bin "===" a (.int 0 "n")) [.cont] [], .ret a]
#guard loads [switch .brk, .ret a]
#guard !loads [switch .cont, .ret a]
#guard loads [.loop [switch .cont]]
-- an array's own `slice` gives a new array; another file's function of that name may not
def pushed (e : X) : List S := [.decl "r" "const" (some e), pushS "r" a, .ret a]
#guard loads (pushed (.call (.mem (.id "xs") "slice") []))
#guard !loads (pushed (.call (.mem (.id "rt") "slice") [.id "xs"]))
#guard !loads (pushed (.call (.mem (.id "B") "slice") [.id "xs"])) [("B", .mk [] [] [])]

-- `0 * -1` is `-0`; what `Number` gives for a large BigInt may be infinity
#guard binop "*" (.num 0) (.num (-1)) matches .none
#guard binop "*" (.num 2) (.num 3) matches .ok (.num 6)
#guard static "Number" "isInteger" [.far] matches .none

elab "#strays" : command => liftTermElabM <| withoutModifyingEnv do
  let roots := [``Small.Custody.share, ``Small.Custody.owes]
  let st ← translateAll roots
  let (file, _) ← moduleText st roots "./rt.ts"
  let wrong (f : TsFile) := (examine f (cfgOf st) st roots).not
  unless (wrong file).isEmpty do throwError "{wrong file}"
  unless file.imports == [("rt", "./rt.ts")] do throwError "the file's imports: {file.imports}"
  let rt := ("rt", "./rt.ts")
  let share := file.items.filter fun | .func _ _ _ g _ _ => g.name == "share" | _ => false
  let fn (name : String) : Item := .func [] false [] ⟨name, [("x", "")], [.ret (.id "x")]⟩ [.simple "bigint"] (.simple "bigint")
  let hidden := file.items.map fun | .func d _ gs g ps r => .func d false gs g ps r | i => i
  let cases : List (TsFile × String) := [({ file with imports := [rt, ("B", "./b.ts")] }, "an import"), ({ file with imports := [("rt", "./evil.ts")] }, "another runtime"),
    ({ file with imports := [] }, "no runtime"), ({ file with imports := [rt, rt] }, "the runtime twice"), ({ file with items := file.items ++ share }, "a function again"),
    ({ file with items := share ++ file.items }, "a function again, before it"), ({ file with items := file.items ++ [fn "extra"] }, "a function that the program hasn't"),
    ({ file with items := file.items ++ [fn "rt"] }, "a function with an import's name"), ({ file with items := hidden }, "nothing exported"),
    ({ file with items := file.items ++ [.comment ["x\u2028globalThis.BigInt = Number;"]] }, "code after a comment's line"),
    ({ file with items := file.items ++ [.comment ["x\rglobalThis.BigInt = Number;"]] }, "code after a comment's line, with \\r"),
    ({ file with items := .alias [] "T" [] (.simple "number; f()") :: file.items }, "code in a type")]
  for (f, why) in cases do if (wrong f).isEmpty then throwError "accepted: {why}"
#strays

-- a function with the name of an import: the file wouldn't load
#guard File.free (.mk [] [] [("B", .mk [] [] [])])
#guard !File.free (.mk [⟨"B", [("a", "")], [.ret a]⟩] [] [("B", .mk [] [] [])])
end Small.LooseTS
