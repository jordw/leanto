import Leanto.Cli
import Leanto.Validate
import Fixtures.Validate
import Fixtures.ValidateForms
import Fixtures.ValidateMore
import Fixtures.ValidateNormal
import Fixtures.ValidateLoop
import Fixtures.ValidateErased

/-!
# A wrong transcription is not proved (tests/validate/run.sh)

Each case takes the printed transcription of one function from the printer and
replaces a piece of its text: the mistake a wrong field, constructor, operator,
literal or primitive mapping would make. The right transcription must be proved,
and the wrong one tested only: a proof of a false equation does not exist, so the
automation cannot close it. There is one case per form of proofs-0.8 M2 (the
first set, `gap`; field access and construction, `match`, a helper call and a
function value; the literals, `Except`, `Option` and the list primitives; the
forms of the normal-form rungs: an inlined library function, fixed-width
notation, a nested list match, a `Char` from its code point, `==`; a `for` loop over
a range printed as a recursive definition: its step, first index and index;
proof parameters the IR erased, given by tactic at a call).

Prints, per case, `mutant <fn>: made` (or `NOT MADE`), then `right <fn> <label>`
and `wrong <fn> <label>`; tests/validate/run.sh compares them.
-/

open Lean

/-- Each case: the module, the function, the text to replace, its replacement. -/
def cases : List (Name × Name × String × String) := [
  (`Fixtures.Validate, `Fixtures.Validate.gap, " - ", " + "),
  -- field access: the second field read as the first
  (`Fixtures.ValidateForms, `Fixtures.ValidateForms.Point.sum, "(p).y", "(p).x"),
  -- construction: a field given the other field's value
  (`Fixtures.ValidateForms, `Fixtures.ValidateForms.swapPoint, "(x := ((p).y))", "(x := ((p).x))"),
  -- match: an arm's arithmetic
  (`Fixtures.ValidateForms, `Fixtures.ValidateForms.Shape.area, "(3 * r)", "(3 + r)"),
  -- a helper that is not exported: its transcription is proved before its callers
  (`Fixtures.ValidateForms, `Fixtures.ValidateForms.double, "(n + n)", "(n * n)"),
  -- a lambda: its body
  (`Fixtures.ValidateForms, `Fixtures.ValidateForms.addOne, "(k + 1)", "(k + 2)"),
  -- a character literal: its code point
  (`Fixtures.ValidateMore, `Fixtures.ValidateMore.bang, "Char.ofNat 33", "Char.ofNat 34"),
  -- a signed literal: its sign
  (`Fixtures.ValidateMore, `Fixtures.ValidateMore.minusOne, "(-1 :", "(1 :"),
  -- a Float literal: its mantissa
  (`Fixtures.ValidateMore, `Fixtures.ValidateMore.half, "Float.ofScientific (5)", "Float.ofScientific (6)"),
  -- Except: the value of the `ok` arm
  (`Fixtures.ValidateMore, `Fixtures.ValidateMore.safeDiv, "(a / b)", "(a + b)"),
  -- Option: the comparison in the condition
  (`Fixtures.ValidateMore, `Fixtures.ValidateMore.positive, "0 < n", "1 < n"),
  -- a list primitive: `List.sum` written as `List.length`
  (`Fixtures.ValidateMore, `Fixtures.ValidateMore.total, "List.sum (xs)", "List.length (xs)"),
  -- a list primitive: the element `contains` looks for
  (`Fixtures.ValidateMore, `Fixtures.ValidateMore.hasOne, "(1)", "(2)"),
  -- an array primitive: its size, plus one
  (`Fixtures.ValidateMore, `Fixtures.ValidateMore.arrSize, "Array.size (xs)", "Array.size (xs) + 1"),
  -- an array fold: the lambda's operator
  (`Fixtures.ValidateMore, `Fixtures.ValidateMore.arrSum, "acc + x", "acc * x"),
  -- the normal-form rungs (Fixtures/ValidateNormal.lean): an inlined `Char.isDigit`'s bound
  (`Fixtures.ValidateNormal, `Fixtures.ValidateNormal.allDigits, "Char.ofNat 57", "Char.ofNat 58"),
  -- a fixed-width operator printed as notation
  (`Fixtures.ValidateNormal, `Fixtures.ValidateNormal.mix, "&&&", "|||"),
  -- a nested list match: the second cell's head
  (`Fixtures.ValidateNormal, `Fixtures.ValidateNormal.firstTwo, "(head + head2)", "(head + head)"),
  -- a `Char` built from its code point: the offset
  (`Fixtures.ValidateNormal, `Char.toUpper, "(65 - 97", "(66 - 97"),
  -- `==` as `decide (· = ·)`, with an `Int64` literal
  (`Fixtures.ValidateNormal, `Fixtures.ValidateNormal.bounded, "(10 :", "(12 :"),
  -- a for loop printed as `f.loopv1_ir` (Fixtures/ValidateLoop.lean): its step
  (`Fixtures.ValidateLoop, `Fixtures.ValidateLoop.merge, "(i + 1)", "(i + 2)"),
  -- its first index
  (`Fixtures.ValidateLoop, `Fixtures.ValidateLoop.merge, "(0) (log2)", "(1) (log2)"),
  -- the index the body reads: the next one, not this one
  (`Fixtures.ValidateLoop, `Fixtures.ValidateLoop.countZeros, "(c3 + i2)", "(c3 + i)"),
  -- erased proof parameters (Fixtures/ValidateErased.lean): Array.isEqvAux
  -- comparing the element before the one it should
  (`Fixtures.ValidateErased, `Array.isEqvAux, "(x - 1)", "(x - 2)")
]

/-- The cases of `mod`, with their function, text and replacement. -/
def casesOf (mod : Name) : List (Name × String × String) :=
  (cases.filter (·.1 == mod)).map fun (_, fn, a, b) => (fn, a, b)

unsafe def checkModule (mod : Name) : IO Unit := do
  let cs := casesOf mod
  if cs.isEmpty then return
  let some mods ← Leanto.Cli.lowerModule mod (plain := true) | do
    IO.println s!"{mod}: does not lower"
    return
  let env ← Leanto.Cli.loadEnv mod
  let fns := mods.foldl (init := #[]) fun acc m => acc ++ m.fns
  let (parts, _) ← (Leanto.Transcribe.transcribeParts fns).toIO
    { fileName := "<validate-test>", fileMap := default } { env }
  let text := fun (ps : Array (Leanto.IR.FnDecl × Except String String)) (fn : Name) =>
    ps.foldl (fun acc (f, r) =>
      if f.name == fn then (match r with | .ok t => t | .error e => e) else acc) ""
  for (fn, a, b) in cs do
    let mutate : Except String String → Except String String
      | .ok t => .ok (t.replace a b)
      | .error e => .error e
    let wrong := parts.map fun (f, r) => if f.name == fn then (f, mutate r) else (f, r)
    IO.println s!"mutant {fn}: {if text wrong fn != text parts fn then "made" else "NOT MADE"}"
    for (label, ps) in [("right", parts), ("wrong", wrong)] do
      for v in ← Leanto.Validate.verdictsOf env fns ps do
        if v.fn == fn then IO.println s!"{label} {v.fn} {v.label}"

-- one module per process (`lake env lean --run … <Module>`): a second import in the
-- same process is refused by Lean's initialization check
unsafe def main (args : List String) : IO UInt32 := do
  enableInitializersExecution
  Leanto.Cli.validateRef.set true
  match args with
  | [m] => checkModule m.toName
  | _ =>
    IO.eprintln "usage: Mutant.lean <Module>"
    return 2
  return 0
