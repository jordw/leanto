import Leanto.Transcribe

/-!
# The operators the printer writes as notation are that notation's functions

`Leanto.Transcribe` prints `Int.ediv a b` as `a / b`, `UInt32.land a b` as
`a &&& b`, `Int64.neg a` as `-a` (`infixOps`, `prefixNeg`), so that a
transcription reads as the source does and its proof needs no rewriting. That
is only right if each notation's instance unfolds to the very function the
primitive stands for. This file checks it, by `rfl`, for every entry of the two
lists, read from the printer itself: an entry whose notation means another
function (`Int.tdiv` for `/`) fails the build.
-/

namespace Correctness.Validate.Infix

open Lean Elab Command

/-- Elaborate `text` as a command here; its errors fail the build. -/
def checkText (text : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command text with
  | .ok stx => elabCommand stx
  | .error e => throwError "Infix.lean: {text} does not parse: {e}"

run_cmd do
  for (fn, sym) in Leanto.Transcribe.infixOps do
    let t := fn.getPrefix
    checkText s!"example : (@{fn} : {t} → {t} → {t}) = fun a b => a {sym} b := rfl"
  for fn in Leanto.Transcribe.prefixNeg do
    let t := fn.getPrefix
    checkText s!"example : (@{fn} : {t} → {t}) = fun a => -a := rfl"
  -- a signed literal is printed as `(n : Int64)`; it is the value `Int64.ofInt n`
  -- (also at each type's bounds, where `OfNat` and `Neg` wrap)
  for (t, b) in [(`Int8, 7), (`Int16, 15), (`Int32, 31), (`Int64, 63)] do
    let lo : Int := -(2 ^ b : Nat)
    let hi : Int := (2 ^ b : Nat) - 1
    checkText (s!"example : ((-1 : {t}), (0 : {t}), (5 : {t}), ({lo} : {t}), ({hi} : {t})) = " ++
      s!"({t}.ofInt (-1), {t}.ofInt 0, {t}.ofInt 5, {t}.ofInt ({lo}), {t}.ofInt {hi}) := rfl")

end Correctness.Validate.Infix
