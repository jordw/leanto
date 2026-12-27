import Leanto.Json
import Leanto.JsonDecode

/-!
# `leanto eval`: Lean's answer, as JSON, for a host's golden tests

`leanto eval <Module> <expr> [<file.json>...]` evaluates `<expr>` (a Lean
term; `<Module>`'s namespace is open) in `<Module>`, applied to the
arguments decoded from the files (`-` is standard input), and prints the
result as one line of JSON. Arguments and result are in the JSON format
of Leanto/Json.lean (`deriving Leanto.EncodeJson, Leanto.DecodeJson`, which
`@[leanto]` types have), so host tests can read Lean's answer and compare. The command writes a program that
elaborates `Leanto.Eval.applyN (<expr>) "<text 1>" ... "<text N>"` in
`<Module>`'s namespace and prints it, and runs it with `lean --run` (Lean's
interpreter; Leanto/Cli/Main.lean, `evalProgram`).
-/

namespace Leanto.Eval

/-- Argument `i` (from 1), decoded. -/
def arg [DecodeJson α] (i : Nat) (text : String) : Except String α :=
  (decodeJsonText text).mapError (s!"argument {i}: {·}")

def apply0 [EncodeJson β] (x : β) : Except String String := pure (encodeJson x)
def apply1 [DecodeJson α₁] [EncodeJson β] (f : α₁ → β) (a₁ : String) : Except String String :=
  return encodeJson (f (← arg 1 a₁))
def apply2 [DecodeJson α₁] [DecodeJson α₂] [EncodeJson β] (f : α₁ → α₂ → β)
    (a₁ a₂ : String) : Except String String :=
  return encodeJson (f (← arg 1 a₁) (← arg 2 a₂))
def apply3 [DecodeJson α₁] [DecodeJson α₂] [DecodeJson α₃] [EncodeJson β]
    (f : α₁ → α₂ → α₃ → β) (a₁ a₂ a₃ : String) : Except String String :=
  return encodeJson (f (← arg 1 a₁) (← arg 2 a₂) (← arg 3 a₃))
def apply4 [DecodeJson α₁] [DecodeJson α₂] [DecodeJson α₃] [DecodeJson α₄] [EncodeJson β]
    (f : α₁ → α₂ → α₃ → α₄ → β) (a₁ a₂ a₃ a₄ : String) : Except String String :=
  return encodeJson (f (← arg 1 a₁) (← arg 2 a₂) (← arg 3 a₃) (← arg 4 a₄))

open Lean Elab Command Meta in
/-- `leanto_derive C for T`: `deriving instance C for T`, if `T` has no instance of `C` by any name and Lean can derive one. If it can't,
nothing: a value that needs it is refused where it is used. -/
elab "leanto_derive " cls:ident " for " t:ident : command => do
  let has ← liftTermElabM do
    let c ← realizeGlobalConstNoOverload cls
    let e ← mkConstWithFreshMVarLevels (← realizeGlobalConstNoOverload t)
    let (args, _, _) ← forallMetaTelescope (← inferType e)
    return !(← (← getGlobalInstancesIndex).getUnify (← mkAppM c #[mkAppN e args])).isEmpty
  if has then return
  let before ← get
  try
    elabCommand (← `(command| deriving instance $cls:ident for $t:ident))
    if (← get).messages.hasErrors then set before
  catch _ => set before

/-- Begins a line that has a value: what Lean says of the program (a warning) is on the same stream. JSON text has no such character. -/
def mark : String := "\u0001"

/-- `leanto eval --batch`'s program: `fns` are the expressions, and a line of `file` is the input's line, an expression's number and the
arguments, with tabs between. Prints every value, or, if one has none, no value and why. -/
def batch (fns : Array (Array String → Except String String)) (file : String) : IO UInt32 := do
  let mut out := #[]
  let mut bad := false
  for l in ← IO.FS.lines file do
    let line :: i :: args := l.splitOn "\t" | continue
    match (fns.getD (i.toNat?.getD 0) fun _ => .error "no such expression") args.toArray with
    | .ok v => out := out.push v
    | .error e => bad := true; IO.eprintln s!"line {line}: {e}"
  if bad then return 1
  for v in out do IO.println (mark ++ v)
  return 0

/-- The most arguments `leanto eval` decodes (`applyN`). -/
def maxArgs : Nat := 4

end Leanto.Eval
