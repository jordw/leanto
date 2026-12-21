import Leanto.Json
import Leanto.JsonDecode

/-!
# `leanto eval`: Lean's answer, as JSON, for a host's golden tests

`leanto eval <Module> <expr> [<file.json>...]` evaluates `<expr>` (a Lean
term; `<Module>`'s namespace is open) in `<Module>`, applied to the
arguments decoded from the files (`-` is standard input), and prints the
result as one line of JSON. Arguments and result are in the generated code's
JSON format (Leanto/Json.lean: `deriving Leanto.EncodeJson, Leanto.DecodeJson`,
which `@[leanto]` types have), so host tests read Lean's answer with the
generated decoders and compare. The command writes a program that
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

/-- The most arguments `leanto eval` decodes (`applyN`). -/
def maxArgs : Nat := 4

end Leanto.Eval
