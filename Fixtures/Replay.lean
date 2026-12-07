import Leanto

/-!
# Replayed cases: one line of Lean, checked in every language

A suite is a list of `Case`s, each written `case% f a b`: a call with its
arguments. The call's source text is the case's name, and the case encodes
its result as a string with `Enc`. leanto translates the suite, and `enc`,
into every language like any other code. Lean runs it too
(tests/vectors/Replay.lean → replay.json), and each language's runner
(tests/<lang>/replay*) checks that every case gives Lean's string
(CONTRIBUTING.md, "Add a regression case"). The suites are in
`Fixtures/Replay/*.lean`, listed in `Fixtures.Replay.All`. Keep each list
of cases short (a few dozen) so each module stays fast to build and lower.
-/

namespace Fixtures.Replay

/-- A result written as text, the same in Lean and in every language. -/
class Enc (α : Type) where
  enc : α → String

export Enc (enc)

/-- `c`, or its escape when it is `\`, a quote or a control character, so
that a result is one line. -/
def escape (c : Char) : String :=
  if c == '"' then "\\\"" else if c == '\'' then "\\'" else if c == '\\' then "\\\\"
  else if c.toNat < 32 then "\\x" ++ toString c.toNat else String.singleton c

/-- `"…"`, escaped. -/
def quote (s : String) : String := "\"" ++ String.join (s.toList.map escape) ++ "\""

instance : Enc Nat := ⟨fun n => toString n⟩
instance : Enc Int := ⟨fun n => toString n⟩
instance : Enc Bool := ⟨fun b => if b then "true" else "false"⟩
instance : Enc String := ⟨quote⟩
instance : Enc Char := ⟨fun c => "'" ++ escape c ++ "'"⟩
instance : Enc UInt8 := ⟨fun n => toString n.toNat⟩
/-- A `Float` as `Float.toString` (C `%f`), which the runtimes reproduce
exactly (docs/design.md §3.3). -/
instance : Enc Float := ⟨fun x => Float.toString x⟩
instance : Enc UInt16 := ⟨fun n => toString n.toNat⟩
/-- `Int8`..`Int64`, `ISize`: the signed value (`IntN.toInt`), as the codecs
and `Dur`/`test` vectors write it. -/
instance : Enc Int8 := ⟨fun n => toString n.toInt⟩
instance : Enc Int16 := ⟨fun n => toString n.toInt⟩
instance : Enc Int32 := ⟨fun n => toString n.toInt⟩
instance : Enc Int64 := ⟨fun n => toString n.toInt⟩
instance : Enc ISize := ⟨fun n => toString n.toInt⟩
instance : Enc UInt32 := ⟨fun n => toString n.toNat⟩
instance : Enc UInt64 := ⟨fun n => toString n.toNat⟩
instance [Enc α] : Enc (List α) := ⟨fun xs => "[" ++ ", ".intercalate (xs.map enc) ++ "]"⟩
instance [Enc α] : Enc (Array α) := ⟨fun xs => "#[" ++ ", ".intercalate (xs.toList.map enc) ++ "]"⟩
instance [Enc α] : Enc (Option α) := ⟨fun | none => "none" | some a => "(some " ++ enc a ++ ")"⟩
instance [Enc α] [Enc β] : Enc (α × β) := ⟨fun (a, b) => "(" ++ enc a ++ ", " ++ enc b ++ ")"⟩

/-- One case: its name (the call, as written) and its result, encoded. -/
structure Case where
  name : String
  run : Unit → String

/-- A suite of cases, by name (`Fixtures.Replay.All`). -/
structure Suite where
  name : String
  cases : List Case

/-- `case% f a b`: the case named `f a b` whose result is `enc (f a b)`. -/
syntax (name := caseStx) "case% " term : term

macro_rules
  | `(case% $t) => do
    let src := (t.raw.reprint.getD "").toList
    -- the source text, its whitespace runs collapsed to one space
    let words := (src.splitBy fun a b => a.isWhitespace == b.isWhitespace).filter
      fun w => !(w.all Char.isWhitespace)
    let name := " ".intercalate (words.map String.ofList)
    `(Case.mk $(Lean.quote name) (fun _ => enc $t))

end Fixtures.Replay
