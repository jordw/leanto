import Lean
import Leanto.Review.IR

/-!
# `@[leanto_vocab]`: terminology for `leanto review`

```lean
@[leanto_vocab "discounted price" (cents "original price" "cents") (percent "discount percentage" "percent")]
def discounted (cents percent : Nat) : Nat := …
```

names a function for a reader (`"discounted price"`) and, per explicit
parameter, a label and optionally a unit. `leanto review` then writes a use
`discounted a b` as `«discounted price»(«original price»: a «cents»; «discount percentage»: b «percent»)`:
the terminology is marked `«…»`, so it is never taken for structure the
renderer established, and every argument is still shown exactly once, in
order, because the annotation only *labels* parameters and cannot reorder,
drop or repeat one.

Validated when the attribute is applied (an error, at the offending piece):

* every parameter named exists, is explicit, and is not a proof;
* no parameter is named twice;
* a display name, label or unit is non-empty, short, made of letters, digits
  and a few punctuation marks, and contains none of the words the renderer
  uses for logic (`if`, `and`, `not`, `every`, `least`, …): an annotation
  can neither say nor undo a logical operator.

Free-form phrase templates (`"the discounted price of {cents} at {percent}%"`)
are deferred: a template can reorder or omit an argument unless a parser
checks it, and the constrained form already gives every use a name and
labelled arguments.
-/

/-- `@[leanto_vocab "name" (param "label" "unit")…]`. -/
syntax (name := leanto_vocab) "leanto_vocab" str (ppSpace "(" ident str (ppSpace str)? ")")* : attr

namespace Leanto.Vocab

open Lean Meta

/-- Words a display name, label or unit may not contain, whole: the ones the
renderer's own sentences are made of. -/
def forbiddenWords : List String :=
  ["if", "then", "else", "and", "or", "not", "nor", "xor", "iff", "implies", "unless", "every", "each", "all",
   "any", "some", "exists", "exist", "there", "no", "none", "never", "always", "both", "either", "neither",
   "only", "such", "that", "than", "least", "most", "greater", "less", "equal", "equals", "exceeds", "at",
   "except", "holds", "true", "false", "is", "are"]

def okChar (c : Char) : Bool :=
  c.isAlphanum || c == ' ' || c == '-' || c == '\'' || c == '%' || c == '/' || c == '.'

/-- Why `s` cannot be a display name, label or unit, if it cannot. -/
def problem? (what s : String) : Option String :=
  if s.trimAscii.isEmpty then some s!"the {what} is empty"
  else if s.length > 60 then some s!"the {what} \"{s}\" is longer than 60 characters"
  else if s != s.trimAscii.toString then some s!"the {what} \"{s}\" starts or ends with a space"
  else match s.toList.find? (!okChar ·) with
    | some c => some s!"the {what} \"{s}\" contains `{c}`: only letters, digits, spaces and - ' % / . are allowed, so an annotation cannot add structure"
    | none =>
      let words := s.splitOn " " |>.filter (· ≠ "")
      match words.find? (fun w => forbiddenWords.contains w.toLower) with
      | some w => some s!"the {what} \"{s}\" contains the word \"{w}\", which the review's own sentences use for logic: it cannot appear in terminology"
      | none => none

/-- The explicit, non-proof parameter names of `n`'s type, in order. -/
def paramNames (n : Name) : CoreM (Array String) := do
  let some ci := (← getEnv).find? n | return #[]
  (forallTelescope ci.type fun xs _ => do
    let mut out := #[]
    for x in xs do
      let d ← x.fvarId!.getDecl
      if d.binderInfo == .default && !(← isProp d.type) then
        -- an unnamed parameter (`Nat → Nat`) cannot be labelled by name
        out := out.push (if d.userName.hasMacroScopes then "" else d.userName.toString)
    return out : MetaM _).run'

initialize vocabAttr : ParametricAttribute Review.VocabEntry ←
  registerParametricAttribute {
    name := `leanto_vocab
    descr := "terminology for `leanto review`: a display name and per-parameter labels and units"
    getParam := fun n stx => do
      let nameStx := stx[1]
      let some name := nameStx.isStrLit? | throwErrorAt nameStx "expected a string"
      if let some why := problem? "display name" name then throwErrorAt nameStx why
      let params ← paramNames n
      let named := params.filter (· ≠ "")
      let mut out : Array (String × String × Option String) := #[]
      for item in stx[2].getArgs do
        let id := item[1]
        let some label := item[2].isStrLit? | throwErrorAt item[2] "expected a string"
        let pn := id.getId.toString
        unless params.contains pn do
          throwErrorAt id s!"`{pn}` is not an explicit parameter of {n}{if named.isEmpty then " (it has no parameter that can be named)" else s!" (they are: {", ".intercalate named.toList})"}"
        if out.any (·.1 == pn) then
          throwErrorAt id s!"parameter `{pn}` is annotated twice"
        if let some why := problem? "label" label then throwErrorAt item[2] why
        let unit ← match item[3].getArgs[0]? with
          | some u =>
            let some us := u.isStrLit? | throwErrorAt u "expected a string"
            if let some why := problem? "unit" us then throwErrorAt u why
            pure (some us)
          | none => pure none
        out := out.push (pn, label, unit)
      return { name, params := out } }

/-- The vocabulary declared for `n`, if any. -/
def entry? (env : Environment) (n : Name) : Option Review.VocabEntry :=
  vocabAttr.getParam? env n

end Leanto.Vocab
