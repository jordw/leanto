import Leanto.Small.Strings
import Leanto.Json
/-!
# JSON text to Lean values and back

Ordinary Lean, translated and proved like a user's code, so that no language has its own version.
What a value's text is, is `Leanto.EncodeJson` (Leanto/Json.lean, docs/design.md §3.5); `FromJson`
reads it. The text becomes a list of tokens, whose grammar is checked once for the whole text; then
each type takes its tokens apart. Nothing here recurses as deep as the text is nested.

The rules are those of the generated decoders before this one: an object with the same key twice, an
escaped lone surrogate, a map whose keys are not in order and (unless its type
can be `null`) a missing field are errors; a field that the type does not
have is ignored; an error names the place (`$.items[2].qty: expected …, got …`).
-/
namespace Leanto.Small
open Leanto (Key)

/-- A map is its entries in key order. -/
instance {κ ν : Type} [Leanto.EncodeJson κ] [Leanto.EncodeJson ν] : Leanto.EncodeJson (Map κ ν) :=
  ⟨fun m => Leanto.EncodeJson.arr (m.toList.map fun (k, v) => Leanto.EncodeJson.arr [Leanto.encodeJson k, Leanto.encodeJson v]), false⟩
/-- A set is its elements in order. -/
instance {α : Type} [Key α] [Leanto.EncodeJson α] : Leanto.EncodeJson (Set α) :=
  ⟨fun s => Leanto.EncodeJson.arr (s.toList.map Leanto.encodeJson), false⟩

namespace Json

/-- Where a number's text is. -/
inductive JsonNumber where
  | start | minus | zero | whole | dot | frac | exp | expSign | expDigits
/-- `-?(0|[1-9][0-9]*)(\.[0-9]+)?([eE][+-]?[0-9]+)?` -/
def isNumber (at_ : JsonNumber) (cs : List Char) : Bool :=
  match cs with
  | [] => match at_ with
    | .zero | .whole | .frac | .expDigits => true
    | _ => false
  | c :: cs =>
    let digit := '0' ≤ c && c ≤ '9'
    match at_ with
    | .start => if c = '-' then isNumber .minus cs else if c = '0' then isNumber .zero cs else digit && isNumber .whole cs
    | .minus => if c = '0' then isNumber .zero cs else digit && isNumber .whole cs
    | .zero => if c = '.' then isNumber .dot cs else (c = 'e' || c = 'E') && isNumber .exp cs
    | .whole => if digit then isNumber .whole cs else if c = '.' then isNumber .dot cs else (c = 'e' || c = 'E') && isNumber .exp cs
    | .dot => digit && isNumber .frac cs
    | .frac => if digit then isNumber .frac cs else (c = 'e' || c = 'E') && isNumber .exp cs
    | .exp => if c = '+' || c = '-' then isNumber .expSign cs else digit && isNumber .expDigits cs
    | .expSign => digit && isNumber .expDigits cs
    | .expDigits => digit && isNumber .expDigits cs

/-! ## Grammar -/

/-- What may come next; `close`: or the end of the array or object that has just begun. -/
inductive JsonWant where
  | value (close : Bool) | key (close : Bool) | next

/-- What is wrong with a piece that is not a value. -/
def notValue (p : String) : String :=
  if p = "!" then "a malformed string (a control character, a bad escape, or no end)"
  else "unexpected " ++ Leanto.EncodeJson.str p

/-- What one piece says: what is wrong, or what is open after it, what may come next, and how many pieces it took (a
string is two, a key with its colon three). -/
inductive JsonStep where
  | wrong (why : String)
  | one (inside : List (Option (Map String Bool))) (want : JsonWant)
  | two (inside : List (Option (Map String Bool))) (want : JsonWant)
  | three (inside : List (Option (Map String Bool))) (want : JsonWant)

-- Each on its own: a type checker goes through the branches of a loop again and again.
def stepNext (inside : List (Option (Map String Bool))) (p : String) : JsonStep :=
  match inside with
  | [] => .wrong "text after the value"
  | some keys :: up =>
    if p = "," then .one (some keys :: up) (.key false) else if p = "}" then .one up .next
    else .wrong "expected , or } in an object"
  | none :: up =>
    if p = "," then .one (none :: up) (.value false) else if p = "]" then .one up .next
    else .wrong "expected , or ] in an array"
/-- `rest`: the pieces after the key's quote. -/
def stepKey (inside : List (Option (Map String Bool))) (rest : List String) : JsonStep :=
  match inside, rest with
  | some keys :: up, k :: c :: _ =>
    if c ≠ ":" then .wrong "expected : after a key"
    else if keys.contains k then .wrong ("duplicate key " ++ Leanto.EncodeJson.str k ++ " in an object")
    else .three (some (keys.insert k true) :: up) (.value false)
  | _, _ => .wrong "the text ends too early"
def stepValue (inside : List (Option (Map String Bool))) (close : Bool) (p : String) : JsonStep :=
  if p = "\"" then .two inside .next
  else if p = "{" then .one (some .empty :: inside) (.key true)
  else if p = "[" then .one (none :: inside) (.value true)
  else if close && p = "]" then .one (inside.drop 1) .next
  else if p = "true" || p = "false" || p = "null" || isNumber .start p.toList then .one inside .next
  else .wrong (notValue p)
def stepOf (inside : List (Option (Map String Bool))) (want : JsonWant) (p : String) (rest : List String) : JsonStep :=
  match want with
  | .next => stepNext inside p
  | .key close =>
    if p = "\"" then stepKey inside rest
    else if close && p = "}" then .one (inside.drop 1) .next
    else .wrong (if close then "expected a key or }" else "expected a key")
  | .value close => stepValue inside close p

/-- That the pieces (Leanto/Small/JsonText.lean) are one value; what is wrong otherwise. `inside` is what is
open around them: an object with the keys it has had, or an array. -/
def check (inside : List (Option (Map String Bool))) (want : JsonWant) (ps : List String) : Option String :=
  match ps with
  | [] => match inside, want with
    | [], .next => none
    | _, _ => some "the text ends too early"
  | p :: ps => match stepOf inside want p ps with
    | .wrong why => some why
    | .one inside want => check inside want ps
    | .two inside want => match ps with
      | _ :: ps => check inside want ps
      | [] => some "the text ends too early"
    | .three inside want => match ps with
      | _ :: _ :: ps => check inside want ps
      | _ => some "the text ends too early"

/-- Where the parts between the commas of an array or an object start: each is the pieces from there on. -/
def parts (depth : Nat) (out : List (List String)) (ps : List String) : List (List String) :=
  match ps with
  | [] => out.reverse
  | p :: ps =>
    if p = "\"" then match ps with
      | _ :: ps => parts depth out ps
      | [] => out.reverse
    else if p = "," then if depth = 0 then parts depth (ps :: out) ps else parts depth out ps
    else if p = "{" || p = "[" then parts (depth + 1) out ps
    else if p = "}" || p = "]" then if depth = 0 then out.reverse else parts (depth - 1) out ps
    else parts depth out ps
/-- The parts of what starts with `opening` and, when it is empty, ends with `closing`. -/
def partsOf (opening closing : String) (ps : List String) : Option (List (List String)) :=
  match ps with
  | p :: first :: ps =>
    if p ≠ opening then none else if first = closing then some [] else some (parts 0 [first :: ps] (first :: ps))
  | _ => none

/-! ## Errors -/

/-- A value that is not of its type: its place inside the one that is being read, and why. -/
structure JsonError where
  path : String
  why : String

def fail (why : String) : JsonError := ⟨"", why⟩
def describe (ps : List String) : String :=
  match ps with
  | [] => "nothing"
  | p :: ps =>
    if p = "\"" then match ps with
      | s :: _ => "the string " ++ Leanto.EncodeJson.str (if 40 < s.length then String.ofList (s.toList.take 40) ++ "…" else s)
      | [] => "nothing"
    else if p = "null" then p else if p = "[" then "an array" else if p = "{" then "an object"
    else if p = "true" || p = "false" then "the boolean " ++ p else "the number " ++ p
/-- What a string says. -/
def string? (ps : List String) : Option String :=
  match ps with
  | q :: s :: _ => if q = "\"" then some s else none
  | _ => none
def isNull (ps : List String) : Bool :=
  match ps with
  | p :: _ => p = "null"
  | _ => false
def expected (what : String) (ts : List String) : JsonError := fail ("expected " ++ what ++ ", got " ++ describe ts)
/-- An error of what is at `path`. -/
def within (path : String) (e : JsonError) : JsonError := ⟨path ++ e.path, e.why⟩
/-- `.key`, or `["key"]` if it is not a name. -/
def keyPath (key : String) : String :=
  let start (c : Char) := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || c = '_' || c = '$'
  match key.toList with
  | c :: cs => if start c && cs.all (fun c => start c || ('0' ≤ c && c ≤ '9')) then "." ++ key
    else "[" ++ Leanto.EncodeJson.str key ++ "]"
  | [] => "[\"\"]"

def elements (ts : List String) (what : String) : Except JsonError (List (List String)) :=
  match partsOf "[" "]" ts with
  | some ps => .ok ps
  | none => .error (expected what ts)
def entry (ts : List String) : String × List String :=
  match ts with
  | _ :: k :: _ :: v => (k, v)
  | _ => ("", [])
def object (ts : List String) (what : String) : Except JsonError (List (String × List String)) :=
  match partsOf "{" "}" ts with
  | some ps => .ok (ps.map entry)
  | none => .error (expected what ts)
def lookup (key : String) (o : List (String × List String)) : Option (List String) :=
  match o with
  | [] => none
  | (k, v) :: o => if k = key then some v else lookup key o

end Json

/-- Reads what `Leanto.EncodeJson` writes. -/
class FromJson (α : Type) where
  read : List String → Except Json.JsonError α
  /-- Whether the text can be `null`: an `Option` of it then boxes `some`. -/
  nullable : Bool := false

namespace Json

def field {α : Type} [inst : FromJson α] (o : List (String × List String)) (key : String) : Except JsonError α :=
  match lookup key o with
  | some v => match (FromJson.read v : Except JsonError α) with
    | .ok a => .ok a
    | .error e => .error (within (keyPath key) e)
  | none =>
    -- as the evaluator's model (Leanto/JsonDecode.field): a missing
    -- field whose type can be null (an Option) decodes as null
    if inst.nullable then
      match (FromJson.read ["null"] : Except JsonError α) with
      | .ok a => .ok a
      | .error e => .error (within (keyPath key) e)
    else .error (fail ("missing field " ++ Leanto.EncodeJson.str key))

def digitsGo (n : Nat) (cs : List Char) : Option Nat :=
  match cs with
  | [] => some n
  | c :: cs => if '0' ≤ c && c ≤ '9' then digitsGo (10 * n + (c.toNat - 48)) cs else none
/-- The number that the digits are, without leading zeros. -/
def digits (cs : List Char) : Option Nat :=
  match cs with
  | [] => none
  | [c] => digitsGo 0 [c]
  | c :: r => if c = '0' then none else digitsGo 0 (c :: r)

def readNat (what : String) (ts : List String) : Except JsonError Nat :=
  match string? ts with
  | some s => match digits s.toList with
    | some n => .ok n
    | none => .error (expected what ts)
  | none => .error (expected what ts)
instance : FromJson Nat := ⟨readNat "a Nat as a string of decimal digits", false⟩
def int (cs : List Char) : Option Int :=
  match cs with
  | c :: r =>
    if c = '-' then match digits r with
      | some n => if n = 0 then none else some (-(n : Int))
      | none => none
    else match digits cs with
      | some n => some (n : Int)
      | none => none
  | [] => none
def readInt (ts : List String) : Except JsonError Int :=
  let what := "an Int as a string of decimal digits"
  match string? ts with
  | some s => match int s.toList with
    | some n => .ok n
    | none => .error (expected what ts)
  | none => .error (expected what ts)
instance : FromJson Int := ⟨readInt, false⟩
def readUInt (bits bound : Nat) (ts : List String) : Except JsonError Nat :=
  match readNat ("a UInt" ++ toString bits ++ " as a string of decimal digits") ts with
  | .ok n => if n < bound then .ok n else .error (fail (toString n ++ " is out of range for UInt" ++ toString bits))
  | .error e => .error e
instance : FromJson UInt8 := ⟨fun ts => (readUInt 8 256 ts).map UInt8.ofNat, false⟩
instance : FromJson UInt16 := ⟨fun ts => (readUInt 16 65536 ts).map UInt16.ofNat, false⟩
instance : FromJson UInt32 := ⟨fun ts => (readUInt 32 4294967296 ts).map UInt32.ofNat, false⟩
instance : FromJson UInt64 := ⟨fun ts => (readUInt 64 18446744073709551616 ts).map UInt64.ofNat, false⟩
def readBool (ts : List String) : Except JsonError Bool :=
  match ts with
  | p :: _ => if p = "true" then .ok true else if p = "false" then .ok false else .error (expected "a boolean" ts)
  | [] => .error (expected "a boolean" ts)
instance : FromJson Bool := ⟨readBool, false⟩
def readString (ts : List String) : Except JsonError String :=
  match string? ts with
  | some s => .ok s
  | none => .error (expected "a string" ts)
instance : FromJson String := ⟨readString, false⟩
def readChar (ts : List String) : Except JsonError Char :=
  match string? ts with
  | some s => match s.toList with
    | [c] => .ok c
    | _ => .error (expected "a Char (a string of one code point)" ts)
  | none => .error (expected "a Char (a string of one code point)" ts)
instance : FromJson Char := ⟨readChar, false⟩
def readUnit (ts : List String) : Except JsonError Unit := if isNull ts then .ok () else .error (expected "null" ts)
instance : FromJson Unit := ⟨readUnit, true⟩

variable {α β : Type}

def readAll (read : List String → Except JsonError α) (i : Nat) (out : List α) (xs : List (List String)) : Except JsonError (List α) :=
  match xs with
  | [] => .ok out.reverse
  | x :: xs => match read x with
    | .ok a => readAll read (i + 1) (a :: out) xs
    | .error e => .error (within ("[" ++ toString i ++ "]") e)
def readList [FromJson α] (what : String) (ts : List String) : Except JsonError (List α) :=
  match elements ts what with
  | .ok xs => readAll FromJson.read 0 [] xs
  | .error e => .error e
instance [FromJson α] : FromJson (List α) := ⟨readList "an array", false⟩
instance [FromJson α] : FromJson (Array α) := ⟨fun ts => (readList "an array" ts).map List.toArray, false⟩

def readPair [FromJson α] [FromJson β] (ts : List String) : Except JsonError (α × β) :=
  match elements ts "a pair (an array of 2 elements)" with
  | .ok [a, b] => match (FromJson.read a : Except JsonError α) with
    | .error e => .error (within "[0]" e)
    | .ok a => match (FromJson.read b : Except JsonError β) with
      | .error e => .error (within "[1]" e)
      | .ok b => .ok (a, b)
  | .ok _ => .error (expected "a pair (an array of 2 elements)" ts)
  | .error e => .error e
instance [FromJson α] [FromJson β] : FromJson (α × β) := ⟨readPair, false⟩

def readOption [FromJson α] (ts : List String) : Except JsonError (Option α) :=
  if isNull ts then .ok none else (FromJson.read ts).map some
def readBoxed [FromJson α] (ts : List String) : Except JsonError (Option α) :=
  if isNull ts then .ok none else do
    let o ← object ts "an object {\"some\": ...}"
    (field o "some").map some
instance [inst : FromJson α] : FromJson (Option α) := ⟨fun ts => if inst.nullable then readBoxed ts else readOption ts, true⟩

def readExcept [FromJson α] [FromJson β] (ts : List String) : Except JsonError (Except α β) := do
  let what := "an object {\"ok\": ...} or {\"error\": ...}"
  let o ← object ts what
  match lookup "ok" o, lookup "error" o with
  | some v, none => match (FromJson.read v : Except JsonError β) with
    | .ok a => .ok (.ok a)
    | .error e => .error (within ".ok" e)
  | none, some v => match (FromJson.read v : Except JsonError α) with
    | .ok a => .ok (.error a)
    | .error e => .error (within ".error" e)
  | _, _ => .error (expected what ts)
instance [FromJson α] [FromJson β] : FromJson (Except α β) := ⟨readExcept, false⟩

/-- The index of the first key that is not after the one before it. -/
def outOfOrder [Key α] (i : Nat) (last : α) (ks : List α) : Option Nat :=
  match ks with
  | [] => none
  | k :: ks => if Key.lt last k then outOfOrder (i + 1) k ks else some i
def inOrder [Key α] (ks : List α) : Except JsonError Bool :=
  match ks with
  | [] => .ok true
  | k :: r => match outOfOrder 1 k r with
    | none => .ok true
    | some i => .error ⟨"[" ++ toString i ++ "]", "keys must be strictly increasing: this key is not after the one before it"⟩
def readMap [Key α] [FromJson α] [FromJson β] (ts : List String) : Except JsonError (Map α β) := do
  let es : List (α × β) ← readList "an array of [key, value] pairs" ts
  let _ ← inOrder (es.map (·.1))
  .ok (Map.ofList es)
instance [Key α] [FromJson α] [FromJson β] : FromJson (Map α β) := ⟨readMap, false⟩
def readSet [Key α] [FromJson α] (ts : List String) : Except JsonError (Set α) := do
  let xs : List α ← readList "an array" ts
  let _ ← inOrder xs
  .ok (Set.ofList xs)
instance [Key α] [FromJson α] : FromJson (Set α) := ⟨readSet, false⟩

/-- The value that a text is. -/
def parse [FromJson α] (text : String) : Except String α :=
  let ps := tokens text
  match check [] (.value false) ps with
  | some e => .error ("$: not JSON: " ++ e)
  | none => match FromJson.read ps with
    | .ok a => .ok a
    | .error e => .error ("$" ++ e.path ++ ": " ++ e.why)

/-! ## `deriving Leanto.Small.FromJson` -/
namespace Deriving
open Lean Elab Command Term Meta Parser.Term

/-- The decoder of an inductive type: an enum is its constructor's name, a structure an object of its
fields, and any other type an object with a `tag`. A field that is a proof is decided on the others. -/
def mkBody (iv : InductiveVal) : TermElabM Term := do
  let type := iv.name.eraseMacroScopes.getString!
  let name (c : Name) := c.eraseMacroScopes.getString!
  let under : Array Term ← (List.replicate iv.numParams 0).toArray.mapM fun _ => `(_)
  let names := ", ".intercalate (iv.ctors.map fun c => Leanto.EncodeJson.str (name c))
  let one := quote s!"a constructor of {type} ({names})"
  let build (c : Name) : TermElabM Term := do
    let fs ← forallTelescopeReducing (← getConstInfoCtor c).type fun xs _ => do
      (xs.extract iv.numParams xs.size).mapM fun x => do
        let d ← x.fvarId!.getDecl
        if ← isType x then throwError "{c} has the field {d.userName}, a type, which JSON does not carry"
        let p ← isProof x
        -- a proof's proposition is about the fields' own names
        let prop ← if p then some <$> PrettyPrinter.delab d.type else pure none
        return (mkIdent d.userName.eraseMacroScopes, d.userName, prop)
    let mut body ← `(Except.ok (@$(mkIdent c):ident $(under ++ fs.map fun (a, _) => ⟨a.raw⟩):term*))
    for (a, n, prop) in fs.reverse do
      body ← match prop with
        | some p => `(if $a:ident : $p then $body else .error (Leanto.Small.Json.fail $(quote s!"{n} does not hold")))
        | none => `(match Leanto.Small.Json.field o $(quote (Leanto.EncodeJson.Deriving.key n)) with
          | .ok $a:ident => $body
          | .error e => .error e)
    return body
  let data ← iv.ctors.anyM fun c => return (← getConstInfoCtor c).numFields > 0
  if isStructure (← getEnv) iv.name then
    let b ← build iv.ctors.head!
    `(match Leanto.Small.Json.object ts $(quote s!"{Leanto.withArticle type} (an object)") with
      | .error e => .error e
      | .ok o => $b)
  else if !data && iv.numParams == 0 then
    let mut out ← `(.error (Leanto.Small.Json.expected $one ts))
    for c in iv.ctors.reverse do out ← `(if s = $(quote (name c)) then .ok $(mkIdent c) else $out)
    `(match Leanto.Small.Json.string? ts with
      | some s => $out
      | none => .error (Leanto.Small.Json.expected $one ts))
  else
    let mut out ← `(.error (Leanto.Small.Json.within ".tag" (Leanto.Small.Json.expected $one t)))
    for c in iv.ctors.reverse do
      let b ← build c
      out ← `(if s = $(quote (name c)) then $b else $out)
    `(match Leanto.Small.Json.object ts $(quote s!"{Leanto.withArticle type} (an object with a \"tag\")") with
      | .error e => .error e
      | .ok o =>
        let t := (Leanto.Small.Json.lookup "tag" o).getD []
        let s := (Leanto.Small.Json.string? t).getD ""
        $out)

/-- `Leanto.EncodeJson`, as `deriving` it gives, with the text between the values written out. -/
def mkEncode (iv : InductiveVal) : TermElabM Term := do
  let str := Leanto.EncodeJson.str
  let data ← iv.ctors.anyM fun c => return (← getConstInfoCtor c).numFields > 0
  let struct := isStructure (← getEnv) iv.name
  let mut alts := #[]
  for c in iv.ctors do
    let tag := str c.eraseMacroScopes.getString!
    let fs ← forallTelescopeReducing (← getConstInfoCtor c).type fun xs _ => do
      (xs.extract iv.numParams xs.size).mapM fun x => do
        let n ← x.fvarId!.getUserName
        return if (← isProof x) || (← isType x) then none else some n
    let mut vars : Array Term := #[]
    let mut out : Option Term := none
    let mut text := if struct then "{" else if !data && iv.numParams == 0 then tag else "{\"tag\":" ++ tag
    for f in fs do
      let some n := f | vars := vars.push (← `(_)); continue
      let x := mkIdent (← mkFreshUserName `a)
      vars := vars.push x
      let before := text ++ (if text == "{" || text == "" && out.isNone then "" else ",") ++ str (Leanto.EncodeJson.Deriving.key n) ++ ":"
      out := some (← match out with
        | some o => `($o ++ $(quote before) ++ Leanto.encodeJson $x)
        | none => `($(quote before) ++ Leanto.encodeJson $x))
      text := ""
    if struct || data || iv.numParams != 0 then text := text ++ "}"
    let body ← match out with | some o => `($o ++ $(quote text)) | none => `($(quote text))
    let under : Array Term ← (List.replicate iv.numParams 0).toArray.mapM fun _ => `(_)
    alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | @$(mkIdent c):ident $(under ++ vars):term* => $body))
  `(fun x => match x with $alts:matchAlt*)

open TSyntax.Compat in
def encode (n : Name) : CommandElabM Unit := do
  let cmd ← liftTermElabM do
    let some (.inductInfo iv) := (← getEnv).find? n | throwError "{n} is not an inductive type"
    let args ← Deriving.mkInductArgNames iv
    let binders := (← Deriving.mkImplicitBinders args) ++ (← Deriving.mkInstImplicitBinders ``Leanto.EncodeJson iv args)
    `(instance $(mkIdent `instToJson):ident $binders:bracketedBinder* : Leanto.EncodeJson $(← Deriving.mkInductiveApp iv args) := ⟨$(← mkEncode iv), false⟩)
  elabCommand cmd

open TSyntax.Compat in
def handler (names : Array Name) : CommandElabM Bool := do
  for n in names do
    let cmds ← liftTermElabM do
      let some (.inductInfo iv) := (← getEnv).find? n | throwError "{n} is not an inductive type"
      if iv.isRec || iv.all.length > 1 then throwError "Leanto.Small.FromJson: {n} is a recursive type"
      let args ← Deriving.mkInductArgNames iv
      let binders := (← Deriving.mkImplicitBinders args) ++ (← Deriving.mkInstImplicitBinders ``FromJson iv args)
      let type ← Deriving.mkInductiveApp iv args
      let f := mkIdent (`_root_ ++ n ++ `readJson)
      return #[← `(def $f:ident $binders:bracketedBinder* (ts : List String) : Except Leanto.Small.Json.JsonError $type := $(← mkBody iv)),
        ← `(instance $(mkIdent (`_root_ ++ n ++ `instFromJson)):ident $binders:bracketedBinder* : Leanto.Small.FromJson $type := ⟨$(mkIdent (n ++ `readJson)), false⟩)]
    for c in cmds do elabCommand c
  return true
initialize registerDerivingHandler ``FromJson handler
end Deriving
end Json
end Leanto.Small
