import Small.Strings
import Leanto.Json
/-!
# JSON text to Lean values and back

Ordinary Lean, translated and proved like a user's code, so that no language has its own version.
What a value's text is, is `Leanto.EncodeJson` (Leanto/Json.lean, docs/design.md §3.5); `FromJson`
reads it. The text becomes a list of tokens, whose grammar is checked once for the whole text; then
each type takes its tokens apart. Nothing here recurses as deep as the text is nested.

The rules are those of the generated decoders before this one: an object with the same key twice, an
escaped lone surrogate, a map whose keys are not in order and a missing field are errors; a field that the type does not
have is ignored; an error names the place (`$.items[2].qty: expected …, got …`).
-/
namespace Small

/-- A map is its entries in key order. -/
instance {κ ν : Type} [Leanto.EncodeJson κ] [Leanto.EncodeJson ν] : Leanto.EncodeJson (Map κ ν) :=
  ⟨fun m => Leanto.EncodeJson.arr (m.toList.map fun (k, v) => Leanto.EncodeJson.arr [Leanto.encodeJson k, Leanto.encodeJson v]), false⟩
/-- A set is its elements in order. -/
instance {α : Type} [Key α] [Leanto.EncodeJson α] : Leanto.EncodeJson (Set α) :=
  ⟨fun s => Leanto.EncodeJson.arr (s.toList.map Leanto.encodeJson), false⟩

namespace Json

inductive JsonToken where
  | openObj | closeObj | openArr | closeArr | comma | colon
  | str (s : String) | num (text : String) | yes | no | null

/-! ## Tokens -/

def isSpace (c : Char) : Bool := c = ' ' || c = '\n' || c = '\r' || c = '\t'
def punct (c : Char) : Option JsonToken :=
  if c = ',' then some .comma else if c = ':' then some .colon
  else if c = '{' then some .openObj else if c = '}' then some .closeObj
  else if c = '[' then some .openArr else if c = ']' then some .closeArr else none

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

/-- The token of a run of characters that is neither punctuation nor a string. -/
def word (rev : List Char) : Except String JsonToken :=
  let s := String.ofList rev.reverse
  if s = "true" then .ok .yes else if s = "false" then .ok .no else if s = "null" then .ok .null
  else if isNumber .start rev.reverse then .ok (.num s)
  else .error ("unexpected " ++ Leanto.EncodeJson.str s)

def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55) else none
def escaped (c : Char) : Option Char :=
  if c = '"' || c = '\\' || c = '/' then some c
  else if c = 'n' then some '\n' else if c = 't' then some '\t' else if c = 'r' then some '\r'
  else if c = 'b' then some '\x08' else if c = 'f' then some '\x0c' else none

/-- What is being read. `rev` is the text so far, last first. -/
inductive JsonLexer where
  | top
  | word (rev : List Char)
  | str (rev : List Char)
  /-- after `\` -/
  | esc (rev : List Char)
  /-- after `\u` and `count` digits, with value `n`; `high` is the first half of a pair, or 0 -/
  | hex (rev : List Char) (high n count : Nat)
  /-- between the halves of a pair, before or after the second `\` -/
  | pair (rev : List Char) (high : Nat) (slash : Bool)

def lone : String := "a string with a lone surrogate is not a Lean String"

def lex (st : JsonLexer) (out : List JsonToken) (cs : List Char) : Except String (List JsonToken) :=
  match cs with
  | [] => match st with
    | .top => .ok out.reverse
    | .word rev => match word rev with
      | .ok t => .ok (t :: out).reverse
      | .error e => .error e
    | _ => .error "the text ends inside a string"
  | c :: cs => match st with
    | .str rev =>
      if c = '"' then lex .top (.str (String.ofList rev.reverse) :: out) cs
      else if c = '\\' then lex (.esc rev) out cs
      else if c < ' ' then .error "a control character in a string"
      else lex (.str (c :: rev)) out cs
    | .top =>
      if c = '"' then lex (.str []) out cs
      else if isSpace c then lex .top out cs
      else match punct c with
        | some t => lex .top (t :: out) cs
        | none => lex (.word [c]) out cs
    | .word rev =>
      if c = '"' then .error "a string right after a word"
      else if isSpace c then match word rev with
        | .ok w => lex .top (w :: out) cs
        | .error e => .error e
      else match punct c with
        | some t => match word rev with
          | .ok w => lex .top (t :: w :: out) cs
          | .error e => .error e
        | none => lex (.word (c :: rev)) out cs
    | .esc rev =>
      if c = 'u' then lex (.hex rev 0 0 0) out cs
      else match escaped c with
        | some d => lex (.str (d :: rev)) out cs
        | none => .error "an escape that JSON does not have"
    | .hex rev high n count => match hexDigit c with
      | none => .error "\\u needs 4 hex digits"
      | some d =>
        let n := 16 * n + d
        if count < 3 then lex (.hex rev high n (count + 1)) out cs
        else if high = 0 then
          if n < 0xd800 || 0xdfff < n then lex (.str (Char.ofNat n :: rev)) out cs
          else if n < 0xdc00 then lex (.pair rev n false) out cs
          else .error lone
        else if 0xdc00 ≤ n && n ≤ 0xdfff then
          lex (.str (Char.ofNat (0x10000 + (high - 0xd800) * 1024 + (n - 0xdc00)) :: rev)) out cs
        else .error lone
    | .pair rev high slash =>
      if slash then if c = 'u' then lex (.hex rev high 0 0) out cs else .error lone
      else if c = '\\' then lex (.pair rev high true) out cs else .error lone

/-! ## Grammar -/

/-- What may come next. -/
inductive JsonWant where
  | value | valueOrClose | key | keyOrClose | colon | next

/-- That the tokens are one value. `inside` is what is open around them: an object with the keys it
has had, or an array. -/
def check (inside : List (Option (Map String Bool))) (want : JsonWant) (ts : List JsonToken) : Except String Bool :=
  match ts with
  | [] => match inside, want with
    | [], .next => .ok true
    | _, _ => .error "the text ends too early"
  | t :: ts => match want with
    | .next => match inside with
      | [] => .error "text after the value"
      | some keys :: up => match t with
        | .comma => check (some keys :: up) .key ts
        | .closeObj => check up .next ts
        | _ => .error "expected , or } in an object"
      | none :: up => match t with
        | .comma => check (none :: up) .value ts
        | .closeArr => check up .next ts
        | _ => .error "expected , or ] in an array"
    | .colon => match t with
      | .colon => check inside .value ts
      | _ => .error "expected : after a key"
    | .key => match t, inside with
      | .str k, some keys :: up =>
        if keys.contains k then .error ("duplicate key " ++ Leanto.EncodeJson.str k ++ " in an object")
        else check (some (keys.insert k true) :: up) .colon ts
      | _, _ => .error "expected a key"
    | .keyOrClose => match t, inside with
      | .str k, some keys :: up => check (some (keys.insert k true) :: up) .colon ts
      | .closeObj, _ :: up => check up .next ts
      | _, _ => .error "expected a key or }"
    | .value => match t with
      | .openObj => check (some .empty :: inside) .keyOrClose ts
      | .openArr => check (none :: inside) .valueOrClose ts
      | .closeObj | .closeArr | .comma | .colon => .error "expected a value"
      | _ => check inside .next ts
    | .valueOrClose => match t with
      | .openObj => check (some .empty :: inside) .keyOrClose ts
      | .openArr => check (none :: inside) .valueOrClose ts
      | .closeArr => check (inside.drop 1) .next ts
      | .closeObj | .comma | .colon => .error "expected a value or ]"
      | _ => check inside .next ts

/-- The parts between the commas of an array or an object, whose first token is gone. -/
def parts (depth : Nat) (part : List JsonToken) (out : List (List JsonToken)) (ts : List JsonToken) : List (List JsonToken) :=
  match ts with
  | [] => out.reverse
  | t :: ts => match t with
    | .openObj | .openArr => parts (depth + 1) (t :: part) out ts
    | .closeObj | .closeArr =>
      if depth = 0 then match part with
        | [] => out.reverse
        | _ => (part.reverse :: out).reverse
      else parts (depth - 1) (t :: part) out ts
    | .comma => if depth = 0 then parts depth [] (part.reverse :: out) ts else parts depth (t :: part) out ts
    | _ => parts depth (t :: part) out ts

/-! ## Errors -/

/-- A value that is not of its type: its place inside the one that is being read, and why. -/
structure JsonError where
  path : String
  why : String

def fail (why : String) : JsonError := ⟨"", why⟩
def describe (ts : List JsonToken) : String :=
  match ts with
  | .str s :: _ => "the string " ++ Leanto.EncodeJson.str (if 40 < s.length then String.ofList (s.toList.take 40) ++ "…" else s)
  | .num n :: _ => "the number " ++ n
  | .yes :: _ => "the boolean true"
  | .no :: _ => "the boolean false"
  | .null :: _ => "null"
  | .openArr :: _ => "an array"
  | .openObj :: _ => "an object"
  | _ => "nothing"
def expected (what : String) (ts : List JsonToken) : JsonError := fail ("expected " ++ what ++ ", got " ++ describe ts)
/-- An error of what is at `path`. -/
def within (path : String) (e : JsonError) : JsonError := ⟨path ++ e.path, e.why⟩
/-- `.key`, or `["key"]` if it is not a name. -/
def keyPath (key : String) : String :=
  let start (c : Char) := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || c = '_' || c = '$'
  match key.toList with
  | c :: cs => if start c && cs.all (fun c => start c || ('0' ≤ c && c ≤ '9')) then "." ++ key
    else "[" ++ Leanto.EncodeJson.str key ++ "]"
  | [] => "[\"\"]"

def elements (ts : List JsonToken) (what : String) : Except JsonError (List (List JsonToken)) :=
  match ts with
  | .openArr :: ts => .ok (parts 0 [] [] ts)
  | _ => .error (expected what ts)
def entry (ts : List JsonToken) : String × List JsonToken :=
  match ts with
  | .str k :: .colon :: v => (k, v)
  | _ => ("", [])
def object (ts : List JsonToken) (what : String) : Except JsonError (List (String × List JsonToken)) :=
  match ts with
  | .openObj :: ts => .ok ((parts 0 [] [] ts).map entry)
  | _ => .error (expected what ts)
def lookup (key : String) (o : List (String × List JsonToken)) : Option (List JsonToken) :=
  match o with
  | [] => none
  | (k, v) :: o => if k = key then some v else lookup key o

end Json

/-- Reads what `Leanto.EncodeJson` writes. -/
class FromJson (α : Type) where
  read : List Json.JsonToken → Except Json.JsonError α
  /-- Whether the text can be `null`: an `Option` of it then boxes `some`. -/
  nullable : Bool := false

namespace Json

def field {α : Type} [FromJson α] (o : List (String × List JsonToken)) (key : String) : Except JsonError α :=
  match lookup key o with
  | some v => match (FromJson.read v : Except JsonError α) with
    | .ok a => .ok a
    | .error e => .error (within (keyPath key) e)
  | none => .error (fail ("missing field " ++ Leanto.EncodeJson.str key))

def digits (cs : List Char) : Bool :=
  match cs with
  | [] => false
  | c :: r => cs.all (fun c => '0' ≤ c && c ≤ '9') && (c ≠ '0' || r.isEmpty)
def natOf (cs : List Char) : Nat := cs.foldl (fun n c => 10 * n + (c.toNat - 48)) 0

def readNat (what : String) (ts : List JsonToken) : Except JsonError Nat :=
  match ts with
  | .str s :: _ => if digits s.toList then .ok (natOf s.toList) else .error (expected what ts)
  | _ => .error (expected what ts)
instance : FromJson Nat := ⟨readNat "a Nat as a string of decimal digits", false⟩
def readInt (ts : List JsonToken) : Except JsonError Int :=
  let what := "an Int as a string of decimal digits"
  match ts with
  | .str s :: _ => match s.toList with
    | '-' :: cs => if digits cs && natOf cs ≠ 0 then .ok (-(natOf cs : Int)) else .error (expected what ts)
    | cs => if digits cs then .ok (natOf cs : Int) else .error (expected what ts)
  | _ => .error (expected what ts)
instance : FromJson Int := ⟨readInt, false⟩
def readUInt (bits bound : Nat) (ts : List JsonToken) : Except JsonError Nat :=
  match readNat ("a UInt" ++ toString bits ++ " as a string of decimal digits") ts with
  | .ok n => if n < bound then .ok n else .error (fail (toString n ++ " is out of range for UInt" ++ toString bits))
  | .error e => .error e
instance : FromJson UInt8 := ⟨fun ts => (readUInt 8 256 ts).map UInt8.ofNat, false⟩
instance : FromJson UInt16 := ⟨fun ts => (readUInt 16 65536 ts).map UInt16.ofNat, false⟩
instance : FromJson UInt32 := ⟨fun ts => (readUInt 32 4294967296 ts).map UInt32.ofNat, false⟩
instance : FromJson UInt64 := ⟨fun ts => (readUInt 64 18446744073709551616 ts).map UInt64.ofNat, false⟩
def readBool (ts : List JsonToken) : Except JsonError Bool :=
  match ts with
  | .yes :: _ => .ok true
  | .no :: _ => .ok false
  | _ => .error (expected "a boolean" ts)
instance : FromJson Bool := ⟨readBool, false⟩
def readString (ts : List JsonToken) : Except JsonError String :=
  match ts with
  | .str s :: _ => .ok s
  | _ => .error (expected "a string" ts)
instance : FromJson String := ⟨readString, false⟩
def readChar (ts : List JsonToken) : Except JsonError Char :=
  match ts with
  | .str s :: _ => match s.toList with
    | [c] => .ok c
    | _ => .error (expected "a Char (a string of one code point)" ts)
  | _ => .error (expected "a Char (a string of one code point)" ts)
instance : FromJson Char := ⟨readChar, false⟩
def readUnit (ts : List JsonToken) : Except JsonError Unit :=
  match ts with
  | .null :: _ => .ok ()
  | _ => .error (expected "null" ts)
instance : FromJson Unit := ⟨readUnit, true⟩

variable {α β : Type}

def readAll (read : List JsonToken → Except JsonError α) (i : Nat) (out : List α) (xs : List (List JsonToken)) : Except JsonError (List α) :=
  match xs with
  | [] => .ok out.reverse
  | x :: xs => match read x with
    | .ok a => readAll read (i + 1) (a :: out) xs
    | .error e => .error (within ("[" ++ toString i ++ "]") e)
def readList [FromJson α] (what : String) (ts : List JsonToken) : Except JsonError (List α) :=
  match elements ts what with
  | .ok xs => readAll FromJson.read 0 [] xs
  | .error e => .error e
instance [FromJson α] : FromJson (List α) := ⟨readList "an array", false⟩
instance [FromJson α] : FromJson (Array α) := ⟨fun ts => (readList "an array" ts).map List.toArray, false⟩

def readPair [FromJson α] [FromJson β] (ts : List JsonToken) : Except JsonError (α × β) :=
  match elements ts "a pair (an array of 2 elements)" with
  | .ok [a, b] => match (FromJson.read a : Except JsonError α) with
    | .error e => .error (within "[0]" e)
    | .ok a => match (FromJson.read b : Except JsonError β) with
      | .error e => .error (within "[1]" e)
      | .ok b => .ok (a, b)
  | .ok _ => .error (expected "a pair (an array of 2 elements)" ts)
  | .error e => .error e
instance [FromJson α] [FromJson β] : FromJson (α × β) := ⟨readPair, false⟩

def readOption [FromJson α] (ts : List JsonToken) : Except JsonError (Option α) :=
  match ts with
  | .null :: _ => .ok none
  | _ => (FromJson.read ts).map some
def readBoxed [FromJson α] (ts : List JsonToken) : Except JsonError (Option α) :=
  match ts with
  | .null :: _ => .ok none
  | _ => do
    let o ← object ts "an object {\"some\": ...}"
    (field o "some").map some
instance [inst : FromJson α] : FromJson (Option α) := ⟨fun ts => if inst.nullable then readBoxed ts else readOption ts, true⟩

def readExcept [FromJson α] [FromJson β] (ts : List JsonToken) : Except JsonError (Except α β) := do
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
def readMap [Key α] [FromJson α] [FromJson β] (ts : List JsonToken) : Except JsonError (Map α β) := do
  let es : List (α × β) ← readList "an array of [key, value] pairs" ts
  let _ ← inOrder (es.map (·.1))
  .ok (Map.ofList es)
instance [Key α] [FromJson α] [FromJson β] : FromJson (Map α β) := ⟨readMap, false⟩
def readSet [Key α] [FromJson α] (ts : List JsonToken) : Except JsonError (Set α) := do
  let xs : List α ← readList "an array" ts
  let _ ← inOrder xs
  .ok (Set.ofList xs)
instance [Key α] [FromJson α] : FromJson (Set α) := ⟨readSet, false⟩

/-- The value that a text is. -/
def parse [FromJson α] (text : String) : Except String α :=
  match lex .top [] text.toList with
  | .error e => .error ("$: not JSON: " ++ e)
  | .ok ts => match check [] .value ts with
    | .error e => .error ("$: not JSON: " ++ e)
    | .ok _ => match FromJson.read ts with
      | .ok a => .ok a
      | .error e => .error ("$" ++ e.path ++ ": " ++ e.why)

/-! ## `deriving Small.FromJson` -/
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
        | some p => `(if $a:ident : $p then $body else .error (Small.Json.fail $(quote s!"{n} does not hold")))
        | none => `(match Small.Json.field o $(quote (Leanto.EncodeJson.Deriving.key n)) with
          | .ok $a:ident => $body
          | .error e => .error e)
    return body
  let data ← iv.ctors.anyM fun c => return (← getConstInfoCtor c).numFields > 0
  if isStructure (← getEnv) iv.name then
    let b ← build iv.ctors.head!
    `(match Small.Json.object ts $(quote s!"{Leanto.withArticle type} (an object)") with
      | .error e => .error e
      | .ok o => $b)
  else if !data && iv.numParams == 0 then
    let mut out ← `(.error (Small.Json.expected $one ts))
    for c in iv.ctors.reverse do out ← `(if s = $(quote (name c)) then .ok $(mkIdent c) else $out)
    `(match ts with
      | .str s :: _ => $out
      | _ => .error (Small.Json.expected $one ts))
  else
    let mut out ← `(.error (Small.Json.within ".tag" (Small.Json.expected $one t)))
    for c in iv.ctors.reverse do
      let b ← build c
      out ← `(if s = $(quote (name c)) then $b else $out)
    `(match Small.Json.object ts $(quote s!"{Leanto.withArticle type} (an object with a \"tag\")") with
      | .error e => .error e
      | .ok o =>
        let t := (Small.Json.lookup "tag" o).getD []
        let s := match t with | .str s :: _ => s | _ => ""
        $out)

open TSyntax.Compat in
def handler (names : Array Name) : CommandElabM Bool := do
  for n in names do
    let cmds ← liftTermElabM do
      let some (.inductInfo iv) := (← getEnv).find? n | throwError "{n} is not an inductive type"
      if iv.isRec || iv.all.length > 1 then throwError "Small.FromJson: {n} is a recursive type"
      let args ← Deriving.mkInductArgNames iv
      let binders := (← Deriving.mkImplicitBinders args) ++ (← Deriving.mkInstImplicitBinders ``FromJson iv args)
      let type ← Deriving.mkInductiveApp iv args
      let f := mkIdent (`_root_ ++ n ++ `readJson)
      return #[← `(def $f:ident $binders:bracketedBinder* (ts : List Small.Json.JsonToken) : Except Small.Json.JsonError $type := $(← mkBody iv)),
        ← `(instance $(mkIdent (`_root_ ++ n ++ `instFromJson)):ident $binders:bracketedBinder* : Small.FromJson $type := ⟨$(mkIdent (n ++ `readJson)), false⟩)]
    for c in cmds do elabCommand c
  return true
initialize registerDerivingHandler ``FromJson handler
end Deriving
end Json
end Small
