import Lean
import Leanto.Article
import Std.Data.HashMap
import Std.Data.HashSet
import Std.Data.TreeMap
import Std.Data.TreeSet
import Leanto.Json
import Leanto.JsonApiParse

/-!
# Reading the JSON encoding back, in Lean (docs/design.md §3.5)

`Leanto.DecodeJson α` reads what `Leanto.EncodeJson α` writes, which is also
what the generated codecs write in every language. `leanto replay` uses it to
read a trace recorded by a host (inputs and responses written by the
generated TypeScript, Ruby or Python codecs) back into Lean values.

```lean
inductive Shape where
  | circle (r : Nat)
  | rect (w h : Nat)
  deriving Leanto.EncodeJson, Leanto.DecodeJson

#eval Leanto.decodeJsonText (α := Shape) "{\"tag\":\"rect\",\"w\":\"2\",\"h\":\"3\"}"
```

It is as strict as the generated decoders: numbers are canonical strings of
digits, a `UIntN` is below `2^N`, a union needs its `"tag"`, and an error
names the JSON path of the first malformed value
(`$.items[2].qty: expected a Nat as a string of decimal digits, got the number 3`).
Object fields the type does not have are ignored. Types with a proof field
or a field that is a type (`Nat53`, `Fin n`, ...) are not derivable.
-/

namespace Leanto

open Lean (Json)

class DecodeJson (α : Type u) where
  /-- Decode `j`, which sits at `path` (`$`, `$.items[2]`) in the document. -/
  decodeJson : Json → String → Except String α
  /-- Whether the encoding can be `null`: an `Option` of `α` is then boxed. -/
  nullable : Bool := false

namespace DecodeJson

def fail (path msg : String) : Except String α := .error s!"{path}: {msg}"

/-- How a JSON value is described in an error: as the generated decoders do. -/
def describe : Json → String
  | .null => "null"
  | .bool b => s!"the boolean {b}"
  | .num n => s!"the number {n}"
  | .str s => s!"the string {EncodeJson.str (if s.length > 40 then (s.take 40).toString ++ "…" else s)}"
  | .arr _ => "an array"
  | .obj _ => "an object"

def expected (path what : String) (j : Json) : Except String α :=
  fail path s!"expected {what}, got {describe j}"

def canonicalDigits (s : String) : Bool :=
  !s.isEmpty && s.all Char.isDigit && (s == "0" || !s.startsWith "0")

def nat (j : Json) (path : String) : Except String Nat :=
  match j with
  | .str s => if canonicalDigits s then pure s.toNat! else expected path "a Nat as a string of decimal digits" j
  | _ => expected path "a Nat as a string of decimal digits" j

def uint (bits : Nat) (j : Json) (path : String) : Except String Nat := do
  let n ← nat j path |>.mapError fun _ => s!"{path}: expected a UInt{bits} as a string of decimal digits, got {describe j}"
  if n < 2 ^ bits then pure n else fail path s!"expected a UInt{bits}, got {n}"

instance : DecodeJson Nat := ⟨nat, false⟩
instance : DecodeJson Int where
  decodeJson j path := match j with
    | .str s =>
      if s.startsWith "-" then
        let d := (s.drop 1).toString
        if canonicalDigits d && d != "0" then pure (-(d.toNat! : Int))
        else expected path "an Int as a string of decimal digits" j
      else if canonicalDigits s then pure (s.toNat! : Int)
      else expected path "an Int as a string of decimal digits" j
    | _ => expected path "an Int as a string of decimal digits" j
instance : DecodeJson UInt8 := ⟨fun j p => (uint 8 j p).map UInt8.ofNat, false⟩
instance : DecodeJson UInt16 := ⟨fun j p => (uint 16 j p).map UInt16.ofNat, false⟩
instance : DecodeJson UInt32 := ⟨fun j p => (uint 32 j p).map UInt32.ofNat, false⟩
instance : DecodeJson UInt64 := ⟨fun j p => (uint 64 j p).map UInt64.ofNat, false⟩
/-- A signed decimal digit string (an optional `-`, never `-0`, no leading
zeros) in `[-2^(bits-1), 2^(bits-1)-1]`, as the `Int8`..`Int64`/`ISize`
decoders take (`docs/design.md §3.5`). -/
def sint (bits : Nat) (j : Json) (path : String) : Except String Int := do
  let n ← match j with
    | .str s =>
      if s.startsWith "-" then
        let d := (s.drop 1).toString
        if canonicalDigits d && d != "0" then pure (-(d.toNat! : Int))
        else expected path s!"an Int{bits} as a string of decimal digits" j
      else if canonicalDigits s then pure (s.toNat! : Int)
      else expected path s!"an Int{bits} as a string of decimal digits" j
    | _ => expected path s!"an Int{bits} as a string of decimal digits" j
  let low : Int := -((1 : Int) <<< (bits - 1))
  let high : Int := (1 <<< (bits - 1)) - 1
  if low ≤ n && n ≤ high then pure n else fail path s!"expected an Int{bits}, got {n}"

instance : DecodeJson Int8 := ⟨fun j p => (sint 8 j p).map Int8.ofInt, false⟩
instance : DecodeJson Int16 := ⟨fun j p => (sint 16 j p).map Int16.ofInt, false⟩
instance : DecodeJson Int32 := ⟨fun j p => (sint 32 j p).map Int32.ofInt, false⟩
instance : DecodeJson Int64 := ⟨fun j p => (sint 64 j p).map Int64.ofInt, false⟩
instance : DecodeJson ISize := ⟨fun j p => (sint 64 j p).map ISize.ofInt, false⟩
/-- 16 hex digits (lowercase) as a `Nat`. -/
def hexDigitsToNat (s : String) : Nat :=
  s.foldl (init := 0) fun acc c =>
    acc * 16 + (if '0' ≤ c && c ≤ '9' then c.toNat - '0'.toNat
      else if 'a' ≤ c && c ≤ 'f' then c.toNat - 'a'.toNat + 10 else 0)

instance : DecodeJson Float where
  decodeJson j p := match j with
    | .str s =>
      let hex := (s.drop 2).toString
      if s.length == 18 && s.startsWith "0x" && hex.all fun c =>
          ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f') then
        pure (Float.ofBits (UInt64.ofNat (hexDigitsToNat hex)))
      else expected p "a Float (its IEEE-754 bits as \"0x\" and 16 hex digits)" j
    | _ => expected p "a Float (its IEEE-754 bits as \"0x\" and 16 hex digits)" j
instance : DecodeJson Bool where
  decodeJson | .bool b, _ => pure b | j, p => expected p "a boolean" j
instance : DecodeJson String where
  decodeJson | .str s, _ => pure s | j, p => expected p "a string" j
instance : DecodeJson Char where
  decodeJson
    | .str s, p => match s.toList with
      | [c] => pure c
      | _ => expected p "a string of one character" (.str s)
    | j, p => expected p "a string of one character" j
instance : DecodeJson Unit where
  decodeJson | .null, _ => pure () | j, p => expected p "null" j
  nullable := true

def array [DecodeJson α] (j : Json) (path : String) : Except String (Array α) :=
  match j with
  | .arr xs => xs.mapIdxM fun i x => decodeJson x s!"{path}[{i}]"
  | _ => expected path "an array" j

instance [DecodeJson α] : DecodeJson (List α) := ⟨fun j p => (array j p).map Array.toList, false⟩
instance [DecodeJson α] : DecodeJson (Array α) := ⟨array, false⟩

/-- The object `j`, or an error saying it should be `what`. -/
def object (j : Json) (path what : String) : Except String Json :=
  match j with
  | .obj _ => pure j
  | _ => expected path what j

/-- The JSON path of field `key` of the object at `path`. -/
def fieldPath (path key : String) : String :=
  if !key.isEmpty && key.all (fun c => c.isAlphanum || c == '_') && !(key.front).isDigit
  then s!"{path}.{key}" else s!"{path}[{EncodeJson.str key}]"

/-- Field `key` of the object `o` (at `path`). A missing field is `null`
when the type's encoding can be `null` (an `Option` field), else an error. -/
def field [inst : DecodeJson α] (o : Json) (path key : String) : Except String α :=
  match o.getObjVal? key with
  | .ok v => decodeJson v (fieldPath path key)
  | .error _ =>
    if inst.nullable then decodeJson .null (fieldPath path key)
    else fail path s!"missing field {EncodeJson.str key}"

instance [inst : DecodeJson α] : DecodeJson (Option α) where
  decodeJson j path := match j with
    | .null => pure none
    | _ =>
      if inst.nullable then do
        let o ← object j path "an object {\"some\": ...}"
        match o.getObjVal? "some" with
        | .ok v => some <$> decodeJson v (fieldPath path "some")
        | .error _ => fail path "missing field \"some\""
      else some <$> decodeJson j path
  nullable := true

instance [DecodeJson ε] [DecodeJson α] : DecodeJson (Except ε α) where
  decodeJson j path := do
    let o ← object j path "an object {\"ok\": ...} or {\"error\": ...}"
    -- exactly one of the two (docs/design.md §3.5), as every generated decoder
    match o.getObjVal? "ok", o.getObjVal? "error" with
    | .ok v, .error _ => .ok <$> decodeJson v (fieldPath path "ok")
    | .error _, .ok e => .error <$> decodeJson e (fieldPath path "error")
    | _, _ => expected path "an object {\"ok\": ...} or {\"error\": ...}" j

instance {α β : Type} [DecodeJson α] [DecodeJson β] : DecodeJson (α × β) where
  decodeJson j path := match j with
    | .arr #[a, b] => do pure (← decodeJson a s!"{path}[0]", ← decodeJson b s!"{path}[1]")
    | _ => expected path "an array of 2 elements" j

instance {κ ν : Type} [BEq κ] [Hashable κ] [DecodeJson κ] [DecodeJson ν] : DecodeJson (Std.HashMap κ ν) where
  decodeJson j path := do
    let kvs : Array (κ × ν) ← array j path
    let mut m : Std.HashMap κ ν := {}
    for h : i in [0:kvs.size] do
      let (k, v) := kvs[i]
      if m.contains k then fail s!"{path}[{i}]" "duplicate key"
      m := m.insert k v
    return m

/-- An ordered map from `[key, value]` pairs whose keys are strictly increasing
(docs/design.md §3.3.1): a repeated or out-of-order key is an error. -/
instance {κ ν : Type} {cmp : κ → κ → Ordering} [DecodeJson κ] [DecodeJson ν] :
    DecodeJson (Std.TreeMap κ ν cmp) where
  decodeJson j path := do
    let kvs : Array (κ × ν) ← array j path
    let mut m : Std.TreeMap κ ν cmp := {}
    let mut prev : Option κ := none
    for h : i in [0:kvs.size] do
      let (k, v) := kvs[i]
      if let some p := prev then
        unless cmp p k == .lt do fail s!"{path}[{i}]" "keys must be strictly increasing: this key is not after the one before it"
      prev := some k
      m := m.insert k v
    return m

instance {α : Type} {cmp : α → α → Ordering} [DecodeJson α] : DecodeJson (Std.TreeSet α cmp) where
  decodeJson j path := do
    let xs : Array α ← array j path
    let mut s : Std.TreeSet α cmp := {}
    let mut prev : Option α := none
    for h : i in [0:xs.size] do
      if let some p := prev then
        unless cmp p xs[i] == .lt do fail s!"{path}[{i}]" "keys must be strictly increasing: this key is not after the one before it"
      prev := some xs[i]
      s := s.insert xs[i]
    return s

instance [BEq α] [Hashable α] [DecodeJson α] : DecodeJson (Std.HashSet α) where
  decodeJson j path := do
    let xs : Array α ← array j path
    let mut s : Std.HashSet α := {}
    for h : i in [0:xs.size] do
      if s.contains xs[i] then fail s!"{path}[{i}]" "duplicate element"
      s := s.insert xs[i]
    return s

/-- `a constructor of T ("a", "b")`, as the generated decoders say it. -/
def ctorsOf (type : String) (ctors : List String) : String :=
  s!"a constructor of {type} ({", ".intercalate (ctors.map EncodeJson.str)})"

/-- The constructor name of a union value (its `"tag"`), one of `ctors`. -/
def tag (o : Json) (path type : String) (ctors : List String) : Except String String :=
  match o.getObjVal? "tag" with
  | .ok (.str t) => if ctors.contains t then pure t else expected (fieldPath path "tag") (ctorsOf type ctors) (.str t)
  | .ok v => expected (fieldPath path "tag") (ctorsOf type ctors) v
  | .error _ => fail (fieldPath path "tag") s!"expected {ctorsOf type ctors}, got nothing"

/-- The constructor name of an enum value (a string), one of `ctors`. -/
def enumTag (j : Json) (path type : String) (ctors : List String) : Except String String :=
  match j with
  | .str t => if ctors.contains t then pure t else expected path (ctorsOf type ctors) j
  | _ => expected path (ctorsOf type ctors) j

end DecodeJson

export DecodeJson (decodeJson)

/-- Decode JSON text (`$` is the whole document). -/
def decodeJsonText [DecodeJson α] (text : String) : Except String α := do
  let j ← Json.parse text |>.mapError (s!"$: not JSON: {·}")
  decodeJson j "$"

/-! ## The API decoding (docs/proposals/api-json.md)

`DecodeApiJson α` reads `EncodeApiJson α`'s text. It differs from `DecodeJson`
in what is a number: `UInt8`, `UInt16`, `UInt32` (and `Nat53`/`Int53`,
Bounded.lean) are a JSON number whose exact value is an integer in range, so
`4`, `4.0` and `4e0` are all 4. Objects may repeat a key: the last value
wins (`decodeApiJsonText` reads with `ApiParse.parseLast`). Everything else
is the canonical decoder's, with the API decoders of its parts. -/

class DecodeApiJson (α : Type u) where
  /-- Decode `j`, which sits at `path` (`$`, `$.items[2]`) in the document. -/
  decodeApiJson : Json → String → Except String α
  /-- Whether the encoding can be `null`: an `Option` of `α` is then boxed. -/
  nullable : Bool := false

namespace DecodeApiJson

open DecodeJson (fail expected describe object fieldPath enumTag tag ctorsOf)

/-- The exact integer a JSON number denotes, if it is one: `4`, `4.0` and
`4e0` are; `4.5` and `1e-400` are not. (A `JsonNumber` is
`mantissa / 10^exponent`, so this is exact at any size.) -/
def integerOf (n : Lean.JsonNumber) : Option Int :=
  if n.mantissa == 0 then some 0
  -- a nonzero multiple of `10^e` has more than `e` digits: decided without
  -- computing `10^e`, which for `0e-30000000000` would not fit in memory
  else if n.exponent ≥ (toString n.mantissa.natAbs).length then none
  else
    let d : Int := 10 ^ n.exponent
    if n.mantissa % d == 0 then some (n.mantissa / d) else none

/-- An integer in `[lo, hi]`, from a JSON number. The message names the type
and the range, not the number: a number's text is not kept by every
language's parser, so no error prints one. -/
def bounded (what : String) (lo hi : Int) (j : Json) (path : String) : Except String Int :=
  match j with
  | .num n => match integerOf n with
    | some v => if lo ≤ v ∧ v ≤ hi then pure v else fail path s!"expected {what}, got a number"
    | none => fail path s!"expected {what}, got a number"
  | _ => expected path what j

def uintApi (bits : Nat) (j : Json) (path : String) : Except String Nat :=
  (bounded s!"a UInt{bits} (an integer from 0 to {2 ^ bits - 1})" 0 (2 ^ bits - 1) j path).map Int.toNat

instance : DecodeApiJson Nat := ⟨fun j p => decodeJson j p, false⟩
instance : DecodeApiJson Int := ⟨fun j p => decodeJson j p, false⟩
instance : DecodeApiJson UInt64 := ⟨fun j p => decodeJson j p, false⟩
instance : DecodeApiJson Int8 := ⟨fun j p => decodeJson j p, false⟩
instance : DecodeApiJson Int16 := ⟨fun j p => decodeJson j p, false⟩
instance : DecodeApiJson Int32 := ⟨fun j p => decodeJson j p, false⟩
instance : DecodeApiJson Int64 := ⟨fun j p => decodeJson j p, false⟩
instance : DecodeApiJson ISize := ⟨fun j p => decodeJson j p, false⟩
instance : DecodeApiJson Float := ⟨fun j p => decodeJson j p, false⟩
instance : DecodeApiJson Bool := ⟨fun j p => decodeJson j p, false⟩
instance : DecodeApiJson String := ⟨fun j p => decodeJson j p, false⟩
instance : DecodeApiJson Char := ⟨fun j p => decodeJson j p, false⟩
instance : DecodeApiJson Unit := ⟨fun j p => decodeJson j p, true⟩
instance : DecodeApiJson UInt8 := ⟨fun j p => (uintApi 8 j p).map UInt8.ofNat, false⟩
instance : DecodeApiJson UInt16 := ⟨fun j p => (uintApi 16 j p).map UInt16.ofNat, false⟩
instance : DecodeApiJson UInt32 := ⟨fun j p => (uintApi 32 j p).map UInt32.ofNat, false⟩

def array [DecodeApiJson α] (j : Json) (path : String) : Except String (Array α) :=
  match j with
  | .arr xs => xs.mapIdxM fun i x => decodeApiJson x s!"{path}[{i}]"
  | _ => expected path "an array" j

instance [DecodeApiJson α] : DecodeApiJson (List α) := ⟨fun j p => (array j p).map Array.toList, false⟩
instance [DecodeApiJson α] : DecodeApiJson (Array α) := ⟨array, false⟩

/-- Field `key` of the object `o` (at `path`), decoded the API way. -/
def field [inst : DecodeApiJson α] (o : Json) (path key : String) : Except String α :=
  match o.getObjVal? key with
  | .ok v => decodeApiJson v (fieldPath path key)
  | .error _ =>
    if inst.nullable then decodeApiJson .null (fieldPath path key)
    else fail path s!"missing field {EncodeJson.str key}"

instance [inst : DecodeApiJson α] : DecodeApiJson (Option α) where
  decodeApiJson j path := match j with
    | .null => pure none
    | _ =>
      if inst.nullable then do
        let o ← object j path "an object {\"some\": ...}"
        match o.getObjVal? "some" with
        | .ok v => some <$> decodeApiJson v (fieldPath path "some")
        | .error _ => fail path "missing field \"some\""
      else some <$> decodeApiJson j path
  nullable := true

instance [DecodeApiJson ε] [DecodeApiJson α] : DecodeApiJson (Except ε α) where
  decodeApiJson j path := do
    let o ← object j path "an object {\"ok\": ...} or {\"error\": ...}"
    -- exactly one of the two (docs/design.md §3.5), as every generated decoder
    match o.getObjVal? "ok", o.getObjVal? "error" with
    | .ok v, .error _ => .ok <$> decodeApiJson v (fieldPath path "ok")
    | .error _, .ok e => .error <$> decodeApiJson e (fieldPath path "error")
    | _, _ => expected path "an object {\"ok\": ...} or {\"error\": ...}" j

instance {α β : Type} [DecodeApiJson α] [DecodeApiJson β] : DecodeApiJson (α × β) where
  decodeApiJson j path := match j with
    | .arr #[a, b] => do pure (← decodeApiJson a s!"{path}[0]", ← decodeApiJson b s!"{path}[1]")
    | _ => expected path "an array of 2 elements" j

instance {κ ν : Type} [BEq κ] [Hashable κ] [DecodeApiJson κ] [DecodeApiJson ν] : DecodeApiJson (Std.HashMap κ ν) where
  decodeApiJson j path := do
    let kvs : Array (κ × ν) ← array j path
    let mut m : Std.HashMap κ ν := {}
    for h : i in [0:kvs.size] do
      let (k, v) := kvs[i]
      if m.contains k then fail s!"{path}[{i}]" "duplicate key"
      m := m.insert k v
    return m

/-- A string-keyed map is an object: each key with its value (the last of a
repeated key, which `parseLast` already kept). -/
instance {ν : Type} [DecodeApiJson ν] : DecodeApiJson (Std.HashMap String ν) where
  decodeApiJson j path := match j with
    | .obj kvs => do
      let mut m : Std.HashMap String ν := {}
      for (k, v) in kvs.toList do
        m := m.insert k (← decodeApiJson v (fieldPath path k))
      return m
    | _ => expected path "an object" j

instance [BEq α] [Hashable α] [DecodeApiJson α] : DecodeApiJson (Std.HashSet α) where
  decodeApiJson j path := do
    let xs : Array α ← array j path
    let mut s : Std.HashSet α := {}
    for h : i in [0:xs.size] do
      if s.contains xs[i] then fail s!"{path}[{i}]" "duplicate element"
      s := s.insert xs[i]
    return s

instance {κ ν : Type} {cmp : κ → κ → Ordering} [DecodeApiJson κ] [DecodeApiJson ν] :
    DecodeApiJson (Std.TreeMap κ ν cmp) where
  decodeApiJson j path := do
    let kvs : Array (κ × ν) ← array j path
    let mut m : Std.TreeMap κ ν cmp := {}
    let mut prev : Option κ := none
    for h : i in [0:kvs.size] do
      let (k, v) := kvs[i]
      if let some p := prev then
        unless cmp p k == .lt do fail s!"{path}[{i}]" "keys must be strictly increasing: this key is not after the one before it"
      prev := some k
      m := m.insert k v
    return m

instance {α : Type} {cmp : α → α → Ordering} [DecodeApiJson α] : DecodeApiJson (Std.TreeSet α cmp) where
  decodeApiJson j path := do
    let xs : Array α ← array j path
    let mut s : Std.TreeSet α cmp := {}
    let mut prev : Option α := none
    for h : i in [0:xs.size] do
      if let some p := prev then
        unless cmp p xs[i] == .lt do fail s!"{path}[{i}]" "keys must be strictly increasing: this key is not after the one before it"
      prev := some xs[i]
      s := s.insert xs[i]
    return s

end DecodeApiJson

export DecodeApiJson (decodeApiJson)

/-- Decode API JSON text (`$` is the whole document; a repeated key takes its
last value). -/
def decodeApiJsonText [DecodeApiJson α] (text : String) : Except String α := do
  let j ← ApiParse.parseLast text |>.mapError (s!"$: not JSON: {·}")
  decodeApiJson j "$"

/-! ## `deriving Leanto.DecodeJson` -/

namespace DecodeJson.Deriving

open Lean Elab Command Term Meta Deriving

/-- The class, method, field function and `letI` instance of the canonical
(`api = false`) or the API decoders. -/
def clsName (api : Bool) : Name := if api then ``DecodeApiJson else ``DecodeJson
def methName (api : Bool) : String := if api then "decodeApiJson" else "decodeJson"
def fieldFn (api : Bool) : Name := if api then ``DecodeApiJson.field else ``DecodeJson.field
def mkInst (api : Bool) (f : Term) : TermElabM Term :=
  if api then `({ decodeApiJson := $f }) else `({ decodeJson := $f })

def mkBody (api : Bool) (indVal : InductiveVal) : TermElabM Term := do
  let isStruct := isStructure (← getEnv) indVal.name
  let typeStr := indVal.name.eraseMacroScopes.getString!
  let mut ctors : Array (Name × Array (Ident × Name)) := #[]
  for ctorName in indVal.ctors do
    let ctorInfo ← getConstInfoCtor ctorName
    let fs ← forallTelescopeReducing ctorInfo.type fun xs _ => do
      let mut fs := #[]
      for i in *...ctorInfo.numFields do
        let x := xs[indVal.numParams + i]!
        let d ← x.fvarId!.getDecl
        if (← isProof x) || (← isType x) then
          throwError "deriving Leanto.DecodeJson: {ctorName} has the field {d.userName}, a proof or a type, which JSON does not carry"
        fs := fs.push (mkIdent (← mkFreshUserName `a), d.userName)
      return fs
    ctors := ctors.push (ctorName, fs)
  let isEnum := !isStruct && indVal.numParams == 0 && ctors.all (·.2.isEmpty)
  let ctorNames := ctors.toList.map (·.1.eraseMacroScopes.getString!)
  let underscores : Array Term ← (List.replicate indVal.numParams 0).toArray.mapM fun _ => `(_)
  -- `do let a ← field o path "k"; …; pure (@C _ a …)`
  let build (ctorName : Name) (fs : Array (Ident × Name)) : TermElabM Term := do
    let args := underscores ++ fs.map (fun (a, _) => (⟨a.raw⟩ : Term))
    let val ← `(@$(mkIdent ctorName):ident $args:term*)
    let mut body ← `(pure $val)
    for (a, n) in fs.reverse do
      body ← `(Bind.bind ($(mkIdent (fieldFn api)) o path $(quote (EncodeJson.Deriving.key n))) fun $a => $body)
    return body
  if isEnum then
    let mut alts := #[]
    for (c, _) in ctors do
      alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | $(quote c.eraseMacroScopes.getString!) => pure $(mkIdent c):ident))
    `(Bind.bind (Leanto.DecodeJson.enumTag j path $(quote typeStr) $(quote ctorNames)) fun t =>
        match t with
        $alts:matchAlt*
        | _ => Leanto.DecodeJson.fail path "unreachable")
  else if isStruct then
    let (c, fs) := ctors[0]!
    let body ← build c fs
    `(Bind.bind (Leanto.DecodeJson.object j path $(quote s!"{Leanto.withArticle typeStr} (an object)")) fun o => $body)
  else
    let mut alts := #[]
    for (c, fs) in ctors do
      alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | $(quote c.eraseMacroScopes.getString!) => $(← build c fs)))
    `(Bind.bind (Leanto.DecodeJson.object j path $(quote s!"{Leanto.withArticle typeStr} (an object with a \"tag\")")) fun o =>
        Bind.bind (Leanto.DecodeJson.tag o path $(quote typeStr) $(quote ctorNames)) fun t =>
        match t with
        $alts:matchAlt*
        | _ => Leanto.DecodeJson.fail path "unreachable")

open TSyntax.Compat in
def mkAuxFunctions (api : Bool) (declName : Name) : TermElabM (Array Command) := do
  let ctx ← mkContext (clsName api) (methName api) declName
  let recursive := ctx.usePartial || ctx.typeInfos.size > 1 || ctx.typeInfos.any (fun iv => iv.isRec || iv.isNested)
  let mut fns := #[]
  let mut insts := #[]
  for i in *...ctx.typeInfos.size do
    let indVal := ctx.typeInfos[i]!
    let auxFun := mkIdent ctx.auxFunNames[i]!
    let argNames ← mkInductArgNames indVal
    let binders := (← mkImplicitBinders argNames) ++ (← mkInstImplicitBinders (clsName api) indVal argNames)
    let indType ← mkInductiveApp indVal argNames
    let mut body ← mkBody api indVal
    -- the block's own decoders as local instances (a nested type's
    -- `List T` needs `DecodeJson T` while `T`'s is being defined)
    for (iv, f) in ctx.typeInfos.zip ctx.auxFunNames do
      if recursive && iv.numParams == 0 then
        body ← `(letI _localinst : $(mkIdent (clsName api)) $(mkIdent iv.name) := $(← mkInst api (mkIdent f)); $body)
    fns := fns.push (← if recursive then
        `(partial def $auxFun:ident $binders:bracketedBinder* (j : Lean.Json) (path : String) : Except String $indType := $body:term)
      else `(def $auxFun:ident $binders:bracketedBinder* (j : Lean.Json) (path : String) : Except String $indType := $body:term))
    let instName := if i == 0 then ctx.instName else
      Name.mkSimple s!"instDecode{if api then "Api" else ""}Json{indVal.name.eraseMacroScopes.getString!}"
    insts := insts.push (← `(instance $(mkIdent instName):ident $binders:implicitBinder* :
      $(mkIdent (clsName api)) $indType := $(← mkInst api auxFun)))
  let group ← if fns.size == 1 then pure fns[0]! else `(mutual $fns:command* end)
  return #[group] ++ insts

def handler (api : Bool) (declNames : Array Name) : CommandElabM Bool := do
  if declNames.size > 0 && (← declNames.allM isInductive) then
    let mut done : NameSet := {}
    for n in declNames do
      if done.contains n then continue
      let all ← liftTermElabM do
        let some (.inductInfo iv) := (← getEnv).find? n | return [n]
        return iv.all
      done := all.foldl (·.insert ·) done
      for cmd in ← liftTermElabM (mkAuxFunctions api n) do elabCommand cmd
    return true
  return false

initialize registerDerivingHandler ``DecodeJson (handler false)
initialize registerDerivingHandler ``DecodeApiJson (handler true)

end DecodeJson.Deriving

end Leanto
