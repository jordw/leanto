import Leanto.Json
import Fixtures.Fuzz

/-!
# The fuzzer's generator (tests/fuzz/README.md)

`lean --run tests/fuzz/Gen.lean --seed N --count N [--max-size S] [--kinds a,b]`
writes `count` random cases, one JSON object per line:

    {"id": "<kind>:<case seed>:<size>", "probe": "<probe>", "input": "<JSON text>",
     "expect": "ok" | "reject" | "lenient", "out": "<JSON text>", "note": "…"}

`input` is the probe's input as JSON text; `out` is Lean's own output for it
(`Fixtures.Fuzz.<probe>` evaluated here, encoded by `Leanto.EncodeJson`), so
no expected value is written by hand. `expect` is `ok` when the input
decodes, `reject` when Lean's reference decoder rejects it (malformed JSON,
the `bad` kind), and `lenient` when Lean accepts it but a `DecodeError` is
also acceptable (nesting deeper than a parser may allow). Every case is a
function of its id alone: `--case <id>[,<id>…]` writes just those, which is
how `bin/fuzz` shrinks a failing case (the same kind and case seed at
smaller sizes) and replays one.
-/

open Lean Leanto Fixtures.Fuzz

deriving instance EncodeJson for Ordering
deriving instance Inhabited for Tree, Shape, Color, Key, MapOp
deriving instance EncodeJson for NatOut, IntOut, U8Out, U16Out, U32Out, U64Out, UOut, OptOut, CharOut,
  StrOut, ListOut, Key, MapOut, Mach, Shape, Color, Tree, Rec, TreeIn, Text, TreeStats
deriving instance EncodeJson for NatIn, IntIn, UIn, SIn, S8Out, S16Out, S32Out, S64Out, SOut, OptIn, CharIn, StrIn, OpIn, ListIn, MapOp, MapIn, AliasIn
deriving instance Inhabited for FloatIn
deriving instance EncodeJson for FloatIn, FloatOut

/-! ## Random numbers: splitmix64 -/

abbrev G := StateM UInt64

def mix (z : UInt64) : UInt64 :=
  let z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  z ^^^ (z >>> 31)

def next : G UInt64 := do
  let s := (← get) + 0x9E3779B97F4A7C15
  set s
  pure (mix s)

/-- Uniform below `n` (0 when `n = 0`). -/
def below (n : Nat) : G Nat := do
  if n == 0 then return 0
  let mut acc := 0
  let mut range := 1
  while range < n * 1024 do
    acc := acc * 2 ^ 64 + (← next).toNat
    range := range * 2 ^ 64
  return acc % n

def chance (pct : Nat) : G Bool := return (← below 100) < pct

def pick [Inhabited α] (xs : List α) : G α := return xs[← below xs.length]!

/-- A random number of `k` bits at most. -/
def bits (k : Nat) : G Nat := return (← below (2 ^ k))

def listOf (n : Nat) (g : G α) : G (List α) := do
  let mut out := []
  for _ in [0:n] do out := (← g) :: out
  return out

def shuffle (xs : Array α) : G (Array α) := do
  let mut a := xs
  for i in [0:a.size] do
    let j := i + (← below (a.size - i))
    if h : i < a.size then if h' : j < a.size then a := a.swap i j
  return a

/-! ## Values, biased to the edges -/

def edgeExps : List Nat := [0, 1, 2, 7, 8, 15, 16, 31, 32, 52, 53, 54, 62, 63, 64, 65, 127, 128, 129]

def genNat (size : Nat) : G Nat := do
  match ← below 6 with
  | 0 => below (size + 3)
  | 1 | 2 =>
    let e ← pick edgeExps
    let d ← below 5
    return 2 ^ e + d - 2
  | 3 => bits (← below (size * 4 + 8))
  | 4 => return 10 ^ (← below 40) + (← pick [0, 1, 9, 10])
  | _ => pick [0, 1, 2, 3, 10, 255, 256, 65535, 65536]

def genInt (size : Nat) : G Int := do
  let n ← genNat size
  if ← chance 50 then return -(n : Int) else return n

def genUN (w : Nat) : G Nat := do
  match ← below 4 with
  | 0 => pick [0, 1, 2, 3, 2 ^ w - 1, 2 ^ w - 2, 2 ^ (w - 1), 2 ^ (w - 1) - 1, 2 ^ (w - 1) + 1, w, w - 1, w + 1]
  | 1 => below (2 * w + 3)
  | _ => bits w

/-- Code points of every UTF-8 length; never a surrogate, never `|` (the
separator `Fixtures.Strs`/`StrPos`/`Cases` split their argument on). -/
def genCharNat : G Nat := do
  let n ← match ← below 10 with
    | 0 => pick [0, 1, 9, 10, 13, 31, 32, 34, 39, 47, 92, 127, 128, 159, 160]
    | 1 | 2 | 3 => pure (32 + (← below 95))
    | 4 => pure (0xA0 + (← below 0x700))
    | 5 => pick [0x301, 0x7FF, 0x800, 0xD7FF, 0xE000, 0xFEFF, 0xFFFD, 0xFFFE, 0xFFFF, 0x2028, 0x2029, 0x130, 0x131, 0xDF, 0x1E9E]
    | 6 => pure (0x800 + (← below (0xD800 - 0x800)))
    | 7 => pick [0x10000, 0x1D11E, 0x1F44D, 0x1F600, 0x1F1EB, 0x10FFFF, 0x1D538, 0x20000]
    | 8 => pure (0x10000 + (← below 0x100000))
    | _ => pick [97, 98, 0xE9, 0x20AC, 0x1F600, 44, 32, 48]
  return if n == 124 || (0xD800 ≤ n && n < 0xE000) then 120 else n

def genChar : G Char := return Char.ofNat (← genCharNat)

/-- Pieces that make finds and splits meet: ASCII, a combining mark, 2-, 3-
and 4-byte characters, separators and digits. -/
def atoms : List String := ["a", "b", "ab", "é", "e\u0301", "€", "𝄞", "😀", " ", ",", "0", "1", "-", "\n", "A", "ß"]

def genStr (size : Nat) : G String := do
  let n ← below (size / 2 + 3)
  if ← chance 50 then
    return String.join (← listOf n (pick atoms))
  else
    return String.ofList (← listOf n genChar)

/-- A pattern: often a piece of `s`. -/
def genPat (size : Nat) (s : String) : G String := do
  match ← below 4 with
  | 0 =>
    let cs := s.toList
    let i ← below (cs.length + 1)
    let k ← below 4
    return String.ofList ((cs.drop i).take k)
  | 1 => pick atoms
  | 2 => return ""
  | _ => genStr (size / 3)

/-- An index around the ends of a collection of length `len`. -/
def genIdx (len : Nat) : G Nat := do
  match ← below 6 with
  | 0 => return 0
  | 1 => return len - 1
  | 2 => return len
  | 3 => return len + 1
  | 4 => pick [2 ^ 31, 2 ^ 32, 2 ^ 53, 2 ^ 63, 2 ^ 64, 2 ^ 64 + 1]
  | _ => below (len + 3)

partial def genTree (size : Nat) : G Tree := do
  if size == 0 || (← chance 25) then return .leaf
  let l ← genTree (size / 2)
  let r ← genTree (size / 2)
  return .node l (← genInt 4) r

partial def genShape (size : Nat) : G Shape := do
  match ← below 4 with
  | 0 => return .circle (← genNat size)
  | 1 => return .rect (← genNat size) (← genInt size)
  | 2 =>
    let inner ← if size == 0 || (← chance 50) then pure none else some <$> genShape (size / 2)
    return .named (← genStr size) inner
  | _ => return .dot

def genMap (size : Nat) : G (Std.HashMap String Nat) := do
  let ks ← listOf (← below (size / 2 + 2)) (genStr 4)
  let mut m := {}
  for k in ks do m := m.insert k (← genNat size)
  return m

def genRec (size : Nat) : G Rec := do
  return {
    n := (← genNat size), i := (← genInt size), u8 := (← genUN 8).toUInt8, u16 := (← genUN 16).toUInt16,
    u32 := (← genUN 32).toUInt32, u64 := (← genUN 64).toUInt64, b := (← chance 50), s := (← genStr size),
    c := (← genChar), u := (),
    on := (← (do if ← chance 30 then return none else return some (← genNat size))),
    oon := (← (do match ← below 3 with | 0 => return none | 1 => return some none | _ => return some (some (← genNat size)))),
    ou := (← (do if ← chance 50 then return none else return some ())),
    e := (← (do if ← chance 50 then return .ok (← genNat size) else return .error (← genStr size))),
    l := (← listOf (← below (size / 2 + 1)) (genInt size)),
    a := (← listOf (← below (size / 3 + 1)) (genStr 4)).toArray,
    p := (← genNat size, ← genStr 4, ← chance 50),
    m := (← genMap size),
    hs := Std.HashSet.ofList (← listOf (← below (size / 2 + 1)) (genNat size)),
    shape := (← genShape size), color := (← pick [.red, .green, .blue]), tree := (← genTree (size / 3)),
    tag := (← genStr 4)}

/-! ## Lean's reference decoder (docs/design.md §3.5)

Malformed input is judged by `Lean.Json.parse` (which rejects duplicate
object keys and accepts what RFC 8259 accepts) followed by the rules of
§3.5: numbers as canonical decimal strings, `UIntN` below `2^N`, a `Char`
one code point, `Option` boxed as `{"some": …}` when its inner type can be
`null`, maps and sets without duplicates, fields required, unknown fields
ignored. A lone surrogate escape (which `Lean.Json.parse` turns into
U+FFFD) is checked on the text itself. -/

class RefDec (α : Type) where
  dec : Json → Except String α
  nullable : Bool := false

open RefDec

def isCanon (s : String) : Bool :=
  !s.isEmpty && s.all Char.isDigit && (s == "0" || !s.startsWith "0")

instance : RefDec Nat := ⟨fun
  | .str s => if isCanon s then pure s.toNat! else throw s!"not a Nat: {s}"
  | _ => throw "expected a Nat string", false⟩

instance : RefDec Int := ⟨fun
  | .str s =>
    if s.startsWith "-" then
      let t := (s.drop 1).copy
      if isCanon t && t != "0" then pure (-(t.toNat! : Int)) else throw s!"not an Int: {s}"
    else if isCanon s then pure (s.toNat! : Int) else throw s!"not an Int: {s}"
  | _ => throw "expected an Int string", false⟩

def decU (w : Nat) (j : Json) : Except String Nat := do
  let n ← (dec j : Except String Nat)
  if n < 2 ^ w then pure n else throw s!"UInt{w} out of range"

instance : RefDec UInt8 := ⟨fun j => (decU 8 j).map Nat.toUInt8, false⟩
instance : RefDec UInt16 := ⟨fun j => (decU 16 j).map Nat.toUInt16, false⟩
instance : RefDec UInt32 := ⟨fun j => (decU 32 j).map Nat.toUInt32, false⟩
instance : RefDec UInt64 := ⟨fun j => (decU 64 j).map Nat.toUInt64, false⟩
instance : RefDec Bool := ⟨fun | .bool b => pure b | _ => throw "expected a boolean", false⟩
instance : RefDec String := ⟨fun | .str s => pure s | _ => throw "expected a string", false⟩
instance : RefDec Char := ⟨fun
  | .str s => match s.toList with | [c] => pure c | _ => throw "expected one character"
  | _ => throw "expected a string", false⟩
instance : RefDec Unit := ⟨fun | .null => pure () | _ => throw "expected null", true⟩

instance [inst : RefDec α] : RefDec (Option α) where
  dec
    | .null => pure none
    | j =>
      if inst.nullable then
        match j.getObjVal? "some" with
        | .ok v => some <$> dec v
        | .error _ => throw "expected {\"some\": …}"
      else some <$> dec j
  nullable := true

instance [RefDec ε] [RefDec α] : RefDec (Except ε α) := ⟨fun j =>
  match j.getObjVal? "ok", j.getObjVal? "error" with
  | .ok v, .error _ => .ok <$> dec v
  | .error _, .ok v => .error <$> dec v
  | _, _ => throw "expected exactly one of ok/error", false⟩

instance [RefDec α] : RefDec (List α) := ⟨fun
  | .arr xs => xs.toList.mapM dec
  | _ => throw "expected an array", false⟩

instance [RefDec α] : RefDec (Array α) := ⟨fun
  | .arr xs => xs.mapM dec
  | _ => throw "expected an array", false⟩

instance [RefDec α] [RefDec β] : RefDec (α × β) := ⟨fun
  | .arr #[a, b] => return (← dec a, ← dec b)
  | _ => throw "expected a pair", false⟩

instance : RefDec (Std.HashMap String Nat) := ⟨fun j => do
  let ps : List (String × Nat) ← dec j
  let m := Std.HashMap.ofList ps
  if m.size != ps.length then throw "duplicate key" else pure m, false⟩

instance : RefDec (Std.HashSet Nat) := ⟨fun j => do
  let xs : List Nat ← dec j
  let s := Std.HashSet.ofList xs
  if s.size != xs.length then throw "duplicate element" else pure s, false⟩

def field [RefDec α] (j : Json) (k : String) : Except String α := do
  match j with
  | .obj _ => dec (← j.getObjVal? k)
  | _ => throw "expected an object"

instance : RefDec Color := ⟨fun
  | .str "red" => pure .red | .str "green" => pure .green | .str "blue" => pure .blue
  | _ => throw "expected a Color", false⟩

partial def decShape (j : Json) : Except String Shape := do
  let tag : String ← field j "tag"
  match tag with
  | "circle" => return .circle (← field j "r")
  | "rect" => return .rect (← field j "w") (← field j "h")
  | "named" =>
    let inner ← match ← j.getObjVal? "inner" with
      | .null => pure none
      | v => some <$> decShape v
    return .named (← field j "tag_") inner
  | "dot" => return .dot
  | _ => throw "unknown Shape tag"

instance : RefDec Shape := ⟨decShape, false⟩

partial def decTree (j : Json) : Except String Tree := do
  let tag : String ← field j "tag"
  match tag with
  | "leaf" => return .leaf
  | "node" => return .node (← decTree (← j.getObjVal? "l")) (← field j "v") (← decTree (← j.getObjVal? "r"))
  | _ => throw "unknown Tree tag"

instance : RefDec Tree := ⟨decTree, false⟩

instance : RefDec Rec := ⟨fun j => do
  let n_ ← field j "n"
  let i_ ← field j "i"
  let u8_ ← field j "u8"
  let u16_ ← field j "u16"
  let u32_ ← field j "u32"
  let u64_ ← field j "u64"
  let b_ ← field j "b"
  let s_ ← field j "s"
  let c_ ← field j "c"
  let u_ ← field j "u"
  let on_ ← field j "on"
  let oon_ ← field j "oon"
  let ou_ ← field j "ou"
  let e_ ← field j "e"
  let l_ ← field j "l"
  let a_ ← field j "a"
  let p_ ← field j "p"
  let m_ ← field j "m"
  let hs_ ← field j "hs"
  let shape_ ← field j "shape"
  let color_ ← field j "color"
  let tree_ ← field j "tree"
  let tag_ ← field j "tag_"
  return { n := n_, i := i_, u8 := u8_, u16 := u16_, u32 := u32_, u64 := u64_, b := b_, s := s_, c := c_, u := u_, on := on_, oon := oon_, ou := ou_, e := e_, l := l_, a := a_, p := p_, m := m_, hs := hs_, shape := shape_, color := color_, tree := tree_, tag := tag_ }, false⟩

instance : RefDec TreeIn := ⟨fun j => return { t := (← field j "t")}, false⟩

def hexVal (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - 48)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55)
  else none

/-- Whether the text has a `\u` escape of a surrogate that is not half of a
pair (a high one followed at once by a low one). -/
def loneSurrogate (text : String) : Bool := Id.run do
  let cs := text.toList.toArray
  let mut i := 0
  let mut pendingHigh := false
  let mut lone := false
  let mut inStr := false
  while i < cs.size do
    let c := cs[i]!
    if !inStr then
      if c == '"' then inStr := true
      i := i + 1
    else if c == '"' then
      if pendingHigh then lone := true
      pendingHigh := false; inStr := false; i := i + 1
    else if c == '\\' && i + 1 < cs.size then
      if cs[i + 1]! == 'u' && i + 5 < cs.size then
        let hs := [cs[i + 2]!, cs[i + 3]!, cs[i + 4]!, cs[i + 5]!].map hexVal
        let v := hs.foldl (fun acc h => acc * 16 + h.getD 0) 0
        if 0xD800 ≤ v && v < 0xDC00 then
          if pendingHigh then lone := true
          pendingHigh := true
        else if 0xDC00 ≤ v && v < 0xE000 then
          if !pendingHigh then lone := true
          pendingHigh := false
        else
          if pendingHigh then lone := true
          pendingHigh := false
        i := i + 6
      else
        if pendingHigh then lone := true
        pendingHigh := false; i := i + 2
    else
      if pendingHigh then lone := true
      pendingHigh := false; i := i + 1
  return lone

/-- Lean's verdict on `text` as a `α`: its re-encoding, or `none`. -/
def refDecode [RefDec α] [EncodeJson α] (text : String) : Option String :=
  if loneSurrogate text then none else
  match Json.parse text with
  | .ok j => match (dec j : Except String α) with
    | .ok v => some (encodeJson v)
    | .error _ => none
  | .error _ => none

/-! ## Malformed JSON: a JSON tree we can print any way -/

inductive J where
  | lit (text : String)
  | str (s : String)
  | arr (xs : List J)
  | obj (kvs : List (String × J))
  deriving Inhabited

partial def J.ofJson : Json → J
  | .null => .lit "null"
  | .bool b => .lit (toString b)
  | .num n => .lit n.toString
  | .str s => .str s
  | .arr xs => .arr (xs.toList.map J.ofJson)
  | .obj kvs => .obj (kvs.toList.map fun (k, v) => (k, J.ofJson v))

def wsChars : List String := [" ", "\t", "\n", "\r", "  "]

/-- Prints `j`; with `ws`, random JSON whitespace between tokens. -/
partial def J.render (ws : Bool) : J → G String
  | .lit t => return t
  | .str s => return EncodeJson.str s
  | .arr xs => do
    let parts ← xs.mapM (J.render ws)
    let sep ← if ws then pure s!"{← pick wsChars}," else pure ","
    return "[" ++ sep.intercalate parts ++ "]"
  | .obj kvs => do
    let parts ← kvs.mapM fun (k, v) => do
      let sp ← if ws then pick wsChars else pure ""
      return EncodeJson.str k ++ sp ++ ":" ++ sp ++ (← J.render ws v)
    let sep ← if ws then pure s!",{← pick wsChars}" else pure ","
    let pre ← if ws then pick wsChars else pure ""
    return "{" ++ pre ++ sep.intercalate parts ++ "}"

/-- Rewrites one node chosen at random (each node has a chance `1/n` where
`n` is the number of nodes), or the root. -/
partial def J.size : J → Nat
  | .arr xs => 1 + (xs.map J.size).sum
  | .obj kvs => 1 + (kvs.map (·.2.size)).sum
  | _ => 1

/-- Applies `f` to the `k`-th node in preorder. -/
partial def J.atNode (k : Nat) (f : J → G J) : J → G J
  | j => do
    if k == 0 then return ← f j
    match j with
    | .arr xs =>
      let mut i := k - 1
      let mut out := #[]
      for x in xs do
        if i < x.size && i != 0xFFFFFFFFFFFF then
          out := out.push (← J.atNode i f x); i := 0xFFFFFFFFFFFF
        else
          if i != 0xFFFFFFFFFFFF then i := i - x.size
          out := out.push x
      return .arr out.toList
    | .obj kvs =>
      let mut i := k - 1
      let mut out := #[]
      for (key, x) in kvs do
        if i < x.size && i != 0xFFFFFFFFFFFF then
          out := out.push (key, ← J.atNode i f x); i := 0xFFFFFFFFFFFF
        else
          if i != 0xFFFFFFFFFFFF then i := i - x.size
          out := out.push (key, x)
      return .obj out.toList
    | _ => return j

def J.isObj : J → Bool | .obj _ => true | _ => false
def J.isDigits : J → Bool | .str s => isCanon s || (s.startsWith "-" && isCanon (s.drop 1).copy) | _ => false

/-- The preorder indexes of the nodes satisfying `p`. -/
partial def J.indexes (p : J → Bool) (j : J) : List Nat :=
  let rec go (j : J) (base : Nat) : List Nat :=
    let here := if p j then [base] else []
    match j with
    | .arr xs => here ++ (xs.foldl (fun (acc, b) x => (acc ++ go x b, b + x.size)) ([], base + 1)).1
    | .obj kvs => here ++ (kvs.foldl (fun (acc, b) (_, x) => (acc ++ go x b, b + x.size)) ([], base + 1)).1
    | _ => here
  go j 0

def nest (d : Nat) (open_ close : String) (inner : String) : String :=
  String.join (List.replicate d open_) ++ inner ++ String.join (List.replicate d close)

/-- Junk for an unknown field: big and odd numbers, deep nesting, odd strings. -/
def genJunk (size : Nat) : G (String × Bool) := do
  -- (text, whether a DecodeError is also acceptable)
  match ← below 8 with
  | 0 => return (← pick ["1e400", "-1e400", "1E-400", "-0", "0.1e+5", "123456789012345678901234567890",
      "-123456789012345678901234567890.5e-3", "1.7976931348623157e309", "4.9e-325", "0", "true", "null", "\"\""], false)
  | 1 => let d ← below (size * 40 + 10); return (nest d "[" "]" "", d > 500)
  | 2 => let d ← below (size * 40 + 10); return (nest d "{\"a\":" "}" "1", d > 500)
  | 3 => return (← pick ["\"\\ud800\"", "\"\\udfff\"", "\"\\ud83d\"", "\"x\\udc00y\"", "\"\\ud800\\ud800\""], true)
  | 4 => return (← pick ["\"\\u0000\"", "\"\\ud83d\\udc4d\"", "\"\\/\\b\\f\\n\\r\\t\"", "\"\u2028\"", "\"" ++ (Char.ofNat 0x10FFFF).toString ++ "\""], false)
  | 5 => let d ← below (size * 2000 + 10); return (nest d "[" "]" "", true)
  | 6 => return ("[" ++ ",".intercalate (List.replicate (← below (size * 100 + 1)) "{}") ++ "]", false)
  | _ => return ("{\"some\":null,\"ok\":\"1\",\"tag\":\"x\"}", false)

/-- A replacement for a string of digits: other spellings of numbers, and
values beyond each width. -/
def badNums : List String := ["007", "-0", "+5", "1.0", "1e3", " 5", "5 ", "", "-", "0x10", "١", "00",
  "256", "255", "65536", "65535", "4294967296", "4294967295", "18446744073709551616", "18446744073709551615",
  "-1", "-18446744073709551616", "99999999999999999999999999999999999999", "9007199254740993", "-9007199254740993"]

def badStrs : List String := ["\"\\ud800\"", "\"a\\udc00\"", "\"\\ud83d\\u0041\"", "\"\\x41\"", "\"\t\"", "\"\u0001\"",
  "\"\\u00e9\"", "\"\\ud83d\\ude00\"", "\"\\uD83D\\uDE00\"", "\"\\/\"", "\"ab\"", "\"\"", "\"\\u0000\"", "\"\\U0041\"",
  "\"\\u12\"", "'a'"]

/-- The ways to break (or merely respell) a JSON text. -/
def mutate (size : Nat) (j : J) : G (String × String × Bool) := do
  -- (text, note, lenient)
  let n := j.size
  match ← below 17 with
  | 0 => return (← j.render false, "valid", false)
  | 1 => return (← j.render true, "whitespace", false)
  | 2 =>
    let objs := j.indexes J.isObj
    let k ← pick objs
    let (junk, len) ← genJunk size
    let j' ← j.atNode k fun
      | .obj kvs => return .obj (kvs ++ [("zz", .lit junk)])
      | x => return x
    return (← j'.render false, "extra field", len)
  | 3 =>
    let objs := j.indexes J.isObj
    let j' ← j.atNode (← pick objs) fun
      | .obj kvs => do
        let i ← below kvs.length
        let (k, v) := kvs[i]!
        let v' ← if ← chance 50 then pure v else pure (.lit "null")
        return .obj (kvs ++ [(k, v')])
      | x => return x
    return (← j'.render false, "duplicate key", false)
  | 4 =>
    let ds := j.indexes J.isDigits
    if ds.isEmpty then return (← j.render false, "valid", false)
    let j' ← j.atNode (← pick ds) fun
      | .str s => return .lit s
      | x => return x
    return (← j'.render false, "number for string", false)
  | 5 =>
    let ds := j.indexes J.isDigits
    if ds.isEmpty then return (← j.render false, "valid", false)
    let b ← pick badNums
    let j' ← j.atNode (← pick ds) fun _ => return .str b
    return (← j'.render false, s!"number spelled {b}", false)
  | 6 =>
    let objs := j.indexes J.isObj
    let j' ← j.atNode (← pick objs) fun
      | .obj kvs => do
        let i ← below kvs.length
        return .obj (kvs.eraseIdx i)
      | x => return x
    return (← j'.render false, "missing field", false)
  | 7 =>
    let lit ← pick ["null", "true", "0", "\"x\"", "[]", "{}", "\"0\"", "[null]", "{\"some\":null}"]
    let j' ← j.atNode (← below n) fun _ => return .lit lit
    return (← j'.render false, s!"node replaced by {lit}", false)
  | 8 =>
    let strs := j.indexes fun | .str _ => true | _ => false
    if strs.isEmpty then return (← j.render false, "valid", false)
    let b ← pick badStrs
    let j' ← j.atNode (← pick strs) fun _ => return .lit b
    return (← j'.render false, s!"string spelled {b}", false)
  | 9 =>
    let t ← j.render false
    let k ← below t.length
    return ((t.take k).copy, "truncated", false)
  | 10 =>
    let t ← j.render false
    let g ← pick [" x", ",", "]", "}", "{}", "\u0000", " // c", "\n", "  ", "\u00a0", "\u000c", "\u2028", "null"]
    return (if ← chance 70 then t ++ g else g ++ t, s!"garbage {g.quote}", false)
  | 11 =>
    let objs := j.indexes J.isObj
    let j' ← j.atNode (← pick objs) fun
      | .obj kvs => return .obj (← shuffle kvs.toArray).toList
      | x => return x
    return (← j'.render false, "fields reordered", false)
  | 12 =>
    -- the fields of `Rec` whose encodings have special forms
    let (key, lit) ← pick [("oon", "{\"some\":null}"), ("oon", "{\"some\":\"5\"}"), ("oon", "\"5\""), ("oon", "null"),
      ("oon", "{\"some\":\"5\",\"x\":1}"), ("oon", "{}"), ("oon", "{\"some\":{\"some\":\"5\"}}"),
      ("ou", "{\"some\":null}"), ("ou", "null"), ("ou", "{}"), ("ou", "{\"some\":1}"), ("u", "0"), ("u", "{}"),
      ("e", "{\"ok\":\"1\"}"), ("e", "{\"error\":\"x\"}"), ("e", "{\"ok\":\"1\",\"error\":\"x\"}"), ("e", "{}"),
      ("e", "{\"Ok\":\"1\"}"), ("p", "[\"1\",[\"a\",true],3]"), ("p", "[\"1\",\"a\",true]"), ("p", "[\"1\",[\"a\"]]"),
      ("p", "[\"1\",[\"a\",true,false]]"), ("m", "[[\"a\",\"1\"],[\"a\",\"2\"]]"), ("m", "[[\"b\",\"1\"],[\"a\",\"2\"]]"),
      ("m", "[[\"a\",\"1\",\"2\"]]"), ("m", "{\"a\":\"1\"}"), ("hs", "[\"1\",\"1\"]"), ("hs", "[\"2\",\"1\"]"),
      ("c", "\"\""), ("c", "\"ab\""), ("c", "\"\\ud83d\\ude00\""), ("c", "\"e\u0301\""), ("c", "\"\\u0000\""),
      ("color", "\"Red\""), ("color", "\"red \""), ("color", "{\"tag\":\"red\"}"), ("shape", "{\"tag\":\"dot\"}"),
      ("shape", "\"dot\""), ("shape", "{\"tag\":\"circle\"}"), ("shape", "{\"tag\":\"named\",\"tag_\":\"x\",\"inner\":null}"),
      ("shape", "{\"tag\":\"named\",\"tag_\":\"x\"}"), ("shape", "{\"tag\":\"named\",\"tag\":\"x\",\"inner\":null}"),
      ("shape", "{\"tag\":\"named\",\"tag_\":\"x\",\"inner\":{\"tag\":\"named\",\"tag_\":\"y\",\"inner\":{\"tag\":\"dot\"}}}"),
      ("tree", "{\"tag\":\"leaf\",\"l\":1}"), ("tree", "\"leaf\""), ("tree", "{\"tag\":\"node\",\"l\":{\"tag\":\"leaf\"},\"v\":\"-0\",\"r\":{\"tag\":\"leaf\"}}"),
      ("tag", "\"t\""), ("b", "\"true\""), ("b", "1"), ("l", "[\"1\",]"), ("l", "[,\"1\"]"), ("a", "[\"x\" \"y\"]")]
    let j' := match j with
      | .obj kvs => J.obj (kvs.map fun (k, v) => if k == key then (k, .lit lit) else (k, v))
      | x => x
    return (← j'.render false, s!"{key} := {lit}", false)
  | 13 =>
    let tag_ := if ← chance 50 then "tag" else "tag_"
    let j' := match j with
      | .obj kvs => J.obj (kvs.filter (fun (kv : String × J) => kv.1 != "tag_") ++ [(tag_, J.str "t")])
      | x => x
    return (← j'.render false, s!"field tag_ written {tag_}", false)
  | 14 =>
    -- every string re-spelled with \u escapes (surrogate pairs for astral characters)
    let t ← j.render false
    let esc := String.join (t.toList.map fun c =>
      if c.toNat < 128 then c.toString
      else if c.toNat < 0x10000 then "\\u" ++ EncodeJson.hex4 c.toNat
      else
        let v := c.toNat - 0x10000
        "\\u" ++ EncodeJson.hex4 (0xD800 + v / 1024) ++ "\\u" ++ EncodeJson.hex4 (0xDC00 + v % 1024))
    return (esc, "escaped", false)
  | 15 =>
    let t ← j.render false
    return (t.replace "\"" "'", "single quotes", false)
  | _ =>
    let t ← j.render false
    let k ← below (t.length + 1)
    let c ← pick ["[", "{", "\"", ":", ",", "\\", "}", "]"]
    return ((t.take k).copy ++ c ++ (t.drop k).copy, s!"inserted {c}", false)

/-! ## Cases -/

structure Case where
  probe : String
  input : String
  expect : String
  out : String
  note : String := ""

def okCase [EncodeJson α] [EncodeJson β] (probe : String) (x : α) (f : α → β) (note := "") : Case :=
  { probe, input := encodeJson x, expect := "ok", out := encodeJson (f x), note }

def strsOps : List String := ["take", "drop", "takeEnd", "dropEnd", "takeWhile", "dropWhile", "takeEndWhile",
  "dropEndWhile", "dropPrefix?", "dropSuffix?", "dropPrefix", "dropSuffix", "startsWith", "endsWith", "isPrefixOf",
  "contains", "any", "all", "replace", "trim", "slices", "lists", "helpers"]

def posOps : List String := ["raw", "extract", "getBang", "arith", "walk", "pos", "posOps", "bangs", "find?", "find",
  "revFind?", "posFind", "fields", "split", "splitInclusive", "splitArray", "slice", "substring"]

def aliasOps : List String := ["after", "branches", "inList", "closure", "snapshots", "field", "nested", "set", "union"]

/-- A numeric-looking string for `toNat?`, `toInt?` and `Nat53`/`Int53`. -/
def genNumStr (size : Nat) : G String := do
  match ← below 3 with
  | 0 => return toString (← genInt size)
  | 1 => return String.join (← listOf (← below 6) (pick ["0", "1", "9", "_", "-", "+", " ", "١", "e", "."]))
  | _ => return toString (← genNat size)

/-- A random `Float` as its raw IEEE-754 bits: every bit pattern, so `±Inf`,
every NaN payload, `±0`, subnormals and ties are always represented. The
probe (`floatProbe`) builds the `Float`s with `Float.ofBits`, and Lean
canonicalises a NaN payload at once — so the recorded inputs and expected
outputs exercise the exact raw bits the generated code must reproduce (a
non-canonical NaN input, and `toBits` of it, are the differential test
item 1). -/
def genFloat (_size : Nat) : G UInt64 := do
  return UInt64.ofNat (← genUN 64)

def kinds : List String := ["nat", "int", "uint", "sint", "float", "opt", "char", "str", "strs", "pos", "cases", "list", "map",
  "alias", "rec", "tree", "bad", "deep"]

def genCase (kind : String) (size : Nat) : G Case := do
  match kind with
  | "nat" => return okCase "natProbe" ({ a := (← genNat size), b := (← genNat size), k := (← genNat size)} : NatIn) natProbe
  | "int" => return okCase "intProbe" ({ a := (← genInt size), b := (← genInt size), k := (← genNat size)} : IntIn) intProbe
  | "float" =>
    return okCase "floatProbe" ({ a := (← genFloat size), b := (← genFloat size) } : FloatIn) floatProbe
  | "uint" =>
    let a8 ← genUN 8; let b8 ← genUN 8; let a16 ← genUN 16; let b16 ← genUN 16
    let a32 ← genUN 32; let b32 ← genUN 32; let a64 ← genUN 64; let b64 ← genUN 64
    let x : UIn := { a8 := a8.toUInt8, b8 := b8.toUInt8, a16 := a16.toUInt16, b16 := b16.toUInt16, a32 := a32.toUInt32, b32 := b32.toUInt32, a64 := a64.toUInt64, b64 := b64.toUInt64, n := (← genNat size) }
    return okCase "uintProbe" x uintProbe
  | "sint" =>
    -- signed fixed-width: random values, seeded to the edges (0, ±1, the
    -- boundaries `min`/`max`, `min` div/mod `-1`)
    let genSN (w : Nat) : G Nat := do
      match ← below 3 with
      | 0 => pick [0, 1, (1 <<< (w - 1)), (1 <<< (w - 1)) - 1, (1 <<< w) - 1, 2, (1 <<< w) - 2]
      | _ => genUN w
    let a8 ← genSN 8; let b8 ← genSN 8; let a16 ← genSN 16; let b16 ← genSN 16
    let a32 ← genSN 32; let b32 ← genSN 32; let a64 ← genSN 64; let b64 ← genSN 64
    let x : SIn := { a8 := a8.toUInt8.toInt8, b8 := b8.toUInt8.toInt8, a16 := a16.toUInt16.toInt16, b16 := b16.toUInt16.toInt16, a32 := a32.toUInt32.toInt32, b32 := b32.toUInt32.toInt32, a64 := a64.toUInt64.toInt64, b64 := b64.toUInt64.toInt64, n := (← genNat (min size 4)) }
    return okCase "sintProbe" x sintProbe
  | "opt" =>
    let genOO : G (Option (Option Nat)) := do
      match ← below 3 with | 0 => return none | 1 => return some none | _ => return some (some (← genNat size))
    let x : OptIn := {
      xs := (← listOf (← below (size / 2 + 1)) genOO),
      e := (← (do match ← below 3 with
        | 0 => return .error (← genStr size) | 1 => return .ok none | _ => return .ok (some (← genNat size)))),
      o := (← (do match ← below 4 with
        | 0 => return none | 1 => return some none | 2 => return some (some none)
        | _ => return some (some (some (← genInt size))))),
      u := (← (do if ← chance 50 then return none else return some ())), d := (← genNat size)}
    return okCase "optProbe" x optProbe
  | "char" =>
    let n ← match ← below 3 with
      | 0 => pick [0xD800, 0xDFFF, 0x110000, 2 ^ 32 + 65, 2 ^ 64 + 97, 0x10FFFF, 0xDBFF, 0xDC00]
      | _ => genCharNat
    return okCase "charProbe" ({ c := (← genChar), d := (← genChar), n } : CharIn) charProbe
  | "str" =>
    let s ← genStr size
    let n ← match ← below 3 with | 0 => genIdx s.length | 1 => genIdx s.utf8ByteSize | _ => below (size + 2)
    let x : StrIn := { s, p := (← genPat size s), r := (← genStr (size / 3)), c := (← genChar), n }
    let numeric ← genNumStr size
    return okCase "strProbe" (if (← chance 20) then { x with s := numeric } else x) strProbe
  | "strs" =>
    let s ← genStr size
    let x : OpIn := { op := (← pick strsOps), s, p := (← genPat size s), r := (← genStr 3), n := (← genIdx s.length)}
    return okCase "strsProbe" x strsProbe
  | "pos" =>
    let op ← pick posOps
    -- "extract" prints every pair of offsets: keep its string short
    let s ← genStr (if op == "extract" then min size 8 else size)
    let x : OpIn := { op, s, p := (← genPat size s), r := "", n := (← genIdx s.utf8ByteSize)}
    return okCase "posProbe" x posProbe
  | "cases" =>
    let (op, arg) ← match ← below 6 with
      | 0 => pure (← pick ["toNat?", "toInt?", "isNat", "isInt"], ← genNumStr size)
      | 1 => do let s ← genStr size; pure (← pick ["startsWith", "endsWith"], s ++ "|" ++ (← genPat size s))
      | 2 => pure (← pick ["n53", "i53", "lease"], s!"{← genNumStr size},{← genNumStr size}")
      | 3 => pure ("fin", s!"{← below (size * 3 + 10)},{← genNat size}")
      | 4 => pure ("alias." ++ (← pick aliasOps), toString (← below (size / 3 + 4)))
      | _ => pure (← pick ["toNat?", "toInt?"], toString (← genNat (size * 4)))
    return okCase "casesProbe" ({ op, s := arg, p := "", r := "", n := 0 } : OpIn) casesProbe
  | "list" =>
    let xs ← listOf (← below (size / 2 + 1)) (genNat (size / 4))
    let ys ← listOf (← below (size / 2 + 1)) (genInt (size / 4))
    let x : ListIn := { xs, ys := ys.toArray, i := (← genIdx xs.length), j := (← genIdx ys.length), v := (← (do if (← chance 50) && !xs.isEmpty then pick xs else genNat 4))}
    return okCase "listProbe" x listProbe
  | "map" =>
    let pool ← listOf (← below (size / 4 + 2)) (do return ({ s := (← genStr 3), n := (← genInt 3)} : Key))
    let pool := if pool.isEmpty then [{ s := "", n := 0 }] else pool
    let ops ← listOf (← below (size + 1)) (do
      let k ← pick pool
      match ← below 6 with
      | 0 | 1 => return MapOp.insert k (← genNat 4)
      | 2 => return .erase k
      | 3 => return .get k
      | 4 => do
        let d ← genNat 2
        return if (← chance 50) then .alter k d else .insertIfNew k d
      | _ => return .pair k.s k.n.toNat)
    return okCase "mapProbe" ({ ops } : MapIn) mapProbe
  | "alias" =>
    let x : AliasIn := { start := (← listOf (← below 4) (below 10)).toArray, s := (← genStr 4), script := (← listOf (← below (size + 2)) (below 160))}
    return okCase "aliasProbe" x aliasProbe
  | "rec" => return okCase "echoRec" (← genRec size) echoRec
  | "tree" => return okCase "treeSummary" ({ t := (← genTree (size + 2))} : TreeIn) treeSummary
  | "deep" =>
    -- a degenerate tree, a spine of depth up to ~5000: a DecodeError is acceptable, a crash is not
    let d ← below (size * 160 + 2)
    let leftSpine ← chance 50
    let t := (List.range d).foldl (fun t i => if leftSpine then .node t (i : Int) .leaf else .node .leaf (-(i : Int)) t) Tree.leaf
    let probe ← pick ["echoTree", "treeSummary"]
    let c := if probe == "echoTree" then okCase probe ({ t } : TreeIn) echoTree else okCase probe ({ t } : TreeIn) treeSummary
    return { c with expect := if d > 200 then "lenient" else "ok", note := s!"depth {d}" }
  | _ =>
    -- "bad": a `Rec` encoded, then broken or respelled; Lean's reference decoder judges it
    let r ← genRec size
    let j := J.ofJson ((Json.parse (encodeJson r)).toOption.getD .null)
    let (text, note, lenient) ← mutate size j
    match refDecode (α := Rec) text with
    | some out => return { probe := "echoRec", input := text, expect := if lenient then "lenient" else "ok", out, note }
    | none => return { probe := "echoRec", input := text, expect := if lenient then "lenient-reject" else "reject", out := "", note }

/-! ## Main -/

def caseSeed (seed : UInt64) (i : Nat) : UInt64 := mix (seed * 0x9E3779B97F4A7C15 + i.toUInt64 + 1)

def runCase (kind : String) (cs : UInt64) (size : Nat) : Json :=
  let c := (genCase kind size).run' cs
  Json.mkObj [("id", .str s!"{kind}:{cs}:{size}"), ("probe", .str c.probe), ("input", .str c.input),
    ("expect", .str c.expect), ("out", .str c.out), ("note", .str c.note)]

def argOf (args : List String) (flag : String) : Option String :=
  match args.dropWhile (· != flag) with
  | _ :: v :: _ => some v
  | _ => none

def main (args : List String) : IO UInt32 := do
  let out ← IO.getStdout
  -- an encoding self-check: the reference decoder reads back what Lean writes
  for i in [0:20] do
    let r : Rec := (genRec (i * 3)).run' (caseSeed 7 i)
    if refDecode (α := Rec) (encodeJson r) != some (encodeJson r) then
      IO.eprintln s!"Gen.lean: the reference decoder does not read back {encodeJson r}"
      return 1
  if let some ids := argOf args "--case" then
    for id in ids.splitOn "," do
      match id.splitOn ":" with
      | [kind, cs, size] =>
        out.putStrLn (runCase kind cs.toNat!.toUInt64 size.toNat!).compress
      | _ => IO.eprintln s!"Gen.lean: bad case id {id}"; return 1
    return 0
  let seed := ((argOf args "--seed").bind String.toNat?).getD 1
  let count := ((argOf args "--count").bind String.toNat?).getD 200
  let maxSize := ((argOf args "--max-size").bind String.toNat?).getD 30
  let ks := match argOf args "--kinds" with
    | some k => (k.splitOn ",").filter (kinds.contains ·)
    | none => kinds
  for i in [0:count] do
    let kind := ks[i % ks.length]!
    let size := (i / ks.length) % (maxSize + 1)
    out.putStrLn (runCase kind (caseSeed seed.toUInt64 i) size).compress
  return 0
