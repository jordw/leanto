import Leanto.Backend.Check.Run
import Leanto.Backend.Go.GoRead
/-!
# Whether generated Go is the program it was written from

What the expressions that GoRead.lean reads mean, for Check/Run.lean to compare with the proved tree. `nil` is `null`, a
pointer is what it points to (nothing is changed through one: only a variable that holds a struct has a field set), and the
operators of `uint8` … `uint64` keep that many bits. The compiler checks the types.
-/
namespace Leanto.Backend.Go
open Lean Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Check Leanto.Backend.Check.Read
namespace Check

def ops : List (String × Op) :=
  [("StrLt", .strLt), ("StrChars", .strChars), ("StrOfChars", .strOfChars), ("JSONTokens", .jsonTokens), ("JSONQuote", .jsonQuote), ("CharOfNat", .charOfNat),
   ("Len", .arrSize), ("SetAt", .arrSet), ("Push", .arrPush), ("Append", .arrAppend), ("Slice", .arrSlice), ("OfList", .arrOfList), ("SliceOfChars", .arrOfList),
   ("ToList", .arrToList), ("ReverseOnto", .listRevAppend), ("ReverseCharsOnto", .listRevAppend)]
def chars : Ty := .data "List<Char>"
def isMachine : Option Ty → Bool | some (.u _) | some .char => true | _ => false
def width? : String → Option Nat | "uint8" => some 8 | "uint16" => some 16 | "uint32" => some 32 | "uint64" => some 64 | _ => none

/-- What checks a callback's result: Go's types hold only their values, but for these. -/
def hostDue : Ty → String | .str => "HostStr" | .char => "HostChar" | _ => ""

partial def value (ρ : Vals) (e : X) (want : Option Ty) : M Val := do
  let self : Value := value ρ
  if let some v ← logic self e want then return v
  let go (e : X) (want : Option Ty := none) : M Val := self e want
  let typed (t : Ty) (e : X) : M Val := do
    let v ← go e (some t)
    unless (← held v.ty) == some t do throw s!"{← showId 4 v.id} is no {repr t}"
    return v
  match e with
  | .id "true" => return ⟨← mk (.bool true) bool, bool⟩
  | .id "false" => return ⟨← mk (.bool false) bool, bool⟩
  | .id "nil" => return ⟨← mk .null, want⟩
  | .id x =>
    if let some v := ρ.lookup x then return v
    match ← named x want with | some v => return v | none => throw s!"no variable {x}"
  | .chr n => num n .char
  | .str s => return ⟨← mk (.str s), some .str⟩
  | .int n _ => match want with
    | some (.u w) => num n (.u w) | some .char => num n .char
    | _ => throw s!"the number {n}, of no known type"
  | .un "*" a => do
    let x ← go a
    unless (← shape x).any (·.kind == .opt) do throw "* of no option"
    part x "val"
  | .un "&" (.obj t fs) => do
    let v ← go (.obj t fs) want
    unless (← shape v).any (·.shape == .nul) do throw s!"& of a {t}"
    return v
  | .obj t fs => do
    if t.startsWith "[]" && fs.isEmpty then return ← op (.arrEmpty .nat) [] (((← read).typed t) <|> want)
    if t == "rt.Chars" && fs.isEmpty then return ⟨← mk .null, some chars⟩
    let (_, _, _, all) :: _ ← classNamed t | throw s!"no struct {t}"
    if fs.length ≠ all.length then throw s!"{t}: {fs.length} fields"
    let w ← read
    let es ← all.mapM fun (f, _) => match fs.lookup (w.field f) with | some e => pure e | none => throw s!"{t} without its {f}"
    match ← newOf self t es want with | some v => return v | none => throw s!"no struct {t}"
  | .bin "&" a (.int m _) => do
    let x ← go a want
    unless isMachine x.ty do throw "& of no machine number"
    return ⟨(← masked x m).id, x.ty⟩
  | .bin ">>" a b => do
    let x ← go a want
    let y ← match b with | .int _ _ => go b x.ty | b => go b
    shifted x y
  | .bin o a b => do
    let due := if comparisons.contains o then none else want
    -- a number takes its type from the other side
    let (x, y) ← if a matches .int .. then (do let y ← go b due; return (← go a y.ty, y)) else (do let x ← go a due; return (x, ← go b x.ty))
    let tx ← held x.ty; let ty ← held y.ty
    if comparisons.contains o then
      if o != "==" && o != "!=" && !(isMachine tx && isMachine ty) then throw s!"{o} of {repr tx}"
      if let some v ← compared o x y then return v
    if tx != ty then throw s!"{o} of {repr tx} and {repr ty}"
    match o, tx with
    | "+", some .str => op .strAppend [x, y]
    | "+", some (.u w) => op (.uAdd w) [x, y] (some (.u w)) | "-", some (.u w) => op (.uSub w) [x, y] (some (.u w))
    | "*", some (.u w) => op (.uMul w) [x, y] (some (.u w)) | "^", some (.u _) => xor x y
    | o, t => throw s!"{o} of {repr t}"
  | .mem a f => do
    let x ← go a
    -- a pointer to a struct is followed without being told to
    let x ← if (← shape x).any (·.kind == .opt) then part x "val" else pure x
    let pair := (← shape x).any (·.shape == .pair)
    match f with
    | "A" => if pair then nth x 0 else field x f
    | "B" => if pair then nth x 1 else field x f
    | f => field x f
  | .idx a i => do
    let i ← match i with
      | .int n _ => num n .nat
      | .call (.mem i "Int") [] => typed .nat i
      | _ => throw "an index"
    element (← go a) i
  | .cast t a => do
    let x ← go a
    unless (← node (← again (← isAny x [t]))) matches .bool true do throw s!"an assertion of {t} of what may be another"
    return x
  | .call (.mem a m) es => do
    let x ← go a
    match ← held x.ty, m, es with
    | some (.data "List<Char>"), "IsEmpty", [] => return ⟨← isNull x.id, bool⟩
    | some (.data "List<Char>"), "Head", [] | some (.data "List<Char>"), "Tail", [] => field x m
    | some .nat, m, es => do
      match m, es with
      | "Add", [b] => return ⟨(← op .natAdd [x, ← typed .nat b]).id, some .nat⟩ | "Mul", [b] => return ⟨(← op .natMul [x, ← typed .nat b]).id, some .nat⟩
      | "Sub", [b] => do op .natSub [x, ← typed .nat b] (some .nat)
      | "Div", [b] => return ⟨(← op .natDiv [x, ← typed .nat b]).id, some .nat⟩ | "Mod", [b] => return ⟨(← op .natMod [x, ← typed .nat b]).id, some .nat⟩
      | "Lt", [b] => do op .natLt [x, ← typed .nat b] | "Le", [b] => do op .natLe [x, ← typed .nat b]
      | "ToInt", [] => return ⟨x.id, some .int⟩ | "Low64", [] => return ⟨(← op (.uOfNat 64) [x]).id, some (.u 64)⟩
      | "String", [] => op .natRepr [x]
      | m, _ => throw s!".{m} of a Nat"
    | some .int, m, es => do
      match m, es with
      | "Add", [b] => return ⟨(← op .intAdd [x, ← typed .int b]).id, some .int⟩ | "Mul", [b] => return ⟨(← op .intMul [x, ← typed .int b]).id, some .int⟩
      | "Sub", [b] => return ⟨(← op .intSub [x, ← typed .int b]).id, some .int⟩
      | "Div", [b] => return ⟨(← op .intDiv [x, ← typed .int b]).id, some .int⟩ | "Mod", [b] => return ⟨(← op .intMod [x, ← typed .int b]).id, some .int⟩
      | "Lt", [b] => do op .intLt [x, ← typed .int b] | "Le", [b] => do op .intLe [x, ← typed .int b]
      | "ToNat", [] => op .intToNat [x] (some .nat)
      | m, _ => throw s!".{m} of an Int"
    | _, _, _ => if (x.ty.map (·.uncurry.1.isEmpty)) == some false then throw s!".{m} of a function" else hostOf self hostDue (← field x m) es
  | .call (.id f) es => do
    if let some g := ρ.lookup f then return ← hostOf self hostDue g es
    if let some w := width? f then
      let [a] := es | throw f
      if let .int n _ := a then if n < 2 ^ w then return ← num n (.u w) else throw "a number too large"
      let x ← go a
      unless isMachine x.ty do throw s!"{f} of no machine number"
      return ⟨← low w x.id, some (.u w)⟩
    if !f.startsWith "rt." then
      if f == "rune" then
        let [.int n _] := es | throw "rune"
        return ← num n .char
      return ← callOf self f es
    match (f.drop 3).toString, es with
    | "NatOf", [.int n _] => num n .nat
    | "NatOf", [a] => return ⟨(← typed (.u 64) a).id, some .nat⟩
    | "IntOf", [.int n _] => num n .int | "IntOf", [.un "-" (.int n _)] => num (-n) .int
    | "NatFromString", [.str s] => match s.toNat? with | some n => num n .nat | none => throw "rt.NatFromString"
    | "IntFromString", [.str s] => match s.toInt? with | some n => num n .int | none => throw "rt.IntFromString"
    | "Same", [a] => go a want
    -- what a function that was passed in returned, checked to be such a value
    | "HostStr", [a] | "HostChar", [a] => do
      let .call g es := a | throw s!"{f} of no call"
      hostOf self hostDue (← go g) es (f.drop 3).toString
    | "Some", [a] => do
      let w ← read
      let of (d : Data) : Option Ty := match d.ctors with | [_, (_, [(_, t)])] => some t | _ => none
      let inside := match ← held want with | some (.data l) => (w.types.lookup l).bind of | _ => none
      let x ← go a inside
      let t := want <|> (w.types.find? fun (_, d) => d.kind == .opt && of d == x.ty).map fun (l, _) => .data l
      return ⟨← obj [("val", x.id)] t, t⟩
    | "Cons", [a, b] => do
      let x ← go a (← elem want)
      let t := want <|> x.ty.map fun t => .data s!"List<{t.key}>"
      cell x.id (← go b t).id t
    | "ConsChar", [a, b] => do cell (← go a (some .char)).id (← go b (some chars)).id (some chars)
    | "CharsOf", [.dots a] => opCall self .arrToList [a] (some chars)
    | "CharsOf", es => do
      let nil ← mk .null
      (← es.mapM (go · (some .char))).foldrM (fun x xs => cell x.id xs.id (some chars)) ⟨nil, some chars⟩
    | "PairOf", [a, b] => do
      match ← held want with
      | some (.data l) => do
        let some ⟨_, .pair, _, _, [(_, [(_, t), (_, u)])]⟩ := (← read).types.lookup l | throw s!"a pair where a {l} is due"
        return ⟨← mk (.tup [(← go a t).id, (← go b u).id]) want, want⟩
      | _ => return ⟨← mk (.tup [(← go a).id, (← go b).id]), none⟩
    | "Reverse", [a] | "ReverseChars", [a] => do let a ← go a want; op .listRevAppend [a, ⟨← mk .null, a.ty⟩] a.ty
    | f, es => match ops.lookup f with | some o => opCall self o es want | none => throw s!"rt.{f}"
  | e => throw s!"the expression {repr e}"

def sem : Sem where
  value := value
  isCase v ls := do
    let some d ← shape v | throw "switch on no such value"
    let mut q ← mk (.bool false) bool
    for l in ls do
      let .id c := l | throw "case, of another value"
      let t ← if d.shape == .enum then (do match ← named c v.ty with | some k => equal v k | none => throw s!"no name {c}") else isAny v [c]
      q ← either q (again t)
    return q

/-- `text` does what `f` does, or why it might not. -/
def check (w : World) (name : String) (f : JFn) (text : String) : Except String Unit := do checkFn sem w name f (← Read.readFn text)
end Check
end Leanto.Backend.Go
