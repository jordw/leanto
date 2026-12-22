import Leanto.Backend.Check.Run
import Leanto.Backend.Java.JavaRead
/-!
# Whether generated Java is the program it was written from

What the expressions that JavaRead.lean reads mean, for Check/Run.lean to compare with the proved tree. A number of fixed
width is a `long`, whose operators are those of 64 bits with a sign, so `<` and `BigInteger.valueOf` are refused for a
`UInt64`; `==` is refused for what are objects of their own: strings, `BigInteger`s, and two boxed numbers.

javac checks the types. It says nothing of `null` that is unboxed, and neither does this.
-/
namespace Leanto.Backend.Java
open Lean Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Check Leanto.Backend.Check.Read
namespace Check

def ops : List (String × Op) :=
  [("natSub", .natSub), ("natDiv", .natDiv), ("natMod", .natMod), ("intDiv", .intDiv), ("intMod", .intMod), ("intToNat", .intToNat), ("strLt", .strLt),
   ("ofU64", .uToNat 64), ("chars", .strChars), ("string", .strOfChars), ("jsonTokens", .jsonTokens), ("jsonQuote", .jsonQuote), ("charOfNat", .charOfNat),
   ("set", .arrSet), ("push", .arrPush), ("append", .arrAppend), ("slice", .arrSlice), ("array", .arrOfList), ("listOf", .arrToList), ("reverseOnto", .listRevAppend)]

/-- The number that a constant of this name is. -/
def constant? (x : String) : Option Int :=
  match x with
  | "BigInteger.ZERO" => some 0 | "BigInteger.ONE" => some 1 | "BigInteger.TWO" => some 2 | "BigInteger.TEN" => some 10
  | x => if x.startsWith "NEG_" then (x.drop 4).toNat?.map fun n => -(n : Int) else if x.startsWith "N_" then (x.drop 2).toNat?.map (↑·) else none
def isBig (t : Option Ty) : Bool := t matches some .nat | some .int

/-- What checks a callback's result. (`Rt.hostResult` refuses the value of which this is true.) -/
def hostDue (t : Ty) : String :=
  let of (test what : String) : String := s!", hv -> {test} , {repr what}"
  match t with
  | .nat => of "Rt . badNat ( hv )" "a number, not negative"
  | .int => of "hv == null" "a number"
  | .str => of "Rt . badString ( hv )" "a string without half surrogate pairs"
  | .char => of "Rt . badChar ( hv )" "a character"
  | .u 64 => of "hv == null" "a long"
  | .u w => of s!"hv == null || ( hv & ~ {2 ^ w - 1}L ) != 0" s!"a number of {w} bits, not negative"
  | .data "Bool" => of "hv == null" "a boolean"
  | _ => ""

/-- `boxes`: the variables that hold a number as an object. -/
partial def value (boxes : List String) (ρ : Vals) (e : X) (want : Option Ty) : M Val := do
  let self : Value := value boxes ρ
  if let some v ← logic self e want then return v
  let go (e : X) (want : Option Ty := none) : M Val := self e want
  let big (e : X) : M Val := do
    let v ← go e (some .int)
    unless isBig (← held v.ty) do throw s!"no BigInteger: {← showId 4 v.id}"
    return v
  -- may be an object
  let boxed (e : X) (v : Val) : Bool := match e with
    | .call (.mem ..) [] | .call (.mem _ "get") _ => true
    | .id x => boxes.contains x || (v.ty matches some (.data _))
    | _ => false
  match e with
  | .id "true" => return ⟨← mk (.bool true) bool, bool⟩
  | .id "false" => return ⟨← mk (.bool false) bool, bool⟩
  | .id "null" => return ⟨← mk .null, want⟩
  | .id x =>
    if let some v := ρ.lookup x then return v
    match constant? x with | some i => num i .int | none => throw s!"no variable {x}"
  | .mem .. => do
    let some x := e.path? | throw "a field"
    if let some i := constant? x then return ← num i .int
    match ← named x want with | some v => return v | none => throw s!"no name {x}"
  | .int n s => num n (match want with | some (.u w) => .u w | some .char => .char | _ => if s == "L" then .u 64 else .char)
  | .chr n => num n .char
  | .str s => return ⟨← mk (.str s), some .str⟩
  | .bin o (.call (.mem x "compareTo") [y]) (.int 0 "") => do
    match ← compared o (← big x) (← big y) with | some v => return v | none => throw s!"{o} of compareTo"
  | .bin o (.call (.mem x "signum") []) (.int 0 "") => do
    match ← compared o (← big x) (← num 0 .int) with | some v => return v | none => throw s!"{o} of signum"
  | .bin "&" a (.int m _) => do
    let x ← go a
    unless (← held x.ty) matches some (.u _) | some .char do throw "& of no long"
    masked x m
  | .bin o a b => do
    let due := if comparisons.contains o then none else want
    let x ← go a due; let y ← go b due
    let tx ← held x.ty; let ty ← held y.ty
    if comparisons.contains o then
      let null (v : Val) : M Bool := return (← node v.id) matches .null
      unless (← null x) || (← null y) do
        if isBig tx || isBig ty then throw s!"{o} of BigIntegers"
        if tx == some .str || ty == some .str then throw s!"{o} of strings"
        if o == "==" || o == "!=" then
          if (tx.any isNumber || tx == some bool) && boxed a x && boxed b y then throw s!"{o} of two boxed numbers"
        else if tx == some (.u 64) && !(a matches .int ..) || ty == some (.u 64) && !(b matches .int ..) then throw s!"{o} of numbers of 64 bits, which have a sign in Java"
      if let some v ← compared o x y then return v
    match o, tx, ty with
    | "+", some .str, some .str => op .strAppend [x, y]
    | "^", some (.u _), some (.u _) => xor x y
    | ">>>", some (.u _), _ => shifted x y
    | "+", some (.u _), some (.u _) => op (.uAdd 64) [x, y] | "-", some (.u _), some (.u _) => op (.uSub 64) [x, y]
    | "*", some (.u _), some (.u _) => op (.uMul 64) [x, y]
    | o, t, u => throw s!"{o} of {repr t} and {repr u}"
  | .cast t a => do
    let x ← go a
    let ty ← held x.ty
    match t, ty with
    | "long", some .char => return ⟨x.id, match want with | some (.u w) => some (.u w) | _ => some (.u 64)⟩
    | "long", some (.u _) | "int", some .char | "boolean", some (.data "Bool") | "Long", some (.u _) | "Integer", some .char | "Boolean", some (.data "Bool") => return ⟨x.id, ty⟩
    | "BigInteger", some .nat | "BigInteger", some .int | "String", some .str => return x
    | c, _ => do
      unless (← node (← again (← isAny x [c]))) matches .bool true do throw s!"a cast to {c} of what may be another"
      return x
  | .new c es => do match ← newOf self c es want with | some v => return v | none => throw s!"no class {c}"
  | .call (.mem (.id "Rt") f) es => do
    match f, es with
    | "hostResult", [e, .str got] => do
      let .call (.mem f "apply") es := e | throw "Rt.hostResult of no call"
      hostOf self hostDue (← go f) es got
    | "empty", [] => op (.arrEmpty .nat) [] want
    | "reverse", [a] => do let a ← go a want; op .listRevAppend [a, ⟨← mk .null, a.ty⟩] a.ty
    | "ofU64", [a] => return ⟨(← go a).id, some .nat⟩
    | f, es => match ops.lookup f with | some o => opCall self o es want | none => throw s!"Rt.{f}"
  | .call (.mem (.id "BigInteger") "valueOf") [a] => do
    match a with
    | .call (.mem a "size") [] => op .arrSize [← go a]
    | a => do
      let x ← go a
      match ← held x.ty with
      | some .char => return ⟨x.id, some .nat⟩
      | some (.u w) => if w < 64 then return ⟨x.id, some .nat⟩ else throw "BigInteger.valueOf of 64 bits"
      | _ => throw "BigInteger.valueOf of no number"
  | .call (.mem a "get") [i] => do
    let i ← match i with
      | .int n "" => num n .nat
      | .call (.mem i "intValue") [] => big i
      | _ => throw "an index"
    element (← go a) i
  | .call (.mem a m) es => do
    let x ← go a
    if x.ty.any (·.uncurry.1 != []) then
      if m == "apply" then return ← hostOf self hostDue x es
      throw s!".{m} of a function"
    match ← held x.ty, m, es with
    | some .str, "equals", [b] => do
      let y ← go b (some .str)
      unless (← held y.ty) == some .str do throw "equals of another type"
      op .strEq [x, y]
    | some .nat, m, es | some .int, m, es => do
      match m, es with
      | "add", [b] => return ⟨(← op .intAdd [x, ← big b]).id, x.ty⟩
      | "multiply", [b] => return ⟨(← op .intMul [x, ← big b]).id, x.ty⟩
      | "subtract", [b] => op .intSub [x, ← big b]
      | "mod", [b] => do byPositive .intMod x (← big b)
      | "equals", [b] => op .intEq [x, ← big b]
      | "toString", [] => op .natRepr [x]
      | "longValue", [] => op (.uOfNat 64) [x]
      | m, _ => throw s!".{m} of a BigInteger"
    | _, "first", [] => do if (← shape x).any (·.shape == .pair) then nth x 0 else field x "first"
    | _, "second", [] => do if (← shape x).any (·.shape == .pair) then nth x 1 else field x "second"
    | _, f, [] => field x f
    | t, m, _ => throw s!".{m} of {repr t}"
  | .call (.id f) es => callOf self f es
  | e => throw s!"the expression {repr e}"

partial def boxesIn : List S → List String
  | [] => []
  | s :: r => (match s with
    | .decl x t _ => if ["Long", "Integer", "Boolean"].contains t then [x] else []
    | .block b | .loop b => boxesIn b
    | .ifS _ a b => boxesIn a ++ boxesIn b
    | .switch _ cs d => cs.flatMap (boxesIn ·.2.2) ++ boxesIn (d.getD [])
    | _ => []) ++ boxesIn r

def sem (g : Fun) : Sem where
  value := value (boxesIn (g.params.map (fun (x, t) => .decl x t none) ++ g.body))
  isCase v ls := do
    let some d ← shape v | throw "switch on no such value"
    let mut q ← mk (.bool false) bool
    for l in ls do
      let .id c := l | throw "case, of another value"
      let t ← if d.shape == .enum then (do
          match ← named (d.base ++ "." ++ c) v.ty with | some k => equal v k | none => throw s!"no name {c}")
        else isAny v [c]
      q ← either q (again t)
    return q

/-- `text` does what `f` does, or why it might not. -/
def check (w : World) (name : String) (f : JFn) (text : String) : Except String Unit := do
  let g ← Read.readFn text
  checkFn (sem g) w name f g
end Check
end Leanto.Backend.Java
