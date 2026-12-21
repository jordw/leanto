import Leanto.Backend.Check.Run
import Leanto.Backend.Ruby.RbRead
/-!
# Whether generated Ruby is the program it was written from

What the expressions that RbRead.lean reads mean, for Check/Run.lean to compare with the proved tree. Ruby's numbers are
whole numbers, `nil` is `null`, and the name of a constructor without fields is a symbol.
-/
namespace Leanto.Backend.Ruby
open Lean Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Check Leanto.Backend.Check.Read
namespace Check

def ops : List (String × Op) :=
  [("nat_sub", .natSub), ("nat_div", .natDiv), ("nat_mod", .natMod), ("int_div", .intDiv), ("int_mod", .intMod), ("int_to_nat", .intToNat),
   ("chars", .strChars), ("str", .strOfChars), ("json_tokens", .jsonTokens), ("json_quote", .jsonQuote), ("char_of_nat", .charOfNat), ("arr_set", .arrSet),
   ("arr_slice", .arrSlice), ("array", .arrOfList), ("list", .arrToList), ("reverse_onto", .listRevAppend)]

/-- What checks a callback's result. -/
def hostDue : Ty → String
  | .nat => "nat" | .int => "int" | .str => "string" | .char => "char" | .u w => s!"unsigned {w}" | .data "Bool" => "bool" | _ => ""

partial def value (ρ : Vals) (e : X) (want : Option Ty) : M Val := do
  if let some v ← logic (value ρ) e want then return v
  let go (e : X) (want : Option Ty := none) : M Val := value ρ e want
  match e with
  | .id "true" => return ⟨← mk (.bool true) bool, bool⟩
  | .id "false" => return ⟨← mk (.bool false) bool, bool⟩
  | .id "nil" => return ⟨← mk .null, want⟩
  | .id x => match ρ.lookup x with | some v => return v | none => throw s!"no variable {x}"
  | .int n _ => num n .int
  | .un "-" (.int n _) => num (-n) .int
  | .str s => return ⟨← mk (.str s), some .str⟩
  | .sym s => match ← named s want with | some v => return v | none => throw s!"no one name :{s}"
  | .bin o a b => do
    if o == "&" then
      let .int m _ := b | throw "& of another value"
      return ← masked (← go a) m
    let want := if comparisons.contains o then none else want
    let x ← go a want; let y ← go b (if comparisons.contains o then x.ty else want)
    if let some v ← compared o x y then return v
    match o, ← held x.ty with
    | "+", some .str => op .strAppend [x, y]
    | "+", some (.arr _) => op .arrAppend [x, y] x.ty
    | "^", _ => xor x y
    | ">>", _ => shifted x y
    | o, some t => do
      unless isNumber t do throw s!"{o} of {repr t}"
      match o with
      | "+" => op .intAdd [x, y] | "-" => op .intSub [x, y] | "*" => op .intMul [x, y]
      | "/" => byPositive .intDiv x y | "%" => byPositive .intMod x y
      | o => throw s!"the operator {o}"
    | o, none => throw s!"{o} of {← showId 4 x.id}"
  | .mem e f => do
    let x ← go e
    match f, ← held x.ty with
    | "length", some (.arr _) => op .arrSize [x]
    | "to_s", some t => if isNumber t then op .natRepr [x] else throw ".to_s of no number"
    | f, _ => field x f
  | .idx e i => do
    let x ← go e
    match ← held x.ty, i with
    | some (.arr _), i => do element x (← go i (some .nat))
    | _, .int i _ => nth x i
    | _, _ => throw "a part of a pair"
  | .arr es => do
    match es, ← held want with
    | [], some (.arr t) => op (.arrEmpty t) [] want
    | [], _ => op (.arrEmpty .nat) [] want
    | [.dots a, x], _ => opCall (value ρ) .arrPush [a, x] want
    | es, some (.data l) => do
      let d ← dataOf l
      let (.pair, [(k, fs)]) := (d.shape, d.ctors) | throw s!"an array where a {l} is due"
      if fs.length ≠ es.length then throw "a pair of another length"
      made l d k fs (← (fs.zip es).mapM fun ((_, t), e) => return (← go e t).id)
    | es, _ => return ⟨← mk (.tup (← es.mapM fun e => return (← go e).id)), none⟩
  | .new c es => do match ← newOf (value ρ) c es want with | some v => return v | none => throw s!"no class {c}"
  | .call (.mem f "call") es => do hostOf (value ρ) hostDue (← go f) es
  | .call (.mem e "with") es => do
    let x ← go e
    let some ⟨_, .struct, _, _, [(_, fs)]⟩ ← shape x | throw ".with of no structure"
    let w ← read
    let new ← es.mapM fun
      | .kw f e => do
        let [(f, t)] := fs.filter (w.field ·.1 == f) | throw s!"no one field {f}"
        return (f, (← go e t).id)
      | _ => throw ".with of no field"
    return ⟨← spread x.id new, x.ty⟩
  | .call (.mem (.id "Rt") f) es => do
    -- what a function that was passed in returned, checked to be such a value
    if ["nat", "int", "string", "char", "unsigned", "bool"].contains f then
      let .call (.mem g "call") as :: how := es | throw s!"Rt.{f} of no call"
      let got ← match how with
        | [.str "a callback's result"] => pure f
        | [.int w _, .str "a callback's result"] => pure s!"{f} {w}"
        | _ => throw s!"Rt.{f} of something else"
      return ← hostOf (value ρ) hostDue (← go g) as got
    match f, es with
    | "reverse", [a] => do let a ← go a want; op .listRevAppend [a, ⟨← mk .null, a.ty⟩] a.ty
    | f, es => match ops.lookup f with | some o => opCall (value ρ) o es want | none => throw s!"Rt.{f}"
  | .call (.id f) es => callOf (value ρ) f es
  | e => throw s!"the expression {repr e}"

def sem : Sem where
  value := value
  isCase v ls := do
    let mut q ← mk (.bool false) bool
    for l in ls do
      let t ← match l with
        | .sym s => do match ← named s v.ty with | some k => equal v k | none => throw s!"no one name :{s}"
        | .id c => isAny v [c]
        | _ => throw "when, of another value"
      q ← either q (again t)
    return q
  oneScope := true

/-- `text` does what `f` does, or why it might not. -/
def check (w : World) (name : String) (f : JFn) (text : String) : Except String Unit := do checkFn sem w name f (← Read.readFn text)
end Check
end Leanto.Backend.Ruby
