import Leanto.Backend.Check.Run
import Leanto.Backend.Python.PyRead
/-!
# Whether generated Python is the program it was written from

What the expressions that PyRead.lean reads mean, for Check/Run.lean to compare with the proved tree. Python's numbers are
whole numbers, `None` is `null`, and a list that isn't empty is the pair of its head and its tail.
-/
namespace Leanto.Backend.Python
open Lean Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Check Leanto.Backend.Check.Read
namespace Check

def ops : List (String × Op) :=
  [("nat_sub", .natSub), ("nat_div", .natDiv), ("nat_mod", .natMod), ("int_div", .intDiv), ("int_mod", .intMod), ("int_to_nat", .intToNat),
   ("chars", .strChars), ("string", .strOfChars), ("json_tokens", .jsonTokens), ("json_quote", .jsonQuote), ("nat_repr", .natRepr),
   ("char_of_nat", .charOfNat), ("arr_set", .arrSet), ("push", .arrPush), ("array", .arrOfList), ("list_of", .arrToList), ("reverse_onto", .listRevAppend)]

/-- What checks a callback's result. (`rt.host_result` refuses the value of which this is true.) -/
def hostDue (t : Ty) : String :=
  let of (test what : String) : String := s!", lambda v : {test} , {repr what}"
  match t with
  | .nat => of "type ( v ) is not int or v < 0" "an int, not negative"
  | .int => of "type ( v ) is not int" "an int"
  | .str => of "rt . bad_str ( v )" "a str without half surrogate pairs"
  | .char => of "rt . bad_char ( v )" "a character's number"
  | .u w => of s!"type ( v ) is not int or not 0 <= v <= {2 ^ w - 1}" s!"an int of {w} bits, not negative"
  | .data "Bool" => of "type ( v ) is not bool" "a bool"
  | _ => ""

partial def value (ρ : Vals) (e : X) (want : Option Ty) : M Val := do
  if let some v ← logic (value ρ) e want then return v
  let go (e : X) (want : Option Ty := none) : M Val := value ρ e want
  match e with
  | .id "True" => return ⟨← mk (.bool true) bool, bool⟩
  | .id "False" => return ⟨← mk (.bool false) bool, bool⟩
  | .id "None" => return ⟨← mk .null, want⟩
  | .id x => match ρ.lookup x with | some v => return v | none => throw s!"no variable {x}"
  | .int n _ => num n .int
  | .un "-" (.int n _) => num (-n) .int
  | .str s => return ⟨← mk (.str s), match ← held want with | some (.data l) => some (.data l) | _ => some .str⟩
  | .bin o a b => do
    if o == "&" then
      let .int m _ := b | throw "& of another value"
      return ← masked (← go a) m
    let want := if comparisons.contains o then none else want
    let x ← go a want; let y ← go b want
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
      | "//" => byPositive .intDiv x y | "%" => byPositive .intMod x y
      | o => throw s!"the operator {o}"
    | o, none => throw s!"{o} of {← showId 4 x.id}"
  | .mem e f => do field (← go e) f
  | .idx e i => do
    let x ← go e
    match ← shape x, i with
    | some ⟨.list, _, _, _, _⟩, .int 0 _ => part x "head" | some ⟨.list, _, _, _, _⟩, .int 1 _ => part x "tail"
    | some ⟨_, .pair, _, _, _⟩, .int i _ => nth x i
    | _, i => do element x (← go i (some .nat))
  | .slice a i j => opCall (value ρ) .arrSlice [a, i, j] want
  | .tup es => do
    match ← held want, es with
    | some (.arr t), [] => op (.arrEmpty t) [] want
    | _, [] => op (.arrEmpty .nat) [] want
    | some (.data l), es => do
      let d ← dataOf l
      match d.kind, d.ctors, es with
      | .list, [_, (_, [(_, t), _])], [x, xs] => cell (← go x t).id (← go xs (some (.data l))).id (some (.data l))
      | .pair, [(k, fs)], es => do
        if fs.length ≠ es.length then throw "a tuple of another length"
        made l d k fs (← (fs.zip es).mapM fun ((_, t), e) => return (← go e t).id)
      | _, _, _ => throw s!"a tuple where a {l} is due"
    | _, _ => throw "a tuple of no known type"
  | .call (.id "in") (x :: es) => do
    let x ← go x
    let mut q ← mk (.bool false) bool
    for e in es do
      let t ← equal x (← go e x.ty)
      q ← either q (again t)
    return ⟨q, bool⟩
  | .call (.id "len") [a] => opCall (value ρ) .arrSize [a] want
  | .call (.mem (.id "rt") "host_result") [e, .str got] => do
    let .call f es := e | throw "rt.host_result of no call"
    hostOf (value ρ) hostDue (← go f) es got
  | .call (.mem (.id "rt") "reverse") [a] => do let a ← go a want; op .listRevAppend [a, ⟨← mk .null, a.ty⟩] a.ty
  | .call f es => do
    let some n := f.path? | hostOf (value ρ) hostDue (← go f) es
    if (ρ.lookup ((n.splitOn ".").headD "")).isSome then return ← hostOf (value ρ) hostDue (← go f) es
    if let some o := (if n.startsWith "rt." then ops.lookup (n.drop 3).toString else none) then return ← opCall (value ρ) o es want
    if let some v ← newOf (value ρ) n es want then return v
    callOf (value ρ) n es
  | e => throw s!"the expression {repr e}"

def sem : Sem where
  value := value
  isCase _ _ := throw "a case"
  oneScope := true

/-- `text` does what `f` does, or why it might not. -/
def check (w : World) (name : String) (f : JFn) (text : String) : Except String Unit := do checkFn sem w name f (← Read.readFn text)
end Check
end Leanto.Backend.Python
