import Leanto.Backend.Dyn.Tree
/-!
# JavaScript trees to trees of Python

How Python writes what Dyn/Tree.lean leaves to each language. PyPrint.lean writes these trees as text.
-/
namespace Leanto.Backend.Python.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)
open Check.Read Leanto.Backend.Tree Leanto.Backend.Dyn.Tree

def rt (f : String) (es : List X) : X := .call (.id ("rt." ++ f)) es
/-- That `e` is no `t`, of a type that has no other type in it. -/
def badOne (e : X) : Ty → Option X
  | .nat => some (.bin "||" (.un "!" (.isA e ["int"] none)) (.bin "<" e (.int 0)))
  | .int => some (.un "!" (.isA e ["int"] none))
  | .str => some (rt "bad_str" [e])
  | .char => some (rt "bad_char" [e])
  | .u w => some (.bin "||" (.un "!" (.isA e ["int"] none)) (.un "!" (.bin "&&" (.bin "<=" (.int 0) e) (.bin "<=" e (.int (2 ^ w - 1))))))
  | .data "Bool" => some (.un "!" (.isA e ["bool"] none))
  | _ => none
def whatOne : Ty → String
  | .nat => "an int, not negative" | .int => "an int" | .str => "a str without half surrogate pairs" | .char => "a character's number"
  | .u w => s!"an int of {w} bits, not negative" | _ => "a bool"
/-- What `rt.host_result` is given to check a `t`: whether `v` is none, and what a `t` is. -/
def badHost (t : Ty) : Option (X × String) := (badOne (.id "v") t).map (·, whatOne t)

section
variable (r : Rec) (c : Cx)
def op (t : Ty) (o : Op) (es : List JE) : Option X :=
  let fn (f : String) (ts : List Ty) (es : List JE) : Option X := do some (rt f (← all (r c) ts es))
  match o, es with
  | .natAdd, [a, b] => two r c "+" .nat a b | .intAdd, [a, b] => two r c "+" .int a b
  | .natMul, [a, b] => two r c "*" .nat a b | .intMul, [a, b] => two r c "*" .int a b
  | .intSub, [a, b] => two r c "-" .int a b
  | .natSub, es => fn "nat_sub" [.nat, .nat] es
  | .natDiv, [a, b] => if positive b then two r c "//" .nat a b else fn "nat_div" [.nat, .nat] [a, b]
  | .natMod, [a, b] => if positive b then two r c "%" .nat a b else fn "nat_mod" [.nat, .nat] [a, b]
  | .intDiv, [a, b] => if positive b then two r c "//" .int a b else fn "int_div" [.int, .int] [a, b]
  | .intMod, [a, b] => if positive b then two r c "%" .int a b else fn "int_mod" [.int, .int] [a, b]
  | .natLt, [a, b] => two r c "<" .nat a b | .intLt, [a, b] => two r c "<" .int a b
  | .natLe, [a, b] => two r c "<=" .nat a b | .intLe, [a, b] => two r c "<=" .int a b
  | .natEq, [a, b] => two r c "==" .nat a b | .intEq, [a, b] => two r c "==" .int a b
  | .strEq, [a, b] => two r c "==" .str a b
  | .strLt, [a, b] => two r c "<" .str a b
  | .strAppend, [a, b] => two r c "+" .str a b
  | .intOfNat, [a] => r c .nat a
  | .charToNat, [a] => r c .char a
  | .uToNat w, [a] => r c (.u w) a
  | .intToNat, es => fn "int_to_nat" [.int] es
  | .uOfNat w, [a] => if ToJS.width w then exOfNat r c w a else none
  | .uAdd w, [a, b] => do some (low w (← two r c "+" (.u w) a b))
  | .uSub w, [a, b] => do some (low w (← two r c "-" (.u w) a b))
  | .uMul w, [a, b] => do some (low w (← two r c "*" (.u w) a b))
  | .uXor w, [a, b] => two r c "^" (.u w) a b
  | .uShr w, [a, b] => do if ToJS.width w then some (.bin ">>" (← r c (.u w) a) (← exBy r c w b)) else none
  | .strChars, es => if elemOf c (listOf .char) = some .char then fn "chars" [.str] es else none
  | .strOfChars, es => if elemOf c (listOf .char) = some .char then fn "string" [listOf .char] es else none
  | .natRepr, es => fn "nat_repr" [.nat] es
  | .charOfNat, es => fn "char_of_nat" [.nat] es
  | .arrEmpty _, [] => some (.tup [])
  | .arrSize, [a] => do let (u, x) ← on r c a; if (arrOf u).isSome then some (.call (.id "len") [x]) else none
  | .arrGet, [a, i] => do let (u, x) ← on r c a; if (arrOf u).isSome then some (.idx x (← r c .nat i)) else none
  | .arrSet, es => do fn "arr_set" [t, .nat, ← arrOf t] es
  | .arrPush, es => do fn "push" [t, ← arrOf t] es
  | .arrAppend, [a, b] => if (arrOf t).isSome then two r c "+" t a b else none
  | .arrSlice, [a, i, j] => if (arrOf t).isSome then do some (.slice (← r c t a) (← r c .nat i) (← r c .nat j)) else none
  | .listRevAppend, [a, b] => if (elemOf c t).isNone then none else if b matches .null then fn "reverse" [t] [a] else fn "reverse_onto" [t, t] [a, b]
  | .arrOfList, [.null] => if (arrOf t).isSome then some (rt "array" [.id "None"]) else none
  | .arrOfList, [a] => do
    let u ← arrOf t
    -- (a list that is written out says nothing of its type)
    let l := (ty c a).getD (listOf u)
    if elemOf c l = some u then fn "array" [l] [a] else none
  | .arrToList, [a] => do fn "list_of" [.arr (← elemOf c t)] [a]
  | _, _ => none
end

def part (c : Cx) (d : Data) (x : X) (f : String) : X := if d.kind = .list then .idx x (.int (if f = "head" then 0 else 1)) else .mem x (c.field f)
def wr : Wr where
  yes := .id "True"
  no := .id "False"
  null := .id "None"
  big _ := int
  num _ n := .int n
  enum _ s := .str s
  cell _ _ x y := .tup [x, y]
  made f es := .call (.id f) es
  pair := .tup
  nth x i := .idx x (.int i)
  part c _ d _ := part c d
  copy c d ts x new := .call (.id d.base) (ts.map fun (f, _) => (new.lookup f).getD (part c d x f))
  cmp o no _ _ x y := some (.bin (sign o no) x y)
  same _ no x y := .bin (if no then "!=" else "==") x y
  host t f es :=
    let x := .call f es
    match badHost t with | some (q, what) => rt "host_result" [x, .obj "lambda" [("v", q)], .str what] | none => x
  op := op
  unlike := unlike

end Leanto.Backend.Python.Tree
