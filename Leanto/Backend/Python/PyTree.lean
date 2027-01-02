import Leanto.Backend.Dyn.Ops
/-!
# JavaScript trees to trees of Python

How Python writes what Dyn/Tree.lean leaves to each language. PyPrint.lean writes these trees as text.
-/
namespace Leanto.Backend.Python.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)
open Check.Code Leanto.Backend.Tree Leanto.Backend.Dyn.Tree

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

def words : Words where
  natSub := "rt.nat_sub"
  natDiv := "rt.nat_div"
  natMod := "rt.nat_mod"
  intDiv := "rt.int_div"
  intMod := "rt.int_mod"
  intToNat := "rt.int_to_nat"
  chars := "rt.chars"
  string := "rt.string"
  charOfNat := "rt.char_of_nat"
  arrSet := "rt.arr_set"
  array := "rt.array"
  list := "rt.list_of"
  reverse := "rt.reverse"
  reverseOnto := "rt.reverse_onto"
  null := .id "None"
  empty := .tup []
  repr x := rt "nat_repr" [x]
  size x := .call (.id "len") [x]
  push x y := rt "push" [x, y]
  append x y := .bin "+" x y
  slice := .slice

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
  op := whole words "//"
  unlike := unlike

end Leanto.Backend.Python.Tree
