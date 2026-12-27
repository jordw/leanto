import Leanto.Backend.Dyn.Stmts
import Leanto.Backend.Dyn.Ops
/-!
# JavaScript trees to trees of Ruby

How Ruby writes what Dyn/Tree.lean leaves to each language. RbPrint.lean writes these trees as text.
-/
namespace Leanto.Backend.Ruby.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)
open Check.Read Leanto.Backend.Tree Leanto.Backend.Dyn.Tree

def rt (f : String) (es : List X) : X := .call (.id ("Rt." ++ f)) es
/-- `e`, checked to be a `t`, of a type that has no other type in it. `place`: what the error says it was given for. -/
def checkOne (place : String) (e : X) : Ty → Option X
  | .nat => some (rt "nat" [e, .str place])
  | .int => some (rt "int" [e, .str place])
  | .str => some (rt "string" [e, .str place])
  | .char => some (rt "char" [e, .str place])
  | .u w => some (rt "unsigned" [e, .int w, .str place])
  | .data "Bool" => some (rt "bool" [e, .str place])
  | _ => none

def words : Words where
  natSub := "Rt.nat_sub"
  natDiv := "Rt.nat_div"
  natMod := "Rt.nat_mod"
  intDiv := "Rt.int_div"
  intMod := "Rt.int_mod"
  intToNat := "Rt.int_to_nat"
  chars := "Rt.chars"
  string := "Rt.str"
  charOfNat := "Rt.char_of_nat"
  arrSet := "Rt.arr_set"
  array := "Rt.array"
  list := "Rt.list"
  reverse := "Rt.reverse"
  reverseOnto := "Rt.reverse_onto"
  null := .id "nil"
  empty := .arr []
  repr x := .mem x "to_s"
  size x := .mem x "length"
  push x y := .arr [.dots x, y]
  append x y := .bin "+" x y
  slice x i j := rt "arr_slice" [x, i, j]

def part (c : Cx) (d : Data) (x : X) (f : String) : X := .mem x (if d.kind = .list then f else c.field f)
def wr : Wr where
  yes := .id "true"
  no := .id "false"
  null := .id "nil"
  big _ := int
  num _ n := .int n
  enum _ s := .sym s
  cell _ _ x y := .new "Rt::Cons" [x, y]
  made f es := .new f es
  pair := .arr
  nth x i := .idx x (.int i)
  part c _ d _ := part c d
  copy c _ _ x new := match new with | [] => x | new => .call (.mem x "with") (new.map fun (f, e) => .kw (c.field f) e)
  cmp o no _ _ x y := some (.bin (sign o no) x y)
  same _ no x y := .bin (if no then "!=" else "==") x y
  host t f es :=
    let x := .call (.mem f "call") es
    (checkOne "a callback's result" x t).getD x
  op := whole words "/"
  unlike := unlike

/-- `x` alone, where the one gives `true` and the other `false`. -/
def ifs (x : X) (a b : List S) : List S := if oneSs a [.ret (.id "true")] && oneSs b [.ret (.id "false")] then [.ret x] else [.ifS x a b]
/-- What `k` is compared with where there are several cases: the value, and the label of each. -/
def subject (r : Rec) (c : Cx) (k : JE) : Option (X × (String → Option X)) := match k with
  | .mem e "tag" => do
    let (t, x) ← on r c e; let d ← c.data t
    if d.shape == .union then some (x, fun n => if (d.ctors.lookup n).isSome then some (.cls (c.ctor d n)) else none) else none
  | k => do let (t, x) ← on r c k; some (x, exStr wr c t)
/-- One case is an `if`. -/
def how : How where
  before _ _ := none
  switch r c k as d := match as with
    | [] => some d
    | [([n], b)] => do some (ifs (← r c boolTy (.eqs k n)) b d)
    | as => do
      let (x, label) ← subject r c k
      some [.switch x (← as.mapM fun (ns, b) => do some (← ns.mapM label, none, b)) (some d)]
  declares := false
  ifs := ifs

end Leanto.Backend.Ruby.Tree
