import Leanto.Backend.Dyn.Stmts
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

section
variable (r : Rec) (c : Cx)
def op (t : Ty) (o : Op) (es : List JE) : Option X :=
  let fn (f : String) (ts : List Ty) (es : List JE) : Option X := do some (rt f (← all (r c) ts es))
  match o, es with
  | .natAdd, [a, b] => two r c "+" .nat a b | .intAdd, [a, b] => two r c "+" .int a b
  | .natMul, [a, b] => two r c "*" .nat a b | .intMul, [a, b] => two r c "*" .int a b
  | .intSub, [a, b] => two r c "-" .int a b
  | .natSub, es => fn "nat_sub" [.nat, .nat] es
  | .natDiv, [a, b] => if positive b then two r c "/" .nat a b else fn "nat_div" [.nat, .nat] [a, b]
  | .natMod, [a, b] => if positive b then two r c "%" .nat a b else fn "nat_mod" [.nat, .nat] [a, b]
  | .intDiv, [a, b] => if positive b then two r c "/" .int a b else fn "int_div" [.int, .int] [a, b]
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
  | .strOfChars, es => if elemOf c (listOf .char) = some .char then fn "str" [listOf .char] es else none
  | .natRepr, [a] => do some (.mem (← r c .nat a) "to_s")
  | .charOfNat, es => fn "char_of_nat" [.nat] es
  | .arrEmpty _, [] => some (.arr [])
  | .arrSize, [a] => do let (u, x) ← on r c a; if (arrOf u).isSome then some (.mem x "length") else none
  | .arrGet, [a, i] => do let (u, x) ← on r c a; if (arrOf u).isSome then some (.idx x (← r c .nat i)) else none
  | .arrSet, es => do fn "arr_set" [t, .nat, ← arrOf t] es
  | .arrPush, [a, x] => do let u ← arrOf t; some (.arr [.dots (← r c t a), ← r c u x])
  | .arrAppend, [a, b] => if (arrOf t).isSome then two r c "+" t a b else none
  | .arrSlice, es => if (arrOf t).isSome then fn "arr_slice" [t, .nat, .nat] es else none
  | .listRevAppend, [a, b] => if (elemOf c t).isNone then none else if b matches .null then fn "reverse" [t] [a] else fn "reverse_onto" [t, t] [a, b]
  | .arrOfList, [.null] => if (arrOf t).isSome then some (rt "array" [.id "nil"]) else none
  | .arrOfList, [a] => do
    let u ← arrOf t
    -- (a list that is written out says nothing of its type)
    let l := (ty c a).getD (listOf u)
    if elemOf c l = some u then fn "array" [l] [a] else none
  | .arrToList, [a] => do fn "list" [.arr (← elemOf c t)] [a]
  | _, _ => none
end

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
  op := op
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
