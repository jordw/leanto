import Leanto.Backend.Dyn.Stmts
/-!
# JavaScript trees to trees of Java

How Java writes what Dyn/Tree.lean leaves to each language. JavaPrint.lean writes these trees as text. The casts to `long` and the like, and `there`, are
what Java does without saying so (JavaFile.lean).
-/
namespace Leanto.Backend.Java.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)
open Check.Read Leanto.Backend.Tree Leanto.Backend.Dyn.Tree

def rt (f : String) (es : List X) : X := .call (.id ("Rt." ++ f)) es
/-- `x.m(…)` -/
def dot (x : X) (m : String) (es : List X := []) : X := .call (.mem x m) es
/-- What Java holds without an object, and the class of the objects that hold it. -/
def prim : Ty → Option (String × String)
  | .u _ => some ("long", "Long") | .char => some ("int", "Integer") | .data "Bool" => some ("boolean", "Boolean") | _ => none
/-- `w` of the bits of a `long`. -/
def low (w : Nat) (x : X) : X := if w = 64 then x else .bin "&" x (.int (2 ^ w - 1) "L")
/-- What is no value of a type that has no other type in it, where the host can give one; and what one is. -/
def badHost (t : Ty) : Option (X × String) :=
  let v := X.id "hv"
  match t with
  | .nat => some (rt "badNat" [v], "a number, not negative")
  | .int => some (.isNull v, "a number")
  | .str => some (rt "badString" [v], "a string without half surrogate pairs")
  | .char => some (rt "badChar" [v], "a character")
  | .u w => if w = 64 then some (.isNull v, "a long") else if !ToJS.width w then none else some (.bin "||" (.isNull v) (.bin "!=" (.bin ">>>" v (.int w)) (.int 0)), s!"a number of {w} bits, not negative")
  | .data "Bool" => some (.isNull v, "a boolean")
  | _ => none

section
variable (r : Rec) (c : Cx)
/-- `x.m(y)`, of two of one type. -/
def meth (m : String) (t : Ty) (a b : JE) : Option X := do some (dot (← r c t a) m [← r c t b])
def zero : JE → Bool | .big 0 _ => true | _ => false
/-- Two `BigInteger`s: one that is compared with 0 by its sign. -/
def bigCmp (o : Cmp) (no : Bool) (t : Ty) (a b : JE) : Option X :=
  if zero b then do some (.bin (sign o no) (dot (← r c t a) "signum") (.int 0))
  else if zero a then do some (.bin (match o, no with | .eq, false => "==" | .eq, true => "!=" | .lt, false => ">" | .lt, true => "<=" | .le, false => ">=" | .le, true => "<") (dot (← r c t b) "signum") (.int 0))
  else match o with
    | .eq => do some (orNot no (← meth r c "equals" t a b))
    | o => do some (.bin (sign o no) (← meth r c "compareTo" t a b) (.int 0))
def exOfNat (w : Nat) (e : JE) : Option X := match e with
  | .big n true => some (.int (n.toNat % 2 ^ w) "L")
  -- a number of no more bits is the number
  | .prim (.uToNat v) [a] => if 64 < v then none else do let x ← r c (.u v) a; some (if v ≤ w then x else low w x)
  | .prim .charToNat [a] => do let x ← r c .char a; some (if 32 ≤ w then .cast "long" x else low w x)
  | e => do some (low w (dot (← r c .nat e) "longValue"))
def exBy (w : Nat) (b : JE) : Option X := match b with
  | .prim (.uOfNat v) [.big n true] => if v = w then some (.int (n.toNat % 2 ^ w % w)) else none
  | b => do some (.bin "&" (← r c (.u w) b) (.int (w - 1)))
/-- The index of an array. -/
def exAt (i : JE) : Option X := match i with
  | .big i true => if 0 ≤ i ∧ i < 2 ^ 31 then some (.int i.toNat) else none
  | i => r c .nat i
def op (t : Ty) (o : Op) (es : List JE) : Option X :=
  let fn (f : String) (ts : List Ty) (es : List JE) : Option X := do some (rt f (← all (r c) ts es))
  match o, es with
  | .natAdd, [a, b] => meth r c "add" .nat a b | .intAdd, [a, b] => meth r c "add" .int a b
  | .natMul, [a, b] => meth r c "multiply" .nat a b | .intMul, [a, b] => meth r c "multiply" .int a b
  | .intSub, [a, b] => meth r c "subtract" .int a b
  | .natSub, es => fn "natSub" [.nat, .nat] es
  | .natDiv, es => fn "natDiv" [.nat, .nat] es
  | .natMod, es => fn "natMod" [.nat, .nat] es
  | .intDiv, es => fn "intDiv" [.int, .int] es
  -- `mod` is never negative
  | .intMod, [a, b] => if positive b then meth r c "mod" .int a b else fn "intMod" [.int, .int] [a, b]
  | .natLt, [a, b] => bigCmp r c .lt false .nat a b | .intLt, [a, b] => bigCmp r c .lt false .int a b
  | .natLe, [a, b] => bigCmp r c .le false .nat a b | .intLe, [a, b] => bigCmp r c .le false .int a b
  | .natEq, [a, b] => bigCmp r c .eq false .nat a b | .intEq, [a, b] => bigCmp r c .eq false .int a b
  | .strEq, [a, b] => meth r c "equals" .str a b
  | .strLt, es => fn "strLt" [.str, .str] es
  | .strAppend, [a, b] => two r c "+" .str a b
  | .intOfNat, [a] => r c .nat a
  | .charToNat, [a] => do some (.call (.id "BigInteger.valueOf") [← r c .char a])
  | .uToNat w, [a] => if 64 < w then none else do let x ← r c (.u w) a; some (if w = 64 then rt "ofU64" [x] else .call (.id "BigInteger.valueOf") [x])
  | .intToNat, es => fn "intToNat" [.int] es
  | .uOfNat w, [a] => if ToJS.width w then exOfNat r c w a else none
  | .uAdd w, [a, b] => if ToJS.width w then do some (low w (← two r c "+" (.u w) a b)) else none
  | .uSub w, [a, b] => if ToJS.width w then do some (low w (← two r c "-" (.u w) a b)) else none
  | .uMul w, [a, b] => if ToJS.width w then do some (low w (← two r c "*" (.u w) a b)) else none
  | .uXor w, [a, b] => two r c "^" (.u w) a b
  | .uShr w, [a, b] => do if ToJS.width w then some (.bin ">>>" (← r c (.u w) a) (← exBy r c w b)) else none
  | .strChars, es => if elemOf c (listOf .char) = some .char then fn "chars" [.str] es else none
  | .strOfChars, es => if elemOf c (listOf .char) = some .char then fn "string" [listOf .char] es else none
  | .natRepr, [a] => do some (dot (← r c .nat a) "toString")
  | .charOfNat, es => fn "charOfNat" [.nat] es
  | .arrEmpty _, [] => some (rt "empty" [])
  | .arrSize, [a] => do let (u, x) ← on r c a; if (arrOf u).isSome then some (.mem x "size()") else none
  | .arrGet, [a, i] => do let (u, x) ← on r c a; if (arrOf u).isSome then some (.idx x (← exAt r c i)) else none
  | .arrSet, es => do fn "set" [t, .nat, ← arrOf t] es
  | .arrPush, es => do fn "push" [t, ← arrOf t] es
  | .arrAppend, es => if (arrOf t).isSome then fn "append" [t, t] es else none
  | .arrSlice, es => if (arrOf t).isSome then fn "slice" [t, .nat, .nat] es else none
  | .listRevAppend, [a, b] => if (elemOf c t).isNone then none else if b matches .null then fn "reverse" [t] [a] else fn "reverseOnto" [t, t] [a, b]
  | .arrOfList, [.null] => if (arrOf t).isSome then some (rt "array" [.id "null"]) else none
  | .arrOfList, [a] => do
    let u ← arrOf t
    -- (a list that is written out says nothing of its type)
    let l := (ty c a).getD (listOf u)
    if elemOf c l = some u then fn "array" [l] [a] else none
  | .arrToList, [a] => do fn "listOf" [.arr (← elemOf c t)] [a]
  | _, _ => none
def unlike (o : Op) (es : List JE) : Option (Option X) := match o, es with
  | .natEq, [a, b] => some (bigCmp r c .eq true .nat a b) | .intEq, [a, b] => some (bigCmp r c .eq true .int a b)
  | .natLt, [a, b] => some (bigCmp r c .lt true .nat a b) | .intLt, [a, b] => some (bigCmp r c .lt true .int a b)
  | .natLe, [a, b] => some (bigCmp r c .le true .nat a b) | .intLe, [a, b] => some (bigCmp r c .le true .int a b)
  | _, _ => none
end

/-- A part of `x`: of an object whose class is known by a test, as that class. -/
def part (c : Cx) (t : Ty) (d : Data) (e : JE) (x : X) (f : String) : X :=
  if d.kind = .list then dot x f else
  dot (if d.shape = .union then match c.known t d e with | some (k, _) => .cast (c.ctor d k) x | none => x else x) (c.field f)
/-- Whether `<` of this number, whose sign Java looks at, is that of numbers without one. -/
def unsigned (t : Ty) (x : X) : Bool := match t, x with | _, .int n _ => decide (n < 2 ^ 31) | .char, _ => true | .u w, _ => decide (w < 64) | _, _ => false
def isNone : JE → Bool | .null => true | _ => false
/-- `e`, that is `x`, as an object of the class `b`; what it is made of may be so already. -/
def side (b : String) (e : JE) (x : X) : X := if ToJS.isCond e then x else .cast b x
/-- Of two numbers Java makes a number, which `null` is none of; of two objects, what they are. -/
def cond (c : Cx) (t : Ty) (a b : JE) (q x y : X) : X :=
  if (prim t).isSome then .cast "there" (.cond q x y) else
  match (c.inner t).bind prim with
  | some (_, box) =>
    if isNone a || isNone b then .cond q x y else .cond q (side box a x) (side box b y)
  | none => .cond q x y
def wr : Wr where
  yes := .id "true"
  no := .id "false"
  null := .id "null"
  big _ i := if i < 0 then .un "-" (.int i.natAbs "B") else .int i.natAbs "B"
  num t n := .int n (match t with | .char => "" | _ => "L")
  enum _ s := .sym s
  cell _ _ x y := .new "Rt.List" [x, y]
  made f es := .new f es
  pair := .new "Rt.Pair"
  nth x i := dot x (if i = 0 then "first" else "second")
  part := part
  copy c d ts x new := .new d.base (ts.map fun (f, _) => (new.lookup f).getD (dot x (c.field f)))
  cmp o no t u x y := if o = .eq ∨ (unsigned t x && unsigned u y) = true then some (.bin (sign o no) x y) else none
  same t no x y := if t = .str then orNot no (dot x "equals" [y]) else .bin (if no then "!=" else "==") x y
  cond := cond
  host t f es :=
    let x := dot f "apply" es
    match badHost t with | some (q, what) => rt "hostResult" [x, .obj "lambda" [("hv", q)], .str what] | none => x
  op := op
  unlike := unlike

/-- Whether `x` is a method's call: that gives a number, and not an object that holds one, if its type is that of numbers. -/
def isCall : X → Bool | .call (.id f) _ => f != "Rt.hostResult" | _ => false
/-- What a variable of this type gets, or the caller: a number, where it is declared as one. -/
def given (t : Ty) (x : X) : X := if isCall x then x else match prim t with | some (p, _) => .cast p x | none => x
/-- The cases that a value which some constructor made is asked for, where `as` says what is done for these and `d` for the others. -/
def tagCases (c : Cx) (d : Data) (as : List Arm) (e : List S) : Option (List (List X × Option String × List S) × Option (List S)) := do
  let one (n : String) (b : List S) : List X × Option String × List S := ([.cls (c.ctor d n)], none, b)
  let as := as.flatMap fun (ns, b) => ns.map (·, b)
  if !as.all fun (n, _) => (d.ctors.lookup n).isSome then none else
  let cs := as.map fun (n, b) => one n b
  match (d.ctors.map (·.1)).filter fun n => !(as.map (·.1)).contains n with
  | [] => some (cs, none)
  -- the last one goes by its name
  | [n] => some (cs ++ [one n e], none)
  | _ => some (cs, some e)
def how : How where
  before _ _ := none
  given := given
  switch r c k as e := match as, k with
    | [], _ => some e
    | as, .mem x "tag" => do
      let (t, x) ← on r c x; let d ← c.data t
      if d.shape != .union then none else
      let (cs, e) ← tagCases c d as e
      some [.switch (.cast "there" x) cs e]
    | [([n], b)], k => do some [.ifS (← r c boolTy (.eqs k n)) b e]
    | as, k => do
      let (t, x) ← on r c k; let d ← c.data t
      if d.shape != .enum then none else
      some [.switch (.cast "there" x) (← as.mapM fun (ns, b) => do some (← ns.mapM (exStr wr c t), none, b)) (some e)]

end Leanto.Backend.Java.Tree
