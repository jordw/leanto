import Leanto.Backend.Go.GoModel
import Leanto.Backend.Known
import Leanto.Backend.TypeScript.TSTree
/-!
# JavaScript trees to trees of Go

What GoPrint.lean writes, without the types that only Go's compiler looks at: `ex` for an expression, `sts` for statements.
These are total functions, so that what they write can be proved to mean what the tree of Leanto/Verification/JS.lean means.
`n` is fuel: more than a tree's depth is enough.

Go has no expression for a structure with some fields changed. A copy is made before the statement, and changed there: so an
expression comes with the statements that go before it (`G`).
-/
namespace Leanto.Backend.Go.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)
open Check.Read Leanto.Backend.Tree

/-- What is known: of a value whose constructor is, the variable that holds it as that constructor's structure. -/
abbrev Cx := Backend.Tree.Cx String

/-! ## What is written before a statement -/

structure Out where
  /-- the names in use -/
  taken : List String
  before : List S := []
abbrev G := StateT Out Option
def G.none {α} : G α := fun _ => Option.none
def of {α} (x : Option α) : G α := fun s => x.map (·, s)
/-- A name that isn't in use, which then is. -/
def fresh (c : Cx) (x : String) : G String := fun s => let y := c.free s.taken x; some (y, { s with taken := y :: s.taken })
def put (ss : List S) : G Unit := fun s => some ((), { s with before := s.before ++ ss })

/-! ## Expressions -/

def rt (f : String) (es : List X) : X := .call (.id ("rt." ++ f)) es
def conv (t : String) (e : X) : X := .call (.id t) [e]
def meth (e : X) (m : String) (es : List X := []) : X := .call (.mem e m) es
def uint (w : Nat) : String := "uint" ++ toString w
def int (i : Int) : X := if i < 0 then .un "-" (.int i.natAbs) else .int i.natAbs
def runeOf (n : Nat) : X := if 32 ≤ n ∧ n < 127 then .chr n else conv "rune" (.int n)
/-- The structure of constructor `k`. -/
def Cx.ctor (c : Cx) (d : Data) (k : String) : String := d.base ++ c.variant k
def sign (o : Cmp) (no : Bool) : String :=
  match o, no with | .eq, false => "==" | .eq, true => "!=" | .lt, false => "<" | .lt, true => ">=" | .le, false => "<=" | .le, true => ">"
/-- What Go's compiler works out itself. -/
def isConst : JE → Bool
  | .num .. | .prim (.uOfNat _) [.big ..] => true
  | .prim (.uAdd _) [a, b] | .prim (.uSub _) [a, b] | .prim (.uMul _) [a, b] | .prim (.uXor _) [a, b] | .prim (.uShr _) [a, b] => isConst a && isConst b
  | _ => false
/-- The list made of the head and the tail of one list `e` is `e`. -/
def rebuilt : List JE → Option JE
  | [.mem p "head", y] =>
    let ys := match y with | .obj fs ys => if fs = ["head", "tail"] then rebuilt ys else none | _ => none
    match ys.getD y with
    | .mem q "tail" => if (key p).isSome && key p == key q then some p else none
    | _ => none
  | _ => none
/-- The value most of whose fields a structure's are, if there is one. -/
def copyOf (fs : List String) (es : List JE) : Option JE :=
  es.findSome? fun
    | .mem e _ =>
      let n := (fs.zip es).countP fun (f, e') => match e' with
        | .mem e'' g => f == g && (key e).isSome && key e == key e''
        | _ => false
      if 2 ≤ n ∧ es.length ≤ 2 * n then some e else none
    | _ => none
/-- What a name for the value at `e` is like. -/
def Cx.hint (c : Cx) : JE → String
  | .var x => ((c.vars.lookup x).map (·.1)).getD x
  | .mem _ f => uncap (camel f)
  | .idx .. => "part"
  | _ => "x"

/-- `r c sure t e`: the tree of `e`, a value of type `t`. `sure`: `e` is worked out whenever the statement is, so that what it needs
can go before it. -/
abbrev Rec := Cx → Bool → Ty → JE → G X
/-- Expressions of the types `ts`. -/
def all (r : Ty → JE → G X) : List Ty → List JE → G (List X)
  | [], [] => pure []
  | t :: ts, e :: es => do let x ← r t e; let xs ← all r ts es; pure (x :: xs)
  | _, _ => G.none
section
variable (r : Rec) (c : Cx) (sure : Bool)

def kindOf (t : Ty) : Option Kind := (c.data t).map (·.kind)
def on (e : JE) : G X := do r c sure (← of (ty c e)) e
def orNot (no : Bool) (x : X) : X := if no then .un "!" x else x
/-- `e`, whose field is read: Go follows a pointer to a structure itself. -/
def operand (e : JE) : G X := match e with
  | .mem o _ => if (ty c o).bind (kindOf c) == some .opt && ((ty c e).bind c.data).any (fun d => d.shape == .struct || d.shape == .pair) then on r c sure o
    else on r c sure e
  | e => on r c sure e
def arith (o : String) (t : Ty) (a b : JE) : G X := do let x ← r c sure t a; let y ← r c sure t b; pure (.bin o x y)
def calls (m : String) (t : Ty) (a b : JE) : G X := do let x ← r c sure t a; let y ← r c sure t b; pure (meth x m [y])
def isNum : JE → Bool | .num .. => true | _ => false
/-- Whether `uint64` has every value. -/
def narrow : Ty → Bool | .char => true | .u w => decide (w ≤ 64) | _ => false
/-- One of two characters, or numbers of fixed width; `wide`: as `uint64`, for they are of two types. -/
def exNum (t : Ty) (wide : Bool) (e : JE) : G X := match e with
  | .num n _ => if wide then (if n < 2 ^ 64 then pure (.int n) else G.none) else pure (if t == .char then runeOf n else .int n)
  | e => do
    let x ← r c sure t e
    if wide && t != .u 64 then (if narrow t then pure (conv "uint64" x) else G.none) else pure x
/-- Whether `e` is of type `t`, or a number that it holds. -/
def fits (t : Ty) : JE → Bool
  | .num n _ => match t with | .u w => decide (n < 2 ^ w) | .char => decide (n < 2 ^ 31) | _ => false
  | e => decide (ty c e = some t)
def exCmp (o : Cmp) (no : Bool) (a b : JE) : G X := match a, b with
  | .num n _, .num m _ => if n < 2 ^ 64 ∧ m < 2 ^ 64 then pure (.bin (sign o no) (conv "uint64" (.int n)) (.int m)) else G.none
  | a, b => do
    let t ← of (ty c (if isNum a then b else a))
    let same := fits c t a && fits c t b
    let tb := if isNum a || isNum b then t else ((ty c b).getD t)
    let x ← exNum r c sure t (!same) a; let y ← exNum r c sure tb (!same) b
    pure (.bin (sign o no) x y)
def exNull (e : JE) (no : Bool) : G X := do
  let t ← of (ty c e); let d ← of (c.data t)
  if d.kind == .chars then do let x ← operand r c sure e; pure (orNot no (meth x "IsEmpty"))
  else if d.shape == .nul then do let x ← r c sure t e; pure (.bin (if no then "!=" else "==") x (.id "nil"))
  else G.none
def exStr (t : Ty) (s : String) : G X := match t with
  | .str => pure (.str s)
  | t => do let d ← of (c.data t); if d.shape == .enum && (d.ctors.lookup s).isSome then pure (.id (c.ctor d s)) else G.none
/-- The fields `ts` at `es`. -/
def exFields (ts : List (String × Ty)) (es : List JE) : G (List (String × X)) := do
  let xs ← all (r c sure) (ts.map (·.2)) es; pure ((ts.map (c.field ·.1)).zip xs)
/-- Whether what a field is given isn't what it is in `e`. -/
def isNew (e : JE) : String × JE → Bool
  | (f, .mem e' g) => !(f == g && key e == key e')
  | _ => true
/-- `y := e`, and then `y.f = …` for each of the others. -/
def exCopy (t : Ty) (ts : List (String × Ty)) (fs : List String) (es : List JE) (e : JE) : G X := do
  let new := (fs.zip es).filter (isNew e)
  if new.isEmpty then r c sure t e else do
    let x ← r c sure t e
    let ys ← all (r c sure) (new.map fun (f, _) => (ts.lookup f).getD .nat) (new.map (·.2))
    let y ← fresh c (c.hint e)
    put (.decl y "" (some x) :: ((new.map (·.1)).zip ys).map fun (f, x) => .setF y (c.field f) x)
    pure (.id y)
/-- The characters of a list that is written out. -/
def spelled : JE → Option (List JE)
  | .null => some []
  | .obj fs [x, l] => if fs = ["head", "tail"] then (spelled l).map (x :: ·) else none
  | _ => none
def exObj (t : Ty) (fs : List String) (es : List JE) : G X := do
  let d ← of (c.data t)
  match d.kind, d.shape, d.ctors with
  | .opt, _, [_, (_, [(f, u)])] => if fs != [f] then G.none else match es with
    | [.mem o g] => if ty c o == some t && f == g then r c sure t o else do let x ← r c sure u (.mem o g); pure (rt "Some" [x])
    | [e] => do let x ← r c sure u e; pure (rt "Some" [x])
    | _ => G.none
  | .chars, _, [_, (_, ts)] => if fs != ts.map (·.1) then G.none else match rebuilt es, es with
    | some e, _ => r c sure t e
    | none, [x, y] => match spelled y with
      | some ys => do let xs ← all (r c sure) ((x :: ys).map fun _ => .char) (x :: ys); pure (rt "CharsOf" xs)
      | none => do let xs ← all (r c sure) [.char, t] [x, y]; pure (rt "ConsChar" xs)
    | _, _ => G.none
  | .list, _, [_, (_, ts)] => if fs != ts.map (·.1) then G.none else match rebuilt es with
    | some e => r c sure t e
    | none => do let xs ← all (r c sure) (ts.map (·.2)) es; pure (rt "Cons" xs)
  | .map, _, [_, (_, ts)] => if fs != ts.map (·.1) then G.none else do let xs ← exFields r c sure ts es; pure (.un "&" (.obj d.base xs))
  | _, .struct, [(_, ts)] => if fs != ts.map (·.1) then G.none else
    match if sure then copyOf fs es else none with
    | some e => if ty c e == some t && (key e).isSome && es.length == ts.length then exCopy r c sure t ts fs es e else do let xs ← exFields r c sure ts es; pure (.obj d.base xs)
    | none => do let xs ← exFields r c sure ts es; pure (.obj d.base xs)
  | _, .union, _ => match es with
    | .str k :: es => do
      let ts ← of (d.ctors.lookup k)
      if fs == "tag" :: ts.map (·.1) then do let xs ← exFields r c sure ts es; pure (.obj (c.ctor d k) xs) else G.none
    | _ => G.none
  | _, _, _ => G.none
def exTuple (t : Ty) (es : List JE) : G X := do
  let d ← of (c.data t)
  match d.shape, d.ctors with
  | .pair, [(_, ts)] => do let xs ← all (r c sure) (ts.map (·.2)) es; pure (rt "PairOf" xs)
  | _, _ => G.none
def exMem (e : JE) (f : String) : G X := do
  let t ← of (ty c e); let d ← of (c.data t)
  match d.kind with
  | .opt => do let x ← r c sure t e; pure (.un "*" x)
  | .chars => do let x ← operand r c sure e; pure (meth x (c.field f))
  | _ => match d.shape with
    | .union => match c.known t d e with
      | some (_, some y) => pure (.mem (.id y) (c.field f))
      | some (k, none) => do let x ← operand r c sure e; pure (.mem (.cast (c.ctor d k) x) (c.field f))
      | none => G.none
    | _ => do let x ← operand r c sure e; pure (.mem x (c.field f))
def exIdx (e : JE) (i : Nat) : G X := do let x ← operand r c sure e; pure (.mem x (if i == 0 then "A" else "B"))
/-- Whether constructor `s` made `e`, or not. -/
def exTag (e : JE) (s : String) (no : Bool) : G X := do
  let t ← of (ty c e); let d ← of (c.data t)
  if d.shape != .union || (d.ctors.lookup s).isNone then G.none else
  match c.known t d e with
  -- (what is written of `e` isn't needed: that it can be says that `e` has a value of its type)
  | some (k, _) => do let _ ← r c false t e; pure (orNot no (.id (if k == s then "true" else "false")))
  | none => do let x ← r c sure t e; pure (orNot no (.isA x [c.ctor d s] none))
def exIs (e : JE) (s : String) (no : Bool) : G X := do
  let t ← of (ty c e); let x ← r c sure t e; let y ← exStr c t s; pure (.bin (if no then "!=" else "==") x y)
def exNot (e : JE) : G X := match e with
  | .isNull e => exNull r c sure e true
  | .eqs (.mem e "tag") s => exTag r c sure e s true
  | .eqs e s => exIs r c sure e s true
  | .ncmp o a b => exCmp r c sure o true a b
  | .prim .natEq [a, b] => arith r c sure "!=" .nat a b
  | .prim .intEq [a, b] => arith r c sure "!=" .int a b
  | .prim .strEq [a, b] => arith r c sure "!=" .str a b
  -- of whole numbers, `<` and `>=` are each other's opposite (the operands change places)
  | .prim .natLt [a, b] => calls r c sure "Le" .nat b a
  | .prim .intLt [a, b] => calls r c sure "Le" .int b a
  | .prim .natLe [a, b] => calls r c sure "Lt" .nat b a
  | .prim .intLe [a, b] => calls r c sure "Lt" .int b a
  | e => do let x ← r c sure boolTy e; pure (.un "!" x)
def same (k : Bool) (x : X) : X := if k then rt "Same" [x] else x
def exWrap (w : Nat) (o : String) (a b : JE) : G X := do
  let x ← r c sure (.u w) a; let y ← r c sure (.u w) b; pure (.bin o (same (isConst a && isConst b) x) y)
def exOfNat (w : Nat) (e : JE) : G X := match e with
  | .big n _ => pure (conv (uint w) (.int (n.toNat % 2 ^ w)))
  | .prim .charToNat [a] => do let x ← r c sure .char a; pure (conv (uint w) x)
  | .prim (.uToNat v) [a] => do let x ← r c sure (.u v) a; pure (conv (uint w) x)
  | a => do let x ← r c sure .nat a; pure (if w == 64 then meth x "Low64" else conv (uint w) (meth x "Low64"))
/-- What a number of `w` bits is shifted by. -/
def exBy (w : Nat) (b : JE) : G X := match b with
  | .prim (.uOfNat v) [.big n _] => if v = w then pure (.int (n.toNat % 2 ^ w % w)) else G.none
  | b => do let y ← r c sure (.u w) b; pure (.bin "&" y (.int (w - 1)))
def exShr (w : Nat) (a b : JE) : G X := do let x ← r c sure (.u w) a; let y ← exBy r c sure w b; pure (.bin ">>" (same (isConst a) x) y)
def exIndex (i : JE) : G X := match i with
  | .big n _ => if 0 ≤ n then pure (.int n.toNat) else G.none
  | i => do let x ← r c sure .nat i; pure (meth x "Int")
def exOp (t : Ty) (o : Op) (es : List JE) : G X :=
  let fn (f : String) (ts : List Ty) (es : List JE) : G X := do let xs ← all (r c sure) ts es; pure (rt f xs)
  let isChars (t : Ty) : Bool := kindOf c t == some .chars
  match o, es with
  | .natAdd, [a, b] => calls r c sure "Add" .nat a b | .intAdd, [a, b] => calls r c sure "Add" .int a b
  | .natSub, [a, b] => calls r c sure "Sub" .nat a b | .intSub, [a, b] => calls r c sure "Sub" .int a b
  | .natMul, [a, b] => calls r c sure "Mul" .nat a b | .intMul, [a, b] => calls r c sure "Mul" .int a b
  | .natDiv, [a, b] => calls r c sure "Div" .nat a b | .intDiv, [a, b] => calls r c sure "Div" .int a b
  | .natMod, [a, b] => calls r c sure "Mod" .nat a b | .intMod, [a, b] => calls r c sure "Mod" .int a b
  | .natLt, [a, b] => calls r c sure "Lt" .nat a b | .intLt, [a, b] => calls r c sure "Lt" .int a b
  | .natLe, [a, b] => calls r c sure "Le" .nat a b | .intLe, [a, b] => calls r c sure "Le" .int a b
  | .natEq, [a, b] => arith r c sure "==" .nat a b | .intEq, [a, b] => arith r c sure "==" .int a b
  | .strEq, [a, b] => arith r c sure "==" .str a b
  | .intOfNat, [a] => do let x ← r c sure .nat a; pure (meth x "ToInt")
  | .intToNat, [a] => do let x ← r c sure .int a; pure (meth x "ToNat")
  | .uOfNat w, [a] => if ToJS.width w then exOfNat r c sure w a else G.none
  | .uToNat w, [a] => do let x ← r c sure (.u w) a; pure (rt "NatOf" [if w == 64 then x else conv "uint64" x])
  | .charToNat, [a] => do let x ← r c sure .char a; pure (rt "NatOf" [conv "uint64" x])
  | .uAdd w, [a, b] => exWrap r c sure w "+" a b
  | .uSub w, [a, b] => exWrap r c sure w "-" a b
  | .uMul w, [a, b] => exWrap r c sure w "*" a b
  | .uXor w, [a, b] => exWrap r c sure w "^" a b
  | .uShr w, [a, b] => if ToJS.width w then exShr r c sure w a b else G.none
  | .strLt, es => fn "StrLt" [.str, .str] es
  | .strAppend, [a, b] => arith r c sure "+" .str a b
  | .strChars, es => if isChars t then fn "StrChars" [.str] es else G.none
  | .strOfChars, es => if isChars (listOf .char) then fn "StrOfChars" [listOf .char] es else G.none
  | .natRepr, [a] => do let x ← r c sure .nat a; pure (meth x "String")
  | .charOfNat, es => fn "CharOfNat" [.nat] es
  | .arrEmpty _, [] => pure (.obj "[]" [])
  | .arrSize, [a] => do let u ← of ((ty c a).bind arrOf); fn "Len" [.arr u] [a]
  | .arrGet, [a, i] => do let y ← exIndex r c sure i; let x ← on r c sure a; pure (.idx x y)
  | .arrSet, es => do fn "SetAt" [t, .nat, ← of (arrOf t)] es
  | .arrPush, es => do fn "Push" [t, ← of (arrOf t)] es
  | .arrAppend, es => if (arrOf t).isSome then fn "Append" [t, t] es else G.none
  | .arrSlice, es => if (arrOf t).isSome then fn "Slice" [t, .nat, .nat] es else G.none
  | .listRevAppend, [a, b] => let f := if isChars t then "ReverseChars" else "Reverse"
    if (elemOf c t).isNone then G.none else if b matches .null then fn f [t] [a] else fn (f ++ "Onto") [t, t] [a, b]
  | .arrOfList, es => do
    let u ← of (arrOf t)
    if elemOf c (listOf u) = some u then fn (if isChars (listOf u) then "SliceOfChars" else "OfList") [listOf u] es else G.none
  | .arrToList, [a] => do
    let u ← of (elemOf c t)
    if isChars t then do let x ← r c sure (.arr u) a; pure (rt "CharsOf" [.dots x]) else fn "ToList" [.arr u] [a]
  | _, _ => G.none
def exForm (t : Ty) (e : JE) : G X := match e with
  | .var x => if c.unset.contains x then G.none else of ((c.vars.lookup x).map fun y => .id y.1)
  | .big i true => if i < 0 then G.none else pure (if i.toNat < 2 ^ 64 then rt "NatOf" [int i] else rt "NatFromString" [.str (toString i)])
  | .big i false => pure (if -(2 ^ 63) ≤ i ∧ i < 2 ^ 63 then rt "IntOf" [int i] else rt "IntFromString" [.str (toString i)])
  | .num n _ => if n.isValidChar then pure (runeOf n) else G.none
  | .str s => exStr c t s
  | .bool b => pure (.id (if b then "true" else "false"))
  | .null => do let d ← of (c.data t); if d.shape != .nul then G.none else pure (if d.kind == .chars then .obj "rt.Chars" [] else .id "nil")
  | .obj fs es => exObj r c sure t fs es
  | .arr es => exTuple r c sure t es
  | .mem e f => exMem r c sure e f
  | .idx e i => exIdx r c sure e i
  | .isNull e => exNull r c sure e false
  | .eqs (.mem e "tag") s => exTag r c sure e s false
  | .eqs e s => exIs r c sure e s false
  | .ncmp o a b => exCmp r c sure o false a b
  | .not e => exNot r c sure e
  | .and a b => do let x ← r c sure boolTy a; let y ← r (c.learn true a) false boolTy b; pure (.bin "&&" x y)
  | .or a b => do let x ← r c sure boolTy a; let y ← r (c.learn false a) false boolTy b; pure (.bin "||" x y)
  | .call f es => do let g ← of (c.fns.lookup f); let s ← of (c.sigs.lookup f); let xs ← all (r c sure) s.1 es; pure (.call (.id g) xs)
  | .host (.var f) _ es => if c.unset.contains f then G.none else do
    let (y, t) ← of (c.vars.lookup f)
    let xs ← all (r c sure) t.uncurry.1 es
    let x := X.call (.id y) xs
    -- what the host gave is checked
    pure (match t.uncurry.2 with | .str => rt "HostStr" [x] | .char => rt "HostChar" [x] | _ => x)
  | .host .. | .cond .. | .spread .. => G.none
  | .prim o es => exOp r c sure t o es
end
def ex : Nat → Rec
  | 0 => fun _ _ _ _ => G.none
  | n + 1 => fun c sure t e => if loose e || decide (ty c e = some t) then exForm (ex n) c sure t e else G.none

/-! ## Statements -/

mutual
/-- Whether `e` mentions the variable `x`. -/
def uses (x : String) : X → Bool
  | .id y => y == x
  | .int .. | .chr _ | .str _ | .sym _ => false
  | .un _ e | .mem e _ | .cast _ e | .isNull e | .dots e | .kw _ e | .isA e _ _ => uses x e
  | .bin _ a b | .idx a b => uses x a || uses x b
  | .cond a b c | .slice a b c => uses x a || uses x b || uses x c
  | .call f es => uses x f || usesL x es
  | .tup es | .arr es | .new _ es => usesL x es
  | .obj _ fs => usesF x fs
def usesL (x : String) : List X → Bool | [] => false | e :: es => uses x e || usesL x es
def usesF (x : String) : List (String × X) → Bool | [] => false | (_, e) :: es => uses x e || usesF x es
end
mutual
def uses1 (x : String) : S → Bool
  | .decl _ _ (some e) | .set _ e | .ret e | .run e => uses x e
  | .setF y _ e => y == x || uses x e
  | .decl _ _ none | .cont => false
  | .block b | .loop b => usesS x b
  | .ifS q a b => uses x q || usesS x a || usesS x b
  | .switch e cs none => uses x e || usesC x cs
  | .switch e cs (some d) => uses x e || usesC x cs || usesS x d
def usesS (x : String) : List S → Bool | [] => false | s :: ss => uses1 x s || usesS x ss
def usesC (x : String) : List (List X × Option String × List S) → Bool | [] => false | (_, _, b) :: cs => usesS x b || usesC x cs
end
mutual
def sameS : S → S → Bool
  | .decl x _ e, .decl y _ f => x == y && e == f
  | .set x e, .set y f => x == y && e == f
  | .setF x f e, .setF y g e' => x == y && f == g && e == e'
  | .ret e, .ret f | .run e, .run f => e == f
  | .cont, .cont => true
  | .block a, .block b | .loop a, .loop b => sameSs a b
  | .ifS p a b, .ifS q a' b' => p == q && sameSs a a' && sameSs b b'
  | .switch e cs none, .switch f cs' none => e == f && sameCs cs cs'
  | .switch e cs (some d), .switch f cs' (some d') => e == f && sameCs cs cs' && sameSs d d'
  | _, _ => false
/-- One text, but for types. -/
def sameSs : List S → List S → Bool
  | [], [] => true
  | a :: as, b :: bs => sameS a b && sameSs as bs
  | _, _ => false
def sameCs : List (List X × Option String × List S) → List (List X × Option String × List S) → Bool
  | [], [] => true
  | (ls, _, a) :: as, (ks, _, b) :: bs => ls == ks && sameSs a b && sameCs as bs
  | _, _ => false
end

/-- The names that some statements declare, not inside anything. -/
def declared (ss : List S) : List String := ss.filterMap fun | .decl x _ _ => if x == "_" then none else some x | _ => none
/-- Some statements, then others: a block only if both declare some name. -/
def sequence (a b : List S) : List S := if (declared a).any (declared b).contains then .block a :: b else a ++ b
/-- What `p` writes goes after what it needs. -/
def written (c : Cx) (p : G (List S)) : Option (List S) := (p { taken := c.taken }).map fun (ss, o) => o.before ++ ss

/-- Statements in a function that returns a `t`; whether they end a loop's body. -/
abbrev Go := Cx → Bool → List JS → Option (List S)
section
variable (t : Ty) (r : Rec) (go : Go)
/-- `b`, where the values at `es` whose constructors `c'` knows and `c` doesn't get names, if they are used. -/
def settle (c : Cx) (last : Bool) (b : List JS) : Cx → List (List String) → List JE → Option (List S)
  | c', _, [] => go c' last b
  | c', seen, e :: es => match key e, (ty c e) with
    | some p, some t => match c.data t with
      | some d => if seen.contains p || d.shape != .union || (c.known t d e).isSome then settle c last b c' (p :: seen) es else match c'.known t d e with
        | none => settle c last b c' (p :: seen) es
        | some (k, _) =>
          let y := c'.free c'.taken (c.hint e)
          do
            let ss ← settle c last b { c' with facts := (p, t, k, some y) :: c'.facts, taken := y :: c'.taken } (p :: seen) es
            if usesS y ss then do
              let (x, _) ← r c' false t e { taken := c'.taken }
              some (.decl y "" (some (.cast (c.ctor d k) x)) :: ss)
            else some ss
      | none => settle c last b c' seen es
    | _, _ => settle c last b c' seen es
/-- `b` where each of the tests `qs` came out as said. -/
def assuming (c : Cx) (last : Bool) (qs : List (Bool × JE)) (b : List JS) : Option (List S) :=
  let c' := qs.foldl (fun c (v, q) => c.learn v q) c
  settle r go c last b c' [] (qs.flatMap fun (v, q) => let s := says v q; (s.1 ++ s.2).map (·.1))
/-- `if q { a } else { b }`; a value whose constructor `q` tests is named as that constructor's. -/
def test (c : Cx) (q : JE) (a : List JS) (b : List S) : G S := do
  let plain : G S := do
    let x ← r c true boolTy q
    let taken := (← get).taken
    let a ← of (assuming r go { c with taken } false [(true, q)] a)
    pure (.ifS x a b)
  match q with
  | .eqs (.mem e "tag") n =>
    let t ← of (ty c e); let d ← of (c.data t); let p ← of (key e)
    if (c.known t d e).isSome then plain else do
      let y := c.free c.taken (c.hint e)
      let x ← r c false t e
      let a ← of (go { c with facts := (p, t, n, some y) :: c.facts, taken := y :: c.taken } false a)
      pure (.block [.ifS (.isA x [c.ctor d n] (if usesS y a then some y else none)) a b])
  | _ => plain
/-- `mayUse`: the statements after a declaration, and a mention of the variable if they have none. -/
def mention (y : String) (ss : List S) : List S := if usesS y ss then ss else .decl "_" "" (some (.id y)) :: ss
/-- What a case is for, what it does, and whether it uses the value's name. -/
abbrev Arm := List String × List S × Bool
def merge (as : List Arm) : List Arm := as.foldl (init := []) fun gs (ns, b, used) =>
  if !used && gs.any (fun g => !g.2.2 && sameSs g.2.1 b) then gs.map fun g => if !g.2.2 && sameSs g.2.1 b then (g.1 ++ ns, g.2) else g
  else gs ++ [(ns, b, used)]
def stSwitch (c : Cx) (last : Bool) (k : JE) (cs : List (String × List JS)) (d : List JS) (rest : List JS) : G (List S) := do
  let (e, tagged) := match k with | .mem e "tag" => (e, true) | k => (k, false)
  let kt ← of (ty c e); let data ← of (c.data kt)
  let x ← r c true kt e
  let c := { c with taken := (← get).taken }
  let y := c.free c.taken (c.hint e)
  let c' := if tagged then { c with taken := y :: c.taken } else c
  let dl ← of (assuming r go c' false (cs.map fun (n, _) => (false, .eqs k n)) d)
  let arms ← of (cs.mapM fun (n, b) => if tagged then do
      let p ← key e
      let ss ← go { c' with facts := (p, kt, n, some y) :: c'.facts } false b
      some ([n], ss, usesS y ss)
    else do some ([n], ← go c false b, false))
  let arms := arms.filter fun (_, ss, used) => used || !sameSs ss dl
  let more ← of (go c last rest)
  match arms, cs.filter (fun (n, _) => arms.any (·.1 == [n])) with
  | [], _ => pure (sequence dl more)
  | [_], (n, b) :: _ =>
    if TypeScript.leaves b && rest.isEmpty then do let s ← test r go c (.eqs k n) b []; pure (s :: dl)
    else do let s ← test r go c (.eqs k n) b dl; pure (s :: more)
  | _, _ =>
    let named := arms.any (·.2.2)
    let body (ss : List S) : List S := if named then .decl y "" (some x) :: ss else ss
    pure (.switch x ((merge arms).map fun (ns, ss, _) => (ns.map fun n => .id (c.ctor data n), none, body ss)) (some (body dl)) :: more)
end
/-- The rest, once a statement's own expressions are written. -/
def rest (c : Cx) (go : Cx → Option (List S)) : G (List S) := do of (go { c with taken := (← get).taken })
def sts : Nat → Ty → Go
  | 0, _, _, _, _ => none
  | n + 1, t, c, last, b => match b with
    | [] => some []
    | .const x u e :: b => written c do
      let s ← ex n c true u e
      let y ← of (c.vars.lookup x)
      let ss ← rest c fun c => sts n t { c with vars := (x, y.1, u) :: c.vars, unset := c.unset.filter (· != x) } last b
      pure (if usesS y.1 ss then .decl y.1 "" (some s) :: ss else .decl "_" "" (some s) :: ss)
    | .decl x u :: .block a :: b => do
      let y ← c.vars.lookup x
      let c := { c with vars := (x, y.1, u) :: c.vars, unset := x :: c.unset }
      let a ← sts n t c false a
      let b ← sts n t { c with unset := c.unset.filter (· != x) } last b
      some (.decl y.1 "" none :: sequence a (mention y.1 b))
    | .decl .. :: _ => none
    | .set x e :: b => written c do
      let y ← of (c.vars.lookup x)
      let s ← ex n c true y.2 e
      let ss ← rest c fun c => sts n t (c.forget x) last b
      pure (if s == .id y.1 then ss else .set y.1 s :: ss)
    | .ret e :: _ => written c do let s ← ex n c true t e; pure [.ret s]
    | .cont :: _ => some (if last then [] else [.cont])
    | .block a :: b => do some (sequence (← sts n t c false a) (← sts n t c last b))
    | .ifS q a [] :: b => written c do
      let s ← test (ex n) (sts n t) c q a []
      let more ← rest c fun c => if TypeScript.leaves a then assuming (ex n) (sts n t) c last [(false, q)] b else sts n t c last b
      pure (s :: more)
    | .ifS q a a' :: b => written c do
      let a' ← of (assuming (ex n) (sts n t) c false [(false, q)] a')
      let s ← test (ex n) (sts n t) c q a a'
      let more ← rest c fun c => sts n t c last b
      pure (s :: more)
    | .switch k cs d :: b => written c (stSwitch (ex n) (sts n t) c last k cs d b)

/-- A function's body; `c` has the names and the types of all its variables. -/
def fn (fuel : Nat) (c : Cx) (name : String) (f : JFn) (ts : List Ty) (r : Ty) : Option Fun := do
  let ps ← f.params.mapM fun x => (c.vars.lookup x).map (·.1)
  let c := { c with vars := (f.params.zip (ps.zip ts)) ++ c.vars, unset := (c.vars.map (·.1)).filter (!f.params.contains ·) }
  let b ← sts fuel r c f.loop f.body
  some ⟨name, ps.map (·, ""), if f.loop then [.loop b] else b⟩

end Leanto.Backend.Go.Tree
