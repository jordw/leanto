import Leanto.Backend.Go.GoModel
import Leanto.Backend.Known
import Leanto.Backend.Check.Same
import Leanto.Backend.TypeScript.TSTree
import Leanto.Backend.Typed.Ops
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
/-- A name like `x` that isn't in use, for what is no variable of the proved tree: `""`, which is no name, says so to `free`. -/
def _root_.Leanto.Backend.Tree.Cx.other (c : Cx) (l : List String) (x : String) : String := c.free ("" :: l) x
/-- A name that isn't in use, which then is. -/
def fresh (c : Cx) (x : String) : G String := fun s => let y := c.other s.taken x; some (y, { s with taken := y :: s.taken })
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
def rebuiltE : JE → Option JE
  | .obj fs [.mem p "head", y] => if fs = ["head", "tail"] then
      match (rebuiltE y).getD y with
      | .mem q "tail" => if (key p).isSome && key p == key q then some p else none
      | _ => none
    else none
  | _ => none
/-- (By recursion on the expression itself: the kernel works this out.) -/
def rebuilt (es : List JE) : Option JE := rebuiltE (.obj ["head", "tail"] es)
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
def exIndex1 (r' : Ty → JE → G X) (i : JE) : G X := match i with
  | .big n _ => if 0 ≤ n then pure (.int n.toNat) else G.none
  | i => do let x ← r' .nat i; pure (meth x "Int")
def exIndex (i : JE) : G X := exIndex1 (r c sure) i

/-- Go's `Eff` for `Typed.Ops` / `Typed.Expr`. -/
@[reducible] def goEff : Typed.Eff where
  M := G
  pure := Pure.pure
  fail := G.none
  bind := Bind.bind
  ofOpt := Tree.of

/-- Go's leaf operation builders for `Typed.exOp`. -/
@[reducible] def goOpWr : Typed.OpWr goEff String X where
  natBin r o a b := match o with
    | .natAdd => do let x ← r .nat a; let y ← r .nat b; pure (meth x "Add" [y])
    | .natSub => do let x ← r .nat a; let y ← r .nat b; pure (meth x "Sub" [y])
    | .natMul => do let x ← r .nat a; let y ← r .nat b; pure (meth x "Mul" [y])
    | .natDiv => do let x ← r .nat a; let y ← r .nat b; pure (meth x "Div" [y])
    | .natMod => do let x ← r .nat a; let y ← r .nat b; pure (meth x "Mod" [y])
    | .natLt => do let x ← r .nat a; let y ← r .nat b; pure (meth x "Lt" [y])
    | .natLe => do let x ← r .nat a; let y ← r .nat b; pure (meth x "Le" [y])
    | .natEq => do let x ← r .nat a; let y ← r .nat b; pure (.bin "==" x y)
    | _ => G.none
  intBin r o a b := match o with
    | .intAdd => do let x ← r .int a; let y ← r .int b; pure (meth x "Add" [y])
    | .intSub => do let x ← r .int a; let y ← r .int b; pure (meth x "Sub" [y])
    | .intMul => do let x ← r .int a; let y ← r .int b; pure (meth x "Mul" [y])
    | .intDiv => do let x ← r .int a; let y ← r .int b; pure (meth x "Div" [y])
    | .intMod => do let x ← r .int a; let y ← r .int b; pure (meth x "Mod" [y])
    | .intLt => do let x ← r .int a; let y ← r .int b; pure (meth x "Lt" [y])
    | .intLe => do let x ← r .int a; let y ← r .int b; pure (meth x "Le" [y])
    | .intEq => do let x ← r .int a; let y ← r .int b; pure (.bin "==" x y)
    | _ => G.none
  strEq r a b := do let x ← r .str a; let y ← r .str b; pure (.bin "==" x y)
  strLt r es := do let xs ← all r [.str, .str] es; pure (rt "StrLt" xs)
  strAppend x y := .bin "+" x y
  intOfNat r a := do let x ← r .nat a; pure (meth x "ToInt")
  intToNat x := meth x "ToNat"
  uLit w n := conv (uint w) (.int n)
  uCastU _ w x := conv (uint w) x
  uCastChar w x := conv (uint w) x
  uFromNat w x := if w == 64 then meth x "Low64" else conv (uint w) (meth x "Low64")
  checkUToNatWidth := false
  uToNat w x := rt "NatOf" [if w == 64 then x else conv "uint64" x]
  charToNat x := rt "NatOf" [conv "uint64" x]
  uBin r w o a b := match o with
    | .uAdd _ => do let x ← r (.u w) a; let y ← r (.u w) b; pure (.bin "+" (same (isConst a && isConst b) x) y)
    | .uSub _ => do let x ← r (.u w) a; let y ← r (.u w) b; pure (.bin "-" (same (isConst a && isConst b) x) y)
    | .uMul _ => do let x ← r (.u w) a; let y ← r (.u w) b; pure (.bin "*" (same (isConst a && isConst b) x) y)
    | .uXor _ => do let x ← r (.u w) a; let y ← r (.u w) b; pure (.bin "^" (same (isConst a && isConst b) x) y)
    | _ => G.none
  shrLeft r w a := do let x ← r (.u w) a; pure (same (isConst a) x)
  shrLit _ m := .int m
  shrMask w y := .bin "&" y (.int (w - 1))
  shrJoin _ x y := .bin ">>" x y
  strChars r c t es := if kindOf c t == some .chars then do let xs ← all r [.str] es; pure (rt "StrChars" xs) else G.none
  strOfChars r c es := if kindOf c (listOf .char) == some .chars then do let xs ← all r [listOf .char] es; pure (rt "StrOfChars" xs) else G.none
  natRepr x := meth x "String"
  charOfNat x := rt "CharOfNat" [x]
  arrEmpty := .obj "[]" []
  arrSize x := rt "Len" [x]
  arrGet r c a i := do
    let y ← exIndex1 r i
    let x ← do r (← of (ty c a)) a
    pure (.idx x y)
  arrSet r t u es := do let xs ← all r [t, .nat, u] es; pure (rt "SetAt" xs)
  arrPush r t u es := do let xs ← all r [t, u] es; pure (rt "Push" xs)
  arrAppend r t es := do let xs ← all r [t, t] es; pure (rt "Append" xs)
  arrSlice r t es := do let xs ← all r [t, .nat, .nat] es; pure (rt "Slice" xs)
  arrOfList r c u es := do
    let f := if kindOf c (listOf u) == some .chars then "SliceOfChars" else "OfList"
    let xs ← all r [listOf u] es; pure (rt f xs)
  arrToList r c t u es := match es with
    | [a] =>
      if kindOf c t == some .chars then do let x ← r (.arr u) a; pure (rt "CharsOf" [.dots x])
      else do let xs ← all r [.arr u] [a]; pure (rt "ToList" xs)
    | _ => G.none
  listRev r c t a := do
    let f := if kindOf c t == some .chars then "ReverseChars" else "Reverse"
    let xs ← all r [t] [a]; pure (rt f xs)
  listRevOnto r c t a b := do
    let f := if kindOf c t == some .chars then "ReverseCharsOnto" else "ReverseOnto"
    let xs ← all r [t, t] [a, b]; pure (rt f xs)

def exOp (t : Ty) (o : Op) (es : List JE) : G X := Typed.exOp goEff goOpWr (r c sure) c t o es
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

end Leanto.Backend.Go.Tree
