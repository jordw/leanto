import Leanto.Backend.Rust.RustAgree
import Leanto.Backend.TypeScript.TSTree
import Leanto.Backend.Data
/-!
# JavaScript trees to trees of Rust

What RustPrint.lean writes, without references and copies (RustAgree.lean): `ex` for an expression, `sts` for statements.
These are total functions, so that what they write can be proved to mean what the tree of Leanto/Verification/JS.lean means.
`n` is fuel: more than a tree's depth is enough.
-/
namespace Leanto.Backend.Rust.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)
open Read

/-! ## Names and types -/

/-- What names are, and what is known where an expression is. -/
structure Cx where
  types : List (String × Data)
  sigs : Sigs
  /-- the functions' names, and those of fields and constructors -/
  fns : List (String × String)
  field : String → String
  variant : String → String
  /-- `x`, or `x2`, …: one that isn't in the list -/
  free : List String → String → String
  /-- the variables: in the tree, in Rust, and their types -/
  vars : List (String × String × Ty) := []
  /-- the names in use -/
  taken : List String := []
  /-- variables that have no value yet -/
  unset : List String := []
  /-- the type and the constructor of the value at a path, and the names that a pattern gave its fields -/
  facts : List (List String × Ty × String × Option (List (String × String))) := []
  /-- constructors that the value at a path hasn't, which is of that type -/
  nots : List (List String × Ty × String) := []

/-- `x.f.g`, the last first. -/
def key : JE → Option (List String)
  | .var x => some [x]
  | .mem e f => (key e).map (f :: ·)
  | .idx e i => (key e).map (toString i :: ·)
  | _ => none

/-- `x` is declared; one that will be, when it has its value, is in `unset` alone. -/
def Cx.has (c : Cx) (x : String) : Bool := (c.vars.lookup x).isSome || c.unset.contains x
def Cx.data (c : Cx) : Ty → Option Data | .data l => c.types.lookup l | _ => none
/-- The constructor that the value at `e`, of type `t`, is known to have. -/
def Cx.known (c : Cx) (t : Ty) (d : Data) (e : JE) : Option (String × Option (List (String × String))) := do
  let k ← key e
  match c.facts.find? fun f => decide (f.1 = k) with
  | some f => if f.2.1 = t then some f.2.2 else none
  | none => match d.ctors.filter fun (n, _) => !c.nots.any fun f => decide (f = (k, t, n)) with
    | [(n, _)] => some (n, none)
    | _ => none
def listOf (t : Ty) : Ty := .data ("List<" ++ t.key ++ ">")
/-- What a list holds. -/
def elemOf (c : Cx) (t : Ty) : Option Ty := do
  let d ← c.data t
  if d.kind == .list then match d.ctors with | [_, (_, (_, t) :: _)] => some t | _ => none else none
def arrOf : Ty → Option Ty | .arr t => some t | _ => none

/-- What `e` being `b` says of constructors: those that values have, and have not. -/
def says (b : Bool) : JE → List (JE × String) × List (JE × String)
  | .not e => says (!b) e
  | .eqs (.mem e "tag") s => if b then ([(e, s)], []) else ([], [(e, s)])
  | .and x y => if b then ((says b x).1 ++ (says b y).1, (says b x).2 ++ (says b y).2) else ([], [])
  | .or x y => if b then ([], []) else ((says b x).1 ++ (says b y).1, (says b x).2 ++ (says b y).2)
  | _ => ([], [])
/-- `x` has a new value. -/
def Cx.forget (c : Cx) (x : String) : Cx :=
  let other (k : List String) : Bool := k.getLast? != some x
  { c with unset := c.unset.filter (· != x), facts := c.facts.filter (other ·.1), nots := c.nots.filter (other ·.1) }

/-- The type of `e`, if it is known without knowing what it is for. -/
def ty (c : Cx) (e : JE) : Option Ty :=
  match e with
  | .var x => (c.vars.lookup x).map (·.2)
  | .big _ nat => some (if nat then .nat else .int)
  | .num .. => some .char
  | .mem e f => do
    let t ← ty c e
    let d ← c.data t
    let ts : List (String × List (String × Ty)) := match c.known t d e with | some (k, _) => d.ctors.filter (·.1 == k) | none => d.ctors
    match ts.filterMap fun (_, fs) => fs.lookup f with
    | t :: r => if r.all (· == t) then some t else none
    | [] => none
  | .idx e i => do match (← c.data (← ty c e)).ctors with | [(_, fs)] => (fs[i]?).map (·.2) | _ => none
  | .call f _ => (c.sigs.lookup f).map (·.2)
  | .host f _ _ => do some (← ty c f).uncurry.2
  | .bool _ | .not _ | .and .. | .or .. | .isNull _ | .eqs .. | .ncmp .. => some boolTy
  | .cond _ a b => match ty c a with | some t => some t | none => ty c b
  | .spread e _ _ => ty c e
  | .str _ | .obj .. | .arr _ | .null => none
  | .prim o es => match o with
    | .natAdd | .natSub | .natMul | .natDiv | .natMod | .intToNat | .uToNat _ | .charToNat | .arrSize => some .nat
    | .intAdd | .intSub | .intMul | .intDiv | .intMod | .intOfNat => some .int
    | .uOfNat w | .uAdd w | .uSub w | .uMul w | .uXor w | .uShr w => some (.u w)
    | .strAppend | .strOfChars | .natRepr => some .str
    | .strChars => some (listOf .char)
    | .charOfNat => some .char
    | .arrEmpty t => some (.arr t)
    | .arrGet => match es with | a :: _ => (ty c a).bind arrOf | [] => none
    | .arrSet | .arrPush | .arrAppend | .arrSlice | .listRevAppend => match es with | a :: _ => ty c a | [] => none
    | .arrOfList => match es with | a :: _ => (ty c a).bind (elemOf c) |>.map .arr | [] => none
    | .arrToList => match es with | a :: _ => (ty c a).bind arrOf |>.map listOf | [] => none
    | .natLt | .natLe | .natEq | .intLt | .intLe | .intEq | .strEq | .strLt => some boolTy

def Cx.learn' (c : Cx) (b : Bool) (e : JE) : Cx :=
  let at' (p : JE × String) : Option (List String × Ty × String) := do some (← key p.1, ← ty c p.1, p.2)
  { c with facts := (says b e).1.filterMap (fun p => (at' p).map fun f => (f.1, f.2.1, f.2.2, none)) ++ c.facts
           nots := (says b e).2.filterMap at' ++ c.nots }
/-- `e` with the test for an empty option as the test for its constructor, and without tests of literals. -/
def norm (c : Cx) (e : JE) : JE := match e with
  | .isNull e => match key e, (ty c e).bind c.data with
    | some _, some d => match d.kind, d.ctors with | .opt, (n, _) :: _ => .eqs (.mem e "tag") n | _, _ => .isNull e
    | _, _ => .isNull e
  | .ncmp o (.num a _) (.num b _) => .bool (o.run a b)
  | .not e => match norm c e with | .bool b => .bool (!b) | .not e => e | e => .not e
  | .and a b => match norm c a, norm c b with
    | .bool true, _ => b | _, .bool true => a | .bool false, _ => .bool false | _, _ => .and a b
  | .or a b => match norm c a, norm c b with
    | .bool false, _ => b | _, .bool false => a | .bool true, _ => .bool true | _, _ => .or a b
  | e => e
/-- What is known where `e` is `b`. -/
def Cx.learn (c : Cx) (b : Bool) (e : JE) : Cx := match e with
  | .and x y => if b then (c.learn true x).learn true y else c
  | .or x y => if b then c else (c.learn false x).learn false y
  | .not e => c.learn (!b) e
  | e => c.learn' b (norm c e)

/-- The values of which that says something. -/
def told (c : Cx) (b : Bool) (e : JE) : List JE := match e with
  | .and x y => if b then told c b x ++ told c b y else []
  | .or x y => if b then [] else told c b x ++ told c b y
  | .not e => told c (!b) e
  | e => ((says b (norm c e)).1 ++ (says b (norm c e)).2).map (·.1)

/-! ## Trees -/

def call (p : List String) (es : List RE) : RE := .call (.path p) es
def rt (f : String) (es : List RE) : RE := call ["rt", f] es
def num (n : Nat) : RE := .int n none
def bool (b : Bool) : RE := .path [if b then "true" else "false"]
def sign (o : Cmp) (no : Bool) : String :=
  match o, no with | .eq, false => "==" | .eq, true => "!=" | .lt, false => "<" | .lt, true => ">=" | .le, false => "<=" | .le, true => ">"
/-- A literal of the operators' own small numbers. -/
def small : JE → Option RE
  | .big i nat => if nat && 0 ≤ i && i < 2 ^ 64 || !nat && -2 ^ 63 ≤ i && i < 2 ^ 63 then some (if i < 0 then .un "-" (num i.natAbs) else num i.natAbs) else none
  | .prim .intOfNat [.big i _] => if 0 ≤ i ∧ i < 2 ^ 63 then some (num i.natAbs) else none
  | _ => none
/-- What `e` is a tail of, and after how many elements. -/
def tails : JE → JE × Nat
  | .mem e "tail" => ((tails e).1, (tails e).2 + 1)
  | e => (e, 0)

def base (d : Data) : List String := if d.base = "rt::Set" then ["rt", "Set"] else [d.base]
def Cx.ctor (c : Cx) (d : Data) (k : String) : List String := base d ++ [c.variant k]
/-- A pattern of constructor `k` that names the fields `fs`. -/
def Cx.pattern (c : Cx) (d : Data) (k : String) (fs : List (String × String)) : Pat :=
  if d.kind == .opt then (if d.ctors.head?.map (·.1) == some k then .path ["None"] else .tuple ["Some"] (fs.head?.map (·.2))) else
  match d.ctors.lookup k with
  | some [] | none => .path (c.ctor d k)
  | some all => .struct (c.ctor d k) (all.filterMap fun (f, _) => (fs.lookup f).map fun y => (c.field f, y)) (fs.length < all.length)

mutual
/-- Whether `e` names the variable `x`. -/
def uses (x : String) : RE → Bool
  | .path p => p == [x]
  | .int .. | .chr _ | .str _ | .unreachable | .cont => false
  | .un _ e | .cast e _ | .field e _ | .isMatch e _ | .ret e => uses x e
  | .bin _ a b | .index a b => uses x a || uses x b
  | .call e es | .method e _ es => uses x e || usesL x es
  | .tuple es => usesL x es
  | .struct _ fs b => usesF x fs || usesO x b
  | .ifE q a b => uses x q || usesB x a || usesE x b
  | .ifLet _ q a b => uses x q || usesB x a || usesE x b
  | .matchE e as => uses x e || usesA x as
  | .block b => usesB x b
def usesL (x : String) : List RE → Bool | [] => false | e :: es => uses x e || usesL x es
def usesF (x : String) : List (String × RE) → Bool | [] => false | (_, e) :: es => uses x e || usesF x es
def usesO (x : String) : Option RE → Bool | none => false | some e => uses x e
def usesE (x : String) : Option B → Bool | none => false | some b => usesB x b
def usesA (x : String) : List (List Pat × RE) → Bool | [] => false | (_, e) :: es => uses x e || usesA x es
def usesB (x : String) : B → Bool | .mk ss e => usesS x ss || usesO x e
def usesS (x : String) : List St → Bool | [] => false | s :: ss => uses1 x s || usesS x ss
def uses1 (x : String) : St → Bool
  | .letS _ _ e => usesO x e
  | .letElse _ e b => uses x e || usesB x b
  | .assign y e => y == x || uses x e
  | .run e => uses x e
end

/-- `q` as a test of which constructor a value has, the one with fields of two, and whether it is the opposite. -/
def Cx.test (c : Cx) (q : JE) : Option (JE × String × Bool) := do
  let (e, k, yes) ← match q with
    | .eqs (.mem e "tag") k => if (key e).isSome then some (e, k, true) else none
    | .not (.eqs (.mem e "tag") k) => if (key e).isSome then some (e, k, false) else none
    | _ => none
  let d ← (ty c e).bind c.data
  let fs ← d.ctors.lookup k
  match d.ctors with
  | [a, b] => if fs.isEmpty then some (e, if a.1 == k then b.1 else a.1, !yes) else some (e, k, yes)
  | _ => some (e, k, yes)

/-- Names for the fields of what constructor `k` made at `e`, the names in use, and what is known then. -/
def Cx.name (c : Cx) (e : JE) (k : String) : Option (List (String × String) × Data × Cx) := do
  let t ← ty c e
  let d ← c.data t
  let p ← key e
  let hint (f : String) : String := if d.kind != .opt then f else match e with | .mem _ g => if g == "val" then "value" else g | _ => "value"
  let (fs, taken) := (← d.ctors.lookup k).foldl (init := (([] : List (String × String)), c.taken)) fun (fs, taken) (f, _) =>
    let y := c.free taken (hint f)
    (fs ++ [(f, y)], y :: taken)
  some (fs, d, { c with facts := (p, t, k, some fs) :: c.facts, taken })

/-! ## Expressions

Each form is a function of `r`, which writes the expressions in it. -/

/-- `r c t e`: the tree of `e`, a value of type `t`. -/
abbrev Rec := Cx → Ty → JE → Option RE
/-- Expressions of the types `ts`. -/
def all (r : Ty → JE → Option RE) : List Ty → List JE → Option (List RE)
  | [], [] => some []
  | t :: ts, e :: es => do some ((← r t e) :: (← all r ts es))
  | _, _ => none
section
variable (r : Rec) (c : Cx)

/-- A value of the type that it is known to have. -/
def on (e : JE) : Option RE := do r c (← ty c e) e
def orNot (no : Bool) (x : RE) : RE := if no then .un "!" x else x
/-- An operand of type `t`; `lit`: the other one says what type a literal is of. -/
def side (t : Ty) (e : JE) (lit : Bool) : Option RE := match (if lit then small e else none) with | some x => some x | none => r c t e
/-- An operator on two values of type `t`. -/
def arith (s : String) (t : Ty) (a b : JE) : Option RE := do some (.bin s (← side r c t a (small b).isNone) (← side r c t b true))
def strEq (no : Bool) (a b : JE) : Option RE := do
  if b matches .str "" then some (orNot no (.method (← r c .str a) "is_empty" []))
  else some (.bin (if no then "!=" else "==") (← r c .str a) (← r c .str b))
def tyN (e : JE) : Option Ty := match e with | .num _ false => none | .num _ true => some .char | e => ty c e
/-- One of two characters, or numbers of fixed width, of type `t`; `wide`: as `u64`, for they are of two types. -/
def exNum (t : Ty) (wide : Bool) (e : JE) : Option RE := match e with
  | .num n _ =>
    if wide then if n < 2 ^ 64 then some (num n) else none
    else match t with | .char => some (.chr n) | .u w => if n < 2 ^ w then some (num n) else none | _ => none
  | e => do
    let t ← ty c e
    let x ← r c t e
    if wide then match t with | .char => some (.cast x "u64") | .u w => if w ≤ 64 then some (.cast x "u64") else none | _ => none else some x
def isNum : JE → Bool | .num .. => true | _ => false
/-- Whether two numbers, the first of a known type `t`, are compared as `u64`s. -/
def wideOf (t : Ty) (a b : JE) : Bool :=
  let bad : JE → Bool | .num n _ => !decide n.isValidChar | _ => false
  match tyN c a, tyN c b with
  | some ta, some tb => ta != tb || ta == .char && (bad a || bad b)
  | _, _ => t == .char && (bad a || bad b)
def exCmp (o : Cmp) (no : Bool) (a b : JE) : Option RE := do
  let t ← tyN c a <|> tyN c b
  if isNum a && isNum b then none else
  some (.bin (sign o no) (← exNum r c t (wideOf c t a b) a) (← exNum r c t (wideOf c t a b) b))
def exNull (e : JE) (no : Bool) : Option RE := do
  let t ← ty c e
  let d ← c.data t
  match d.kind with
  | .opt => some (.method (← r c t e) (if no then "is_some" else "is_none") [])
  | .list =>
    if (tails e).2 == 0 then some (orNot no (.method (← r c t e) "is_empty" []))
    else some (orNot no (.method (← r c t (tails e).1) "ends_at" [num (tails e).2]))
  | .map => some (orNot no (.method (← r c t e) "is_empty" []))
  | _ => none
/-- A constructor of `d` without fields, that a name says. -/
def Cx.enum (c : Cx) (d : Data) (s : String) : Option RE :=
  if d.shape == .enum && (d.ctors.lookup s).isSome then some (.path (c.ctor d s)) else none
def exStr (t : Ty) (s : String) : Option RE := match t with
  | .str => some (.str s)
  | t => do c.enum (← c.data t) s
def exEmpty (t : Ty) : Option RE := do
  match (← c.data t).kind with
  | .list => some (call ["rt", "List", "new"] []) | .map => some (call ["rt", "Map", "new"] []) | .opt => some (.path ["None"]) | _ => none
/-- The fields `ts` at `es`. -/
def exFields (ts : List (String × Ty)) (es : List JE) : Option (List (String × RE)) := do
  some ((ts.map (c.field ·.1)).zip (← all (r c) (ts.map (·.2)) es))
def exObj (t : Ty) (fs : List String) (es : List JE) : Option RE := do
  let d ← c.data t
  let struct (p : List String) (fs : List (String × RE)) : RE := if fs.isEmpty then .path p else .struct p fs none
  match d.kind, d.shape, d.ctors with
  | .opt, _, [_, (_, ts)] => if fs == ts.map (·.1) then do some (call ["Some"] (← all (r c) (ts.map (·.2)) es)) else none
  | .list, _, [_, (_, ts)] => if fs == ts.map (·.1) then do some (rt "cons" (← all (r c) (ts.map (·.2)) es)) else none
  | .map, _, [_, (_, ts)] => if fs == ts.map (·.1) then do some (rt "node" (← all (r c) (ts.map (·.2)) es)) else none
  | _, .struct, [(_, ts)] => if fs == ts.map (·.1) then do some (struct (base d) (← exFields r c ts es)) else none
  | _, .union, _ => match es with
    | .str k :: es => do
      let ts ← d.ctors.lookup k
      if fs == "tag" :: ts.map (·.1) then some (struct (c.ctor d k) (← exFields r c ts es)) else none
    | _ => none
  | _, _, _ => none
def exTuple (t : Ty) (es : List JE) : Option RE := do
  let d ← c.data t
  match d.shape, d.ctors with
  | .pair, [(_, ts)] => do some (.tuple (← all (r c) (ts.map (·.2)) es))
  | _, _ => none
def exSpread (t : Ty) (e : JE) (fs : List String) (es : List JE) : Option RE := do
  let d ← c.data t
  match d.shape, d.ctors with
  | .struct, [(_, ts)] =>
    let new := ts.filterMap fun (f, t) => ((fs.zip es).lookup f).map fun e => (f, t, e)
    let as ← all (r c) (new.map (·.2.1)) (new.map (·.2.2))
    let b ← r c t e
    some (.struct (base d) ((new.map (c.field ·.1)).zip as) (if new.length == ts.length then none else some b))
  | _, _ => none
/-- The name that a pattern gave field `f` of the value at `e`. -/
def Cx.named (c : Cx) (t : Ty) (d : Data) (e : JE) (f : String) : Option String := do ((← (← c.known t d e).2)).lookup f
def exMem (e : JE) (f : String) : Option RE := do
  let t ← ty c e
  let d ← c.data t
  match d.kind with
  | .opt => match c.named t d e f with | some y => some (.path [y]) | none => do some (.method (← r c t e) "unwrap" [])
  | .list =>
    if f == "tail" then do some (.method (← r c t e) "tail" [])
    else if (tails e).2 == 0 then do some (.method (← r c t e) "head" [])
    else do some (.method (← r c t (tails e).1) "nth" [num (tails e).2])
  | .map => do some (.field (.method (← r c t e) "node" []) f)
  | _ => match d.shape with
    | .union => match c.named t d e f with
      | some y => some (.path [y])
      | none => do some (.matchE (← r c t e) [([c.pattern d (← c.known t d e).1 [(f, "x")]], .path ["x"]), ([.wild], .unreachable)])
    | _ => do some (.field (← r c t e) (c.field f))
/-- Whether constructor `s` made `e`, or not. -/
def exTag (e : JE) (s : String) (no : Bool) : Option RE := do
  let t ← ty c e
  let d ← c.data t
  if (d.ctors.lookup s).isNone then none
  else if d.kind == .opt then some (.method (← r c t e) (if (d.ctors.head?.map (·.1) == some s) != no then "is_none" else "is_some") [])
  else some (orNot no (.isMatch (← r c t e) [c.pattern d s []]))
def exIs (e : JE) (s : String) (no : Bool) : Option RE := do
  let t ← ty c e
  some (.bin (if no then "!=" else "==") (← r c t e) (← c.enum (← c.data t) s))
def exNot (e : JE) : Option RE := match e with
  | .isNull e => exNull r c e true
  | .eqs (.mem e "tag") s => exTag r c e s true
  | .eqs e s => exIs r c e s true
  | .ncmp o a b => exCmp r c o true a b
  | .prim .natEq [a, b] => do some (.bin "!=" (← side r c .nat a (small b).isNone) (← side r c .nat b true))
  | .prim .intEq [a, b] => do some (.bin "!=" (← side r c .int a (small b).isNone) (← side r c .int b true))
  | .prim .natLt [a, b] => arith r c ">=" .nat a b
  | .prim .intLt [a, b] => arith r c ">=" .int a b
  | .prim .natLe [a, b] => arith r c ">" .nat a b
  | .prim .intLe [a, b] => arith r c ">" .int a b
  | .prim .strEq [a, b] => strEq r c true a b
  | e => do some (.un "!" (← r c boolTy e))
def one (e : RE) : B := .mk [] (some e)
def exIf (t : Ty) (q a b : JE) : Option RE := do
  some (.ifE (← r c boolTy q) (one (← r (c.learn true q) t a)) (some (one (← r (c.learn false q) t b))))
def exCond (t : Ty) (q a b : JE) : Option RE :=
  match c.test (norm c q) with
  | some (x, k, yes) => do
    let (fs, d, c') ← c.name x k
    let a' ← r c' t (if yes then a else b)
    let fs := fs.filter fun f => uses f.2 a'
    if fs.isEmpty then exIf r c t q a b
    else some (.ifLet (c.pattern d k fs) (← on r c x) (one a') (some (one (← r (c.learn (!yes) q) t (if yes then b else a)))))
  | none => exIf r c t q a b
/-- A number whose width its text says. -/
def exWide (w : Nat) (e : JE) : Option RE := match e with
  | .prim (.uOfNat v) [.big n _] => if v = w then some (.int (n.toNat % 2 ^ w) (some w)) else none
  | e => r c (.u w) e
def exOfNat (w : Nat) (e : JE) : Option RE := match e with
  | .big n _ => some (.int (n.toNat % 2 ^ w) (some w))
  | .prim (.uToNat v) [x] => do let x ← r c (.u v) x; some (if v == w then x else .cast x ("u" ++ toString w))
  | .prim .charToNat [x] => do let x := RE.cast (← r c .char x) "u32"; some (if w == 32 then x else .cast x ("u" ++ toString w))
  | a => do some (.method (← r c .nat a) ("to_u" ++ toString w ++ "_wrapping") [])
def exBy (w : Nat) (e : JE) : Option RE := match e with
  | .prim (.uOfNat v) [.big n _] => if v = w then some (num (n.toNat % 2 ^ w % w)) else none
  | e => do some (.bin "&" (← r c (.u w) e) (num (w - 1)))
def exOp (t : Ty) (o : Op) (es : List JE) : Option RE :=
  let fn (f : String) (ts : List Ty) (es : List JE) : Option RE := do some (rt f (← all (r c) ts es))
  match o, es with
  | .natAdd, [a, b] => arith r c "+" .nat a b | .intAdd, [a, b] => arith r c "+" .int a b
  | .natMul, [a, b] => arith r c "*" .nat a b | .intMul, [a, b] => arith r c "*" .int a b
  | .natSub, [a, b] => arith r c "-" .nat a b | .intSub, [a, b] => arith r c "-" .int a b
  | .natDiv, [a, b] => arith r c "/" .nat a b | .intDiv, [a, b] => arith r c "/" .int a b
  | .natMod, [a, b] => arith r c "%" .nat a b | .intMod, [a, b] => arith r c "%" .int a b
  | .natLt, [a, b] => arith r c "<" .nat a b | .intLt, [a, b] => arith r c "<" .int a b
  | .natLe, [a, b] => arith r c "<=" .nat a b | .intLe, [a, b] => arith r c "<=" .int a b
  | .natEq, [a, b] => arith r c "==" .nat a b | .intEq, [a, b] => arith r c "==" .int a b
  | .strEq, [a, b] => strEq r c false a b
  | .strLt, es => fn "str_lt" [.str, .str] es
  | .strAppend, [a, b] => do some (.bin "+" (← r c .str a) (← r c .str b))
  | .intOfNat, [.big i _] => if 0 ≤ i then r c .int (.big i false) else none
  | .intOfNat, [a] => do some (call ["Int", "from"] [← r c .nat a])
  | .charToNat, [a] => do some (call ["Nat", "from"] [.cast (← r c .char a) "u64"])
  | .uToNat w, [a] => do
    let x ← if width w then r c (.u w) a else none
    some (call ["Nat", "from"] [if w == 64 then x else .cast x "u64"])
  | .intToNat, [a] => do some (.method (← r c .int a) "to_nat" [])
  | .uOfNat w, [a] => if width w then exOfNat r c w a else none
  | .uAdd w, [a, b] => if width w then do some (.method (← exWide r c w a) "wrapping_add" [← r c (.u w) b]) else none
  | .uSub w, [a, b] => if width w then do some (.method (← exWide r c w a) "wrapping_sub" [← r c (.u w) b]) else none
  | .uMul w, [a, b] => if width w then do some (.method (← exWide r c w a) "wrapping_mul" [← r c (.u w) b]) else none
  | .uXor w, [a, b] => do some (.bin "^" (← r c (.u w) a) (← r c (.u w) b))
  | .uShr w, [a, b] => if width w then do some (.bin ">>" (← exWide r c w a) (← exBy r c w b)) else none
  | .strChars, es => if elemOf c t = some .char then fn "chars" [.str] es else none
  | .strOfChars, es => if elemOf c (listOf .char) = some .char then fn "string" [listOf .char] es else none
  | .natRepr, [a] => do some (.method (← r c .nat a) "to_string" [])
  | .charOfNat, es => fn "char_of_nat" [.nat] es
  | .arrEmpty _, [] => some (call ["rt", "Array", "new"] [])
  | .arrSize, [a] => do
    let t ← ty c a
    if (arrOf t).isSome then some (.method (← r c t a) "size" []) else none
  | .arrGet, [a, i] => do
    let i ← match i with | .big i _ => (if i < 2 ^ 64 then some (num i.toNat) else none) | i => do some (rt "index" [← r c .nat i])
    let t ← ty c a
    if (arrOf t).isSome then some (.index (← r c t a) i) else none
  | .arrSet, [a, i, x] => do fn "set" [.nat, ← arrOf t, t] [i, x, a]
  | .arrPush, [a, x] => do fn "push" [← arrOf t, t] [x, a]
  | .arrAppend, es => if (arrOf t).isSome then fn "append" [t, t] es else none
  | .arrSlice, es => if (arrOf t).isSome then fn "slice" [t, .nat, .nat] es else none
  | .arrOfList, es => do
    let u ← arrOf t
    if elemOf c (listOf u) = some u then fn "array" [listOf u] es else none
  | .arrToList, es => do fn "list_of" [.arr (← elemOf c t)] es
  | .listRevAppend, [a, b] => if (elemOf c t).isNone then none else if b matches .null then fn "reverse" [t] [a] else fn "reverse_onto" [t, t] [a, b]
  | _, _ => none
def exForm (t : Ty) (e : JE) : Option RE := match e with
  | .var x => if c.unset.contains x then none else (c.vars.lookup x).map fun y => .path [y.1]
  | .big i nat =>
    let t := if nat then "Nat" else "Int"
    if nat && i < 0 then none else some (if i == 0 then .path [t, "ZERO"] else match small (.big i nat) with
      | some n => call [t, "from"] [n]
      | none => call [t, "lit"] [.str (toString i)])
  | .num n char => if char && decide n.isValidChar then some (.chr n) else none
  | .str s => exStr c t s
  | .bool b => some (bool b)
  | .null => exEmpty c t
  | .obj fs es => exObj r c t fs es
  | .arr es => exTuple r c t es
  | .spread e fs es => exSpread r c t e fs es
  | .mem e f => exMem r c e f
  | .idx e i => do some (.field (← on r c e) (toString i))
  | .isNull e => exNull r c e false
  | .eqs (.mem e "tag") s => exTag r c e s false
  | .eqs e s => exIs r c e s false
  | .ncmp o a b => exCmp r c o false a b
  | .not e => exNot r c e
  | .and a b => do some (.bin "&&" (← r c boolTy a) (← r (c.learn true a) boolTy b))
  | .or a b => do some (.bin "||" (← r c boolTy a) (← r (c.learn false a) boolTy b))
  | .cond q a b => exCond r c t q a b
  | .call f es => do some (call [← c.fns.lookup f] (← all (r c) (← c.sigs.lookup f).1 es))
  | .host (.var f) _ es => do
    if c.unset.contains f then none
    let (y, t) ← c.vars.lookup f
    some (.call (.path [y]) (← all (r c) t.uncurry.1 es))
  | .host .. => none
  | .prim o es => exOp r c t o es
end
/-- What `e` is written for says its type, or that of what it is made of. -/
def loose : JE → Bool
  | .str _ | .obj .. | .arr _ | .null | .cond .. | .spread .. => true
  | .prim o _ => match o with
    | .arrSet | .arrPush | .arrOfList | .arrToList | .arrAppend | .arrSlice | .listRevAppend => true
    | _ => false
  | _ => false
/-- `e`, a value of type `t`. -/
def ex : Nat → Rec
  | 0 => fun _ _ _ => none
  | n + 1 => fun c t e => let e := norm c e; if loose e || decide (ty c e = some t) then exForm (ex n) c t e else none

/-! ## Statements -/

/-- `ss`, and the value `last`. An `if` or a `match` at the end is the value, as RustRead.lean reads it. -/
def block (ss : List St) (last : Option RE := none) : B :=
  match last, ss.getLast? with
  | none, some (.run e) => if blockLike e then .mk ss.dropLast (some e) else .mk ss none
  | _, _ => .mk ss last
def isEmpty : B → Bool | .mk [] none => true | _ => false
/-- `a`, and then `b`. -/
def andThen (a b : B) : B :=
  if isEmpty b then a else
  match a, b with | .mk ss e, .mk ss' e' => block (ss ++ (e.map St.run).toList ++ ss') e'
def after (s : St) (b : B) : B := andThen (block [s]) b
def gives (e : RE) : B := .mk [] (some e)
def orElse (b : B) : Option B := if isEmpty b then none else some b
def asValue : B → RE | .mk [] (some e) => e | b => .block b

/-- What comes after some statements: something else, the next round of the loop, the function's end (the last value is
the result), or the end of what gives a variable its value. -/
inductive Tail where | more | round | result | gives (x : String) (t : Ty) deriving DecidableEq
/-- The type of `x`, if this is the end of what gives it its value. -/
def Tail.gave (x : String) : Tail → Option Ty | .gives z t => if z = x then some t else none | _ => none
/-- Whether a value is what is wanted. -/
def Tail.value : Tail → Bool | .result | .gives .. => true | _ => false
def Tail.no (t : Tail) (b : Bool) : Tail := if b then .more else t

mutual
def sets : List JS → List String
  | [] => []
  | s :: ss => sets1 s ++ sets ss
def sets1 : JS → List String
  | .set x _ => [x]
  | .block b => sets b
  | .ifS _ a b => sets a ++ sets b
  | .switch _ cs d => setsC cs ++ sets d
  | _ => []
def setsC : List (String × List JS) → List String | [] => [] | (_, b) :: cs => sets b ++ setsC cs
end
mutual
/-- Whether every way through the statements ends by giving `x` its value, or leaves. -/
def giving (x : String) : List JS → Bool
  | [] => false
  | [s] => giving1 x s
  | s :: ss => !(sets1 s).contains x && giving x ss
def giving1 (x : String) : JS → Bool
  | .set y _ => x == y
  | .ret _ | .cont => true
  | .block b => giving x b
  | .ifS _ a b => giving x a && giving x b
  | .switch _ cs d => givingC x cs && giving x d
  | _ => false
def givingC (x : String) : List (String × List JS) → Bool | [] => true | (_, b) :: cs => giving x b && givingC x cs
end
def declares : JS → List String | .const x .. | .decl x _ => [x] | _ => []
mutual
def reads (x : String) : JE → Bool
  | .var y => y == x
  | .num .. | .big .. | .str _ | .bool _ | .null => false
  | .ncmp _ a b | .and a b | .or a b => reads x a || reads x b
  | .obj _ es | .arr es | .call _ es | .prim _ es => readsL x es
  | .host e _ es | .spread e _ es => reads x e || readsL x es
  | .mem e _ | .idx e _ | .isNull e | .eqs e _ | .not e => reads x e
  | .cond q a b => reads x q || reads x a || reads x b
def readsL (x : String) : List JE → Bool | [] => false | e :: es => reads x e || readsL x es
end
mutual
/-- Whether a statement reads `x`, or what is after it does (`after`), before it gets a new value. -/
def live1 (x : String) (loop after : Bool) (s : JS) : Bool := match s with
  | .const y _ e => reads x e || (y != x && after)
  | .decl y _ => y != x && after
  | .set y e => reads x e || (y != x && after)
  | .ret e => reads x e
  | .cont => loop
  | .block b => live x loop after b
  | .ifS q a b => reads x q || live x loop after a || live x loop after b
  | .switch k cs d => reads x k || liveC x loop after cs || live x loop after d
termination_by structural s
def live (x : String) (loop after : Bool) (b : List JS) : Bool := match b with | [] => after | s :: ss => live1 x loop (live x loop after ss) s
termination_by structural b
def liveC (x : String) (loop after : Bool) (cs : List (String × List JS)) : Bool := match cs with | [] => false | (_, b) :: cs => live x loop after b || liveC x loop after cs
termination_by structural cs
end

def Cx.declare (c : Cx) (x : String) (t : Ty) : Cx × String :=
  let y := c.free c.taken x
  ({ c.forget x with vars := (x, y, t) :: c.vars, taken := y :: c.taken }, y)
/-- What is known after `s`: every way through it gives some variables their values. -/
def Cx.past (c : Cx) (s : JS) : Cx :=
  let other (k : List String) : Bool := !(sets1 s).any fun x => k.getLast? == some x
  { c with unset := c.unset.filter (fun x => !(giving1 x s && (c.vars.lookup x).isSome)), facts := c.facts.filter (other ·.1), nots := c.nots.filter (other ·.1) }

/-- `r`: the function's type; `loop`: the variables that a loop starts with. -/
structure F where
  ret : Ty
  loop : String → Bool

/-- `b` with the arms of a `match` that do the same written together. -/
def merge (as : List (List Pat × B × Bool)) : List (List Pat × B × Bool) :=
  as.foldl (init := []) fun gs (ps, b, names) =>
    if !names && gs.any (fun g => !g.2.2 && Model.agreesB g.2.1 b) then
      gs.map fun g => if !g.2.2 && Model.agreesB g.2.1 b then (g.1 ++ ps, b, false) else g
    else gs ++ [(ps, b, names)]

/-- `body` where the constructor of the value at `e` is `k`, the pattern, and whether it names something. -/
def naming (c : Cx) (e : JE) (k : String) (body : Cx → Option B) : Option (B × Pat × Bool) := do
  let (fs, d, c') ← c.name e k
  let b ← body c'
  let fs := fs.filter fun f => usesB f.2 b
  some (b, c.pattern d k fs, !fs.isEmpty)
/-- `body` where more is known than in `c`: of the values at `es`, those whose constructors that settles get names for their
fields. -/
def settle (on : Cx → JE → Option RE) (c c' : Cx) (seen : List (List String)) (es : List JE) (body : Cx → Option B) : Option B :=
  match es with
  | [] => body c'
  | e :: es =>
    match key e, ty c' e, (ty c' e).bind c.data with
    | some p, some t, some d =>
      if seen.contains p then settle on c c' seen es body
      else if (c.known t d e).isSome then settle on c c' (p :: seen) es body
      else match c'.known t d e with
        | none => settle on c c' (p :: seen) es body
        | some (k, _) => if (ty c e).any (· != t) then none else do
          let (b, pat, names) ← naming c' e k fun c'' => settle on c c'' (p :: seen) es body
          let x ← on c' e
          some (if names then after (.letElse pat x (gives .unreachable)) b else b)
    | _, _, _ => settle on c c' seen es body

/-- What is written after some statements, where they leave off. -/
abbrev Rest := Cx → Option B
def done : Rest := fun _ => some (block [])
/-- Statements, what comes after them, whether what is after them reads a variable, and the rest. -/
abbrev Go := Cx → Tail → (String → Bool) → List JS → Rest → Option B
section
variable (f : F) (r : Rec) (go : Go)

/-- `b` where each of the tests `qs` came out as said. -/
def assuming (c : Cx) (last : Tail) (later : String → Bool) (qs : List (Bool × JE)) (b : List JS) (k : Rest) : Option B :=
  settle (on r) c (qs.foldl (fun c (v, q) => c.learn v q) c) [] (qs.flatMap fun (v, q) => told c v q) fun c => go c last later b k
/-- `let x;`, which gets its value later. -/
def stLater (c : Cx) (last : Tail) (later : String → Bool) (x : String) (t : Ty) (rest : List JS) (k : Rest) : Option B :=
  let (c, y) := c.declare x t
  do some (after (.letS y [] none) (← go { c with unset := x :: c.unset } last later rest k))
def stConst (c : Cx) (last : Tail) (later : String → Bool) (x : String) (t : Ty) (e : JE) (rest : List JS) (k : Rest) : Option B := do
  let s ← r c t e
  let (c, y) := c.declare x t
  some (after (.letS y [] (some s)) (← go c last later rest k))
/-- `let x = …;`, of a statement that gives `x` its value. -/
def stGives (c : Cx) (last : Tail) (later : String → Bool) (x : String) (t : Ty) (s : JS) (rest : List JS) (k : Rest) : Option B :=
  let (c', y) := c.declare x t
  do
    let b ← go { c' with vars := c.vars, unset := x :: c'.unset } (.gives x t) (fun z => live z (f.loop z) (later z) rest) [s] done
    some (after (.letS y [] (some (asValue b))) (← go ((c.past s).declare x t).1 last later rest k))
def stSet (c : Cx) (last : Tail) (later : String → Bool) (x : String) (e : JE) (rest : List JS) (k : Rest) : Option B :=
  match if rest.isEmpty then last.gave x else none, c.vars.lookup x with
  | some t, none => do some (gives (← r c t e))
  | none, some (y, t) => do
    let s ← r c t e
    some (after (.assign y s) (← go (c.forget x) last later rest k))
  | _, _ => none
/-- `if let p = x a else b`, or `if q a else b` when the pattern names nothing. -/
def testOf (names : Bool) (p : Pat) (x : RE) (q : Option RE) (a : B) (b : Option B) : Option St :=
  if names then some (.run (.ifLet p x a b)) else q.map fun q => .run (.ifE q a b)
/-- `alone`: `a` leaves and there is no `else`, so that the rest is what else there is; `la` and `later'`: what is after `a`. -/
def ifPlain (alone : Bool) (la : Tail) (later' : String → Bool) (c : Cx) (last : Tail) (later : String → Bool) (q : JE) (a b : List JS) (rest : List JS) (k : Rest) : Option B := do
  let test ← r c boolTy q
  let a' ← assuming r go c (la.no alone) later' [(true, q)] a done
  if alone then some (after (.run (.ifE test a' none)) (← assuming r go c last later [(false, q)] rest k))
  else some (after (.run (.ifE test a' (orElse (← assuming r go c la later' [(false, q)] b done)))) (← go (c.past (.ifS q a b)) last later rest k))
/-- `q` tells that the constructor of `e` is `n`. -/
def ifYes (e : JE) (n : String) (alone : Bool) (la : Tail) (later' : String → Bool) (c : Cx) (last : Tail) (later : String → Bool) (q : JE) (a b : List JS) (rest : List JS) (k : Rest) : Option B := do
  let x ← on r c e
  let (a', p, names) ← naming c e n fun c => go c (la.no alone) later' a done
  if alone then some (after (← testOf names p x (r c boolTy q) a' none) (← assuming r go c last later [(false, q)] rest k))
  else some (after (← testOf names p x (r c boolTy q) a' (orElse (← assuming r go c la later' [(false, q)] b done))) (← go (c.past (.ifS q a b)) last later rest k))
/-- `q` tells that it isn't. -/
def ifNo (e : JE) (n : String) (alone : Bool) (la : Tail) (later' : String → Bool) (c : Cx) (last : Tail) (later : String → Bool) (q : JE) (a b : List JS) (rest : List JS) (k : Rest) : Option B := do
  let x ← on r c e
  let a' ← assuming r go c (la.no alone) later' [(true, q)] a done
  if alone then do
    let (b', p, names) ← naming c e n fun c => go c last later rest k
    let test ← r c boolTy q
    some (after (if names then .letElse p x a' else .run (.ifE test a' none)) b')
  else do
    let (b', p, names) ← naming c e n fun c => go c la later' b done
    some (after (← testOf names p x (r c boolTy (.not q)) b' (orElse a')) (← go (c.past (.ifS q a b)) last later rest k))
def stIf (c : Cx) (last : Tail) (later : String → Bool) (q : JE) (a b : List JS) (rest : List JS) (k : Rest) : Option B :=
  let alone := TypeScript.leaves a && b.isEmpty
  let la := last.no !rest.isEmpty
  let later' := fun z => live z (f.loop z) (later z) rest
  match c.test (norm c q) with
  | some (e, n, true) => ifYes r go e n alone la later' c last later q a b rest k
  | some (e, n, false) => ifNo r go e n alone la later' c last later q a b rest k
  | none => ifPlain r go alone la later' c last later q a b rest k
/-- An arm of a `match`: its constructor, its patterns, what it does, and whether it names something. -/
abbrev Arm := String × List Pat × B × Bool
/-- What `key` is a constant or a constructor of; `some`: a constructor. -/
def keyOf : JE → JE × Option JE | .mem e "tag" => (e, some e) | e => (e, none)
/-- The arm for `n`, where `b` is to be done. -/
def armOn (c : Cx) (la : Tail) (later' : String → Bool) (data : Data) (value : Option JE) (n : String) (b : List JS) : Option Arm :=
  match value with
  | some e => do let (b, p, names) ← naming c e n fun c => go c la later' b done; some (n, [p], b, names)
  | none => do some (n, [Pat.path (c.ctor data n)], ← go c la later' b done, false)
/-- The last arm, for the constructors `others`. -/
def finalOf (c : Cx) (la : Tail) (later' : String → Bool) (data : Data) (value : Option JE) (other : B) (b : String → List JS) (others : List String) : Option (List (List Pat × B × Bool)) :=
  match others, value with
  | [], _ => some []
  | [n], some _ => do let (_, p, b, _) ← armOn go c la later' data value n (b n); some [(p, b, true)]
  | [n], none => some [([Pat.path (c.ctor data n)], other, false)]
  | _, _ => some [([Pat.wild], other, false)]
/-- What an arm gives: a value, or what a block does. -/
def armValue (la : Tail) : B → RE
  | .mk [.run (.ret e)] none => .ret e
  | .mk [] (some e) => if la.value then e else .block (.mk [] (some e))
  | b => .block b
/-- A `match` on `x`, or a test when that is what it gives. -/
def matchOf (la : Tail) (x : RE) (arms : List (List Pat × B × Bool)) (more : B) : B :=
  let whole := after (.run (.matchE x (arms.map fun (ps, b, _) => (ps, armValue la b)))) more
  match arms with
  | [(ps, .mk [] (some (.path [a])), false), (_, .mk [] (some (.path [b])), false)] =>
    if la != .round && a == "true" && b == "false" then andThen (gives (.isMatch x ps)) more
    else if la != .round && a == "false" && b == "true" then andThen (gives (.un "!" (.isMatch x ps))) more
    else whole
  | _ => whole
def stSwitch (c : Cx) (last : Tail) (later : String → Bool) (key : JE) (cs : List (String × List JS)) (d : List JS) (rest : List JS) (k : Rest) : Option B := do
  if ¬ (cs.map (·.1)).Nodup then none else
  let la := last.no !rest.isEmpty
  let later' := fun z => live z (f.loop z) (later z) rest
  let other ← assuming r go c la later' (cs.map fun (n, _) => (false, .eqs key n)) d done
  let (e, value) := keyOf key
  let data ← (ty c e).bind c.data
  if cs.any fun (n, _) => !(data.ctors.map (·.1)).contains n then none else
  let all ← cs.mapM fun (n, b) => armOn go c la later' data value n b
  let x ← on r c e
  let arms := all.filter fun (_, _, b, names) => names || !Model.agreesB b other
  let more ← go (c.past (.switch key cs d)) last later rest k
  if arms.isEmpty then some (andThen other more) else
  let final ← finalOf go c la later' data value other (fun n => (cs.lookup n).getD d) ((data.ctors.map (·.1)).filter fun n => !arms.any (·.1 == n))
  some (matchOf la x (merge (arms.map (·.2)) ++ final) more)
end

mutual
/-- Some statements, and the rest `k` after them. `last`: what comes after them; `later`: whether what is after them reads a
variable. -/
def sts : Nat → F → Go
  | 0, _, _, _, _, _, _ => none
  | n + 1, f, c, last, later, ss, k => match ss with
    | [] => k c
    | .const x t e :: rest => if c.has x then none else stConst (ex n) (sts n f) c last later x t e rest k
    | .decl x t :: s :: rest => if c.has x then none else binding n f true { c.forget x with unset := x :: (c.forget x).unset } last later x t s rest k
    | .decl x t :: rest => if c.has x then none else stLater (sts n f) c last later x t rest k
    | .set x e :: rest => stSet (ex n) (sts n f) c last later x e rest k
    | .ret e :: _ => do
      let s ← ex n c f.ret e
      some (if last == .result then gives s else block [.run (.ret s)])
    | .cont :: _ => some (block (if last == .round then [] else [.run .cont]))
    | .block b :: rest => do
      some (andThen (← sts n f c (last.no !rest.isEmpty) (fun z => live z (f.loop z) (later z) rest) b done) (← sts n f (c.past (.block b)) last later rest k))
    | .ifS q a b :: rest => stIf f (ex n) (sts n f) c last later q a b rest k
    | .switch key cs d :: rest => stSwitch f (ex n) (sts n f) c last later key cs d rest k
/-- The statement `s`, after which `x` has its value if it can be told; `x` isn't declared in Rust yet. What a block declares
before that stays for the rest. `top`: no such block is around `s`. -/
def binding : Nat → F → Bool → Cx → Tail → (String → Bool) → String → Ty → JS → List JS → Rest → Option B
  | 0, _, _, _, _, _, _, _, _, _, _ => none
  | n + 1, f, top, c, last, later, x, t, s, rest, k =>
    if (last.gave x).isSome || (c.vars.lookup x).isSome || !c.unset.contains x then none else
    let other (_ : Unit) := if top then stLater (sts n f) c last later x t (s :: rest) k else none
    match s with
    | .block b =>
      let ys := b.dropLast.flatMap declares
      match b.getLast? with
      | some s' =>
        if giving x b && !ys.contains x && ys.all (fun y => !live y (f.loop y) (later y) rest) then
          sts n f c .more (fun z => live z (f.loop z) (later z) (s' :: rest)) b.dropLast fun c => binding n f false c last later x t s' rest k
        else other ()
      | none => other ()
    | .set y e => if x = y then stConst (ex n) (sts n f) c last later x t e rest k else other ()
    | s => if giving1 x s then stGives f (sts n f) c last later x t s rest k else other ()
end

/-- A function of type `ts → r`. -/
def fn (fuel : Nat) (c : Cx) (name : String) (f : JFn) (ts : List Ty) (r : Ty) : Option Read.Fn := do
  let (c, ps) := (f.params.zip ts).foldl (init := (c, ([] : List String))) fun (c, ps) (x, t) => let (c, y) := c.declare x t; (c, ps ++ [y])
  let start (x : String) : Bool := f.loop && (f.params.contains x || live x false false f.body)
  some ⟨name, ps, f.loop, ← sts fuel ⟨r, start⟩ c (if f.loop then .round else .result) (fun _ => false) f.body done⟩

end Leanto.Backend.Rust.Tree
