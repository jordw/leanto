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
  /-- the constructor of the value at a path, and the names that a pattern gave its fields -/
  facts : List (List String × String × Option (List (String × String))) := []
  /-- constructors that the value at a path hasn't -/
  nots : List (List String × String) := []

/-- `x.f.g`, the last first. -/
def key : JE → Option (List String)
  | .var x => some [x]
  | .mem e f => (key e).map (f :: ·)
  | .idx e i => (key e).map (toString i :: ·)
  | _ => none

def Cx.data (c : Cx) : Ty → Option Data | .data l => c.types.lookup l | _ => none
/-- The constructor that the value at `e` is known to have. -/
def Cx.known (c : Cx) (d : Data) (e : JE) : Option (String × Option (List (String × String))) := do
  let k ← key e
  match c.facts.find? (·.1 == k) with
  | some f => some f.2
  | none => match d.ctors.filter fun (n, _) => !c.nots.contains (k, n) with
    | [(n, _)] => some (n, none)
    | _ => none
def listOf (t : Ty) : Ty := .data ("List<" ++ t.key ++ ">")
def elemOf (c : Cx) (t : Ty) : Option Ty := do
  match (← c.data t).ctors with | [_, (_, (_, t) :: _)] => some t | _ => none
def arrOf : Ty → Option Ty | .arr t => some t | _ => none

/-- What `e` being `b` says of constructors: those that values have, and have not. -/
def says (b : Bool) : JE → List (JE × String) × List (JE × String)
  | .not e => says (!b) e
  | .eqs (.mem e "tag") s => if b then ([(e, s)], []) else ([], [(e, s)])
  | .and x y => if b then ((says b x).1 ++ (says b y).1, (says b x).2 ++ (says b y).2) else ([], [])
  | .or x y => if b then ([], []) else ((says b x).1 ++ (says b y).1, (says b x).2 ++ (says b y).2)
  | _ => ([], [])
def Cx.learn' (c : Cx) (b : Bool) (e : JE) : Cx :=
  { c with facts := (says b e).1.filterMap (fun (e, s) => (key e).map (·, s, none)) ++ c.facts
           nots := (says b e).2.filterMap (fun (e, s) => (key e).map (·, s)) ++ c.nots }
/-- `x` has a new value. -/
def Cx.forget (c : Cx) (x : String) : Cx :=
  let other (k : List String) : Bool := k.getLast? != some x
  { c with facts := c.facts.filter (other ·.1), nots := c.nots.filter (other ·.1) }

/-- The type of `e`, if it is known without knowing what it is for. -/
def ty (c : Cx) (e : JE) : Option Ty :=
  match e with
  | .var x => (c.vars.lookup x).map (·.2)
  | .big _ nat => some (if nat then .nat else .int)
  | .num .. => some .char
  | .mem e f => do
    let d ← c.data (← ty c e)
    let ts : List (String × List (String × Ty)) := match c.known d e with | some (k, _) => d.ctors.filter (·.1 == k) | none => d.ctors
    match ts.filterMap fun (_, fs) => fs.lookup f with
    | t :: r => if r.all (· == t) then some t else none
    | [] => none
  | .idx e i => do match (← c.data (← ty c e)).ctors with | [(_, fs)] => (fs[i]?).map (·.2) | _ => none
  | .call f _ => (c.sigs.lookup f).map (·.2)
  | .host f _ _ => do some (← ty c f).uncurry.2
  | .bool _ | .not _ | .and .. | .or .. | .isNull _ | .eqs .. | .ncmp .. => some boolTy
  | .cond q a b => match ty (c.learn' true q) a with | some t => some t | none => ty (c.learn' false q) b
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

/-- `e` with the test for an empty option as the test for its constructor, and without tests of literals. -/
def norm (c : Cx) : JE → JE
  | .isNull e => match key e, (ty c e).bind c.data with
    | some _, some d => match d.kind, d.ctors with | .opt, (n, _) :: _ => .eqs (.mem e "tag") n | _, _ => .isNull e
    | _, _ => .isNull e
  | .ncmp o (.num a _) (.num b _) => .bool (o.run a b)
  | .not e => match norm c e with | .bool b => .bool (!b) | .not e => e | e => .not e
  | .and a b => match norm c a, norm c b with
    | .bool true, b | b, .bool true => b | .bool false, _ => .bool false | a, b => .and a b
  | .or a b => match norm c a, norm c b with
    | .bool false, b | b, .bool false => b | .bool true, _ => .bool true | a, b => .or a b
  | e => e
def Cx.learn (c : Cx) (b : Bool) (e : JE) : Cx := c.learn' b (norm c e)

/-! ## Trees -/

def call (p : List String) (es : List RE) : RE := .call (.path p) es
def rt (f : String) (es : List RE) : RE := call ["rt", f] es
def num (n : Nat) : RE := .int n none
def bool (b : Bool) : RE := .path [if b then "true" else "false"]
def sign (o : Cmp) (no : Bool) : String :=
  match o, no with | .eq, false => "==" | .eq, true => "!=" | .lt, false => "<" | .lt, true => ">=" | .le, false => "<=" | .le, true => ">"
/-- A literal of the operators' own small numbers. -/
def small : JE → Option RE
  | .big i nat => if nat && i < 2 ^ 64 || !nat && -2 ^ 63 ≤ i && i < 2 ^ 63 then some (if i < 0 then .un "-" (num i.natAbs) else num i.natAbs) else none
  | .prim .intOfNat [.big i _] => if i < 2 ^ 63 then some (num i.natAbs) else none
  | _ => none
/-- What `e` is a tail of, and after how many elements. -/
def tails : JE → JE × Nat
  | .mem e "tail" => ((tails e).1, (tails e).2 + 1)
  | e => (e, 0)

def base (d : Data) : List String := d.base.splitOn "::"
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
  match d.ctors with
  | [a, b] => if (d.ctors.lookup k).getD [] matches [] then some (e, if a.1 == k then b.1 else a.1, !yes) else some (e, k, yes)
  | _ => some (e, k, yes)

/-- Names for the fields of what constructor `k` made at `e`, the names in use, and what is known then. -/
def Cx.name (c : Cx) (e : JE) (k : String) : Option (List (String × String) × Data × Cx) := do
  let d ← (ty c e).bind c.data
  let p ← key e
  let hint (f : String) : String := if d.kind != .opt then f else match e with | .mem _ g => if g == "val" then "value" else g | _ => "value"
  let (fs, taken) := ((d.ctors.lookup k).getD []).foldl (init := (([] : List (String × String)), c.taken)) fun (fs, taken) (f, _) =>
    let y := c.free taken (hint f)
    (fs ++ [(f, y)], y :: taken)
  some (fs, d, { c with facts := (p, k, some fs) :: c.facts, taken })

/-! ## Expressions -/

mutual
/-- `e`, a value of type `t`. -/
def ex : Nat → Cx → Ty → JE → Option RE
  | 0, _, _, _ => none
  | n + 1, c, t, e =>
    -- a value of the type that it is known to have
    let on (c : Cx) (e : JE) : Option RE := do ex n c (← ty c e) e
    let side (c : Cx) (e : JE) (lit : Bool) : Option RE := match (if lit then small e else none) with | some x => some x | none => on c e
    let compare (o : Cmp) (no : Bool) (a b : JE) : Option RE := do some (.bin (sign o no) (← side c a ((small b).isNone)) (← side c b true))
    let strEq (no : Bool) (a b : JE) : Option RE := do
      if b matches .str "" then
        let x := RE.method (← ex n c .str a) "is_empty" []
        some (if no then .un "!" x else x)
      else some (.bin (if no then "!=" else "==") (← ex n c .str a) (← ex n c .str b))
    -- two characters, or numbers of fixed width
    let plain (o : Cmp) (no : Bool) (a b : JE) : Option RE := do
      let tyN (e : JE) : Option Ty := match e with | .num _ false => none | .num _ true => some .char | e => ty c e
      let ta := tyN a; let tb := tyN b
      let t := ta <|> tb
      let same := match ta, tb with | some a, some b => a == b | _, _ => true
      let side (e : JE) (t' : Option Ty) : Option RE := do
        match e, t with
        | .num n _, some .char => some (if same && decide n.isValidChar then .chr n else num n)
        | .num n _, _ => some (num n)
        | e, _ =>
          let x ← ex n c (t'.getD .char) e
          let cast := if same then (match a, b with | .num n _, _ | _, .num n _ => t == some .char && !decide n.isValidChar | _, _ => false) else true
          some (if cast then .cast x "u64" else x)
      some (.bin (sign o no) (← side a ta) (← side b tb))
    let isNull (e : JE) (no : Bool) : Option RE := do
      let t ← ty c e
      let d ← c.data t
      let (e, k) := if d.kind == .list then tails e else (e, 0)
      let x ← ex n c t e
      let un (q : RE) : RE := if no then .un "!" q else q
      if k > 0 then some (un (.method x "ends_at" [num k])) else
      match d.kind with
      | .opt => some (.method x (if no then "is_some" else "is_none") [])
      | _ => some (un (.method x "is_empty" []))
    match norm c e with
    | .var x => (c.vars.lookup x).map fun y => .path [y.1]
    | .big i nat =>
      let t := if nat then "Nat" else "Int"
      some (if i == 0 then .path [t, "ZERO"] else match small (.big i nat) with
        | some n => call [t, "from"] [n]
        | none => call [t, "lit"] [.str (toString i)])
    | .num n char => some (if char then .chr n else num n)
    | .str s => match t with
      | .str => some (.str s)
      | t => do let d ← c.data t; if d.shape == .enum then some (.path (c.ctor d s)) else none
    | .bool b => some (bool b)
    | .null => do
      match (← c.data t).kind with
      | .list => some (call ["rt", "List", "new"] []) | .map => some (call ["rt", "Map", "new"] []) | _ => some (.path ["None"])
    | .obj fs es => do
      let d ← c.data t
      let make (k : String) (es : List JE) : Option (List (String × RE)) := do
        let ts ← d.ctors.lookup k
        if ts.length ≠ es.length then none else some ((ts.map (·.1)).zip (← exs n c (ts.map (·.2)) es))
      let struct (p : List String) (fs : List (String × RE)) : RE := if fs.isEmpty then .path p else .struct p (fs.map fun (f, a) => (c.field f, a)) none
      match d.shape, d.kind, d.ctors, es with
      | .union, _, _, .str k :: es => if fs.head? == some "tag" then do some (struct (c.ctor d k) (← make k es)) else none
      | .struct, _, [(k, _)], _ => do some (struct (base d) (← make k es))
      | .nul, .opt, [_, (k, _)], _ => do some (call ["Some"] ((← make k es).map (·.2)))
      | .nul, .list, [_, (k, _)], _ => do some (rt "cons" ((← make k es).map (·.2)))
      | .nul, .map, [_, (k, _)], _ => do some (rt "node" ((← make k es).map (·.2)))
      | _, _, _, _ => none
    | .arr es => do match (← c.data t).ctors with
      | [(_, ts)] => if ts.length ≠ es.length then none else do some (.tuple (← exs n c (ts.map (·.2)) es))
      | _ => none
    | .spread e fs es => do
      let d ← c.data t
      match d.shape, d.ctors with
      | .struct, [(_, ts)] =>
        let new := ts.filterMap fun (f, t) => ((fs.zip es).lookup f).map fun e => (f, t, e)
        let as ← exs n c (new.map (·.2.1)) (new.map (·.2.2))
        let b ← ex n c t e
        some (.struct (base d) ((new.map (c.field ·.1)).zip as) (if new.length == ts.length then none else some b))
      | _, _ => none
    | .mem e f => do
      let t ← ty c e
      let d ← c.data t
      let named : Option RE := match c.known d e with | some (_, some fs) => (fs.lookup f).map fun y => .path [y] | _ => none
      match d.kind, d.shape with
      | .opt, _ => do match named with | some x => some x | none => some (.method (← ex n c t e) "unwrap" [])
      | _, .union => match named with
        | some x => some x
        | none => do some (.matchE (← ex n c t e) [([c.pattern d (← c.known d e).1 [(f, "x")]], .path ["x"]), ([.wild], .unreachable)])
      | .list, _ =>
        if f == "tail" then do some (.method (← ex n c t e) "tail" []) else
        let (e, k) := tails e
        let x ← ex n c t e
        some (if k == 0 then .method x "head" [] else .method x "nth" [num k])
      | .map, _ => do some (.field (.method (← ex n c t e) "node" []) f)
      | _, _ => do some (.field (← ex n c t e) (c.field f))
    | .idx e i => do some (.field (← on c e) (toString i))
    | .isNull e => isNull e false
    | .not (.isNull e) => isNull e true
    | .eqs (.mem e "tag") s => do
      let t ← ty c e
      let d ← c.data t
      if d.kind == .opt then some (.method (← ex n c t e) (if d.ctors.head?.map (·.1) == some s then "is_none" else "is_some") [])
      else some (.isMatch (← ex n c t e) [c.pattern d s []])
    | .eqs e s => do let t ← ty c e; some (.bin "==" (← ex n c t e) (.path (c.ctor (← c.data t) s)))
    | .not (.eqs (.mem e "tag") s) => do
      let d ← (ty c e).bind c.data
      match d.kind, d.ctors.find? (·.1 != s) with
      | .opt, some (k, _) => ex n c boolTy (.eqs (.mem e "tag") k)
      | _, _ => do some (.un "!" (← ex n c boolTy (.eqs (.mem e "tag") s)))
    | .not (.eqs e s) => do let t ← ty c e; some (.bin "!=" (← ex n c t e) (.path (c.ctor (← c.data t) s)))
    | .ncmp o a b => plain o false a b
    | .not (.ncmp o a b) => plain o true a b
    | .not (.prim .natEq [a, b]) | .not (.prim .intEq [a, b]) => compare .eq true a b
    | .not (.prim .natLt [a, b]) | .not (.prim .intLt [a, b]) => compare .lt true a b
    | .not (.prim .natLe [a, b]) | .not (.prim .intLe [a, b]) => compare .le true a b
    | .not (.prim .strEq [a, b]) => strEq true a b
    | .not e => do some (.un "!" (← ex n c boolTy e))
    | .and a b => do some (.bin "&&" (← ex n c boolTy a) (← ex n (c.learn true a) boolTy b))
    | .or a b => do some (.bin "||" (← ex n c boolTy a) (← ex n (c.learn false a) boolTy b))
    | .cond q a b =>
      let one (e : RE) : B := .mk [] (some e)
      let either : Option RE := do some (.ifE (← ex n c boolTy q) (one (← ex n (c.learn true q) t a)) (some (one (← ex n (c.learn false q) t b))))
      match c.test (norm c q) with
      | some (x, k, yes) => do
        let (a, b) := if yes then (a, b) else (b, a)
        let (fs, d, c') ← c.name x k
        let a' ← ex n c' t a
        let fs := fs.filter fun f => uses f.2 a'
        if fs.isEmpty then either
        else some (.ifLet (c.pattern d k fs) (← on c x) (one a') (some (one (← ex n (c.learn (!yes) q) t b))))
      | none => either
    | .call f es => do some (call [← c.fns.lookup f] (← exs n c (← c.sigs.lookup f).1 es))
    | .host f _ es => do some (.call (← on c f) (← exs n c (← ty c f).uncurry.1 es))
    | .prim o es =>
      let arith (s : String) (t : Ty) (a b : JE) : Option RE :=
        let side (e : JE) (lit : Bool) : Option RE := match (if lit then small e else none) with | some x => some x | none => ex n c t e
        do some (.bin s (← side a ((small b).isNone)) (← side b true))
      let wide (w : Nat) (e : JE) : Option RE := match e with
        | .prim (.uOfNat _) [.big n _] => some (.int (n.toNat % 2 ^ w) (some w))
        | e => ex n c (.u w) e
      let wrapping (m : String) (w : Nat) (a b : JE) : Option RE := do some (.method (← wide w a) m [← ex n c (.u w) b])
      match o, es with
      | .natAdd, [a, b] => arith "+" .nat a b | .intAdd, [a, b] => arith "+" .int a b
      | .natMul, [a, b] => arith "*" .nat a b | .intMul, [a, b] => arith "*" .int a b
      | .natSub, [a, b] => arith "-" .nat a b | .intSub, [a, b] => arith "-" .int a b
      | .natDiv, [a, b] => arith "/" .nat a b | .intDiv, [a, b] => arith "/" .int a b
      | .natMod, [a, b] => arith "%" .nat a b | .intMod, [a, b] => arith "%" .int a b
      | .natLt, [a, b] | .intLt, [a, b] => compare .lt false a b
      | .natLe, [a, b] | .intLe, [a, b] => compare .le false a b
      | .natEq, [a, b] | .intEq, [a, b] => compare .eq false a b
      | .strEq, [a, b] => strEq false a b
      | .strLt, [a, b] => do some (rt "str_lt" (← exs n c [.str, .str] [a, b]))
      | .strAppend, [a, b] => do some (.bin "+" (← ex n c .str a) (← ex n c .str b))
      | .intOfNat, [.big i _] => ex n c .int (.big i false)
      | .intOfNat, [a] => do some (call ["Int", "from"] [← ex n c .nat a])
      | .charToNat, [a] => do some (call ["Nat", "from"] [.cast (← ex n c .char a) "u64"])
      | .uToNat w, [a] => do
        let x ← ex n c (.u w) a
        some (call ["Nat", "from"] [if w == 64 then x else .cast x "u64"])
      | .intToNat, [a] => do some (.method (← ex n c .int a) "to_nat" [])
      | .uOfNat w, [.big n _] => some (num (n.toNat % 2 ^ w))
      | .uOfNat w, [.prim (.uToNat v) [x]] => do
        let x ← ex n c (.u v) x
        some (if v == w then x else .cast x s!"u{w}")
      | .uOfNat w, [.prim .charToNat [x]] => do
        let x := RE.cast (← ex n c .char x) "u32"
        some (if w == 32 then x else .cast x s!"u{w}")
      | .uOfNat w, [a] => do some (.method (← ex n c .nat a) s!"to_u{w}_wrapping" [])
      | .uAdd w, [a, b] => wrapping "wrapping_add" w a b
      | .uSub w, [a, b] => wrapping "wrapping_sub" w a b
      | .uMul w, [a, b] => wrapping "wrapping_mul" w a b
      | .uXor w, [a, b] => do some (.bin "^" (← ex n c (.u w) a) (← ex n c (.u w) b))
      | .uShr w, [a, b] => do
        let y ← match b with
          | .prim (.uOfNat _) [.big n _] => some (num (n.toNat % 2 ^ w % w))
          | _ => do some (RE.bin "&" (← ex n c (.u w) b) (num (w - 1)))
        some (.bin ">>" (← wide w a) y)
      | .strChars, [a] => do some (rt "chars" [← ex n c .str a])
      | .strOfChars, [a] => do some (rt "string" [← ex n c (listOf .char) a])
      | .natRepr, [a] => do some (.method (← ex n c .nat a) "to_string" [])
      | .charOfNat, [a] => do some (rt "char_of_nat" [← ex n c .nat a])
      | .arrEmpty _, [] => some (call ["rt", "Array", "new"] [])
      | .arrSize, [a] => do some (.method (← on c a) "size" [])
      | .arrGet, [a, .big i _] => do some (.index (← on c a) (num i.toNat))
      | .arrGet, [a, i] => do some (.index (← on c a) (rt "index" [← ex n c .nat i]))
      | .arrSet, [a, i, x] => do some (rt "set" (← exs n c [.nat, ← arrOf t, t] [i, x, a]))
      | .arrPush, [a, x] => do some (rt "push" (← exs n c [← arrOf t, t] [x, a]))
      | .arrAppend, [a, b] => do some (rt "append" (← exs n c [t, t] [a, b]))
      | .arrSlice, [a, i, j] => do some (rt "slice" (← exs n c [t, .nat, .nat] [a, i, j]))
      | .arrOfList, [a] => do some (rt "array" [← ex n c (listOf (← arrOf t)) a])
      | .arrToList, [a] => do some (rt "list_of" [← ex n c (.arr (← elemOf c t)) a])
      | .listRevAppend, [a, b] => if b matches .null then do some (rt "reverse" [← ex n c t a]) else do some (rt "reverse_onto" (← exs n c [t, t] [a, b]))
      | _, _ => none
def exs : Nat → Cx → List Ty → List JE → Option (List RE)
  | 0, _, _, _ => none
  | n + 1, c, ts, es => match ts, es with
    | [], [] => some []
    | t :: ts, e :: es => do some ((← ex n c t e) :: (← exs n c ts es))
    | _, _ => none
end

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
inductive Tail where | more | round | result | gives (x : String) deriving DecidableEq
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
/-- Whether statements read `x`, or what is after them does (`after`), before it gets a new value. -/
def live (x : String) (loop after : Bool) : List JS → Bool
  | [] => after
  | s :: ss => match s with
    | .const y _ e => reads x e || (y != x && live x loop after ss)
    | .decl y _ => y != x && live x loop after ss
    | .set y e => reads x e || (y != x && live x loop after ss)
    | .ret e => reads x e
    | .cont => loop
    | .block b => live x loop (live x loop after ss) b
    | .ifS q a b => reads x q || live x loop (live x loop after ss) a || live x loop (live x loop after ss) b
    | .switch k cs d => reads x k || liveC x loop (live x loop after ss) cs || live x loop (live x loop after ss) d
def liveC (x : String) (loop after : Bool) : List (String × List JS) → Bool | [] => false | (_, b) :: cs => live x loop after b || liveC x loop after cs
end

def Cx.declare (c : Cx) (x : String) (t : Ty) : Cx × String :=
  let y := c.free c.taken x
  ({ c.forget x with vars := (x, y, t) :: c.vars, taken := y :: c.taken }, y)
/-- The type that a `let` says: only a literal's says what it is. -/
def letTy (t : Ty) (e : JE) : List String := match t with
  | .u w => if e matches .num .. | .prim (.uOfNat _) _ then ["u" ++ toString w] else []
  | _ => []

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
    match key e, (ty c' e).bind c.data with
    | some p, some d =>
      if seen.contains p then settle on c c' seen es body
      else if (c.known d e).isSome then settle on c c' (p :: seen) es body
      else match c'.known d e with
        | none => settle on c c' (p :: seen) es body
        | some (k, _) => do
          let (b, pat, names) ← naming c' e k fun c'' => settle on c c'' (p :: seen) es body
          if names then some (after (.letElse pat (← on c' e) (gives .unreachable)) b) else some b
    | _, _ => settle on c c' seen es body

/-- Some statements. `last`: what comes after them; `later`: whether what is after them reads a variable. -/
def sts : Nat → F → Cx → Tail → (String → Bool) → List JS → Option B
  | 0, _, _, _, _, _ => none
  | n + 1, f, c, last, later, ss =>
    let on (c : Cx) (e : JE) : Option RE := do ex n c (← ty c e) e
    let assuming (last : Tail) (later : String → Bool) (qs : List (Bool × JE)) (b : List JS) : Option B :=
      settle on c (qs.foldl (fun c (v, q) => c.learn v q) c) [] ((qs.flatMap fun (v, q) => (says v (norm c q)).1 ++ (says v (norm c q)).2).map (·.1))
        fun c => sts n f c last later b
    let declared (x : String) (t : Ty) (rest : List JS) : Option B := do
      let (c, y) := c.declare x t
      some (after (.letS y [] none) (← sts n f c last later rest))
    let live (x : String) (ss : List JS) : Bool := live x (f.loop x) (later x) ss
    match ss with
    | [] => some (block [])
    | .const x t e :: rest => do
      let s ← ex n c t e
      let (c, y) := c.declare x t
      some (after (.letS y (letTy t e) (some s)) (← sts n f c last later rest))
    | .decl x t :: .block b :: rest =>
      let ys := b.dropLast.flatMap declares
      if giving x b && !ys.contains x && ys.all (fun y => !live y rest) then
        sts n f c last later (b.dropLast ++ .decl x t :: b.getLast?.toList ++ rest)
      else declared x t (.block b :: rest)
    | .decl x t :: .set y e :: rest => if x == y then sts n f c last later (.const x t e :: rest) else declared x t (.set y e :: rest)
    | .decl x t :: s :: rest =>
      if giving1 x s then do
        let (c, y) := c.declare x t
        let b ← sts n f c (.gives x) (live · rest) [s]
        some (after (.letS y [] (some (asValue b))) (← sts n f c last later rest))
      else declared x t (s :: rest)
    | .decl x t :: rest => declared x t rest
    | .set x e :: rest => do
      let (y, t) ← c.vars.lookup x
      let s ← ex n c t e
      if rest.isEmpty && last == .gives x then some (gives s)
      else some (after (.assign y s) (← sts n f (c.forget x) last later rest))
    | .ret e :: _ => do
      let s ← ex n c f.ret e
      some (if last == .result then gives s else block [.run (.ret s)])
    | .cont :: _ => some (block (if last == .round then [] else [.run .cont]))
    | .block b :: rest => do some (andThen (← sts n f c (last.no !rest.isEmpty) (live · rest) b) (← sts n f c last later rest))
    | .ifS q a b :: rest =>
      let alone := TypeScript.leaves a && b.isEmpty
      let la := last.no !rest.isEmpty
      let later' := (live · rest)
      let more (c : Cx) : Option B := sts n f c last later rest
      let q := norm c q
      match c.test q with
      | some (e, k, true) => do
        let (a, p, names) ← naming c e k fun c => sts n f c (la.no alone) later' a
        let test (b : Option B) : Option St := do if names then some (.run (.ifLet p (← on c e) a b)) else some (.run (.ifE (← ex n c boolTy q) a b))
        if alone then some (after (← test none) (← assuming last later [(false, q)] rest))
        else some (after (← test (orElse (← assuming la later' [(false, q)] b))) (← more c))
      | some (e, k, false) => do
        let a ← assuming (la.no alone) later' [(true, q)] a
        let (b', p, names) ← naming c e k fun c => if alone then more c else sts n f c la later' b
        if alone then some (after (← if names then do some (.letElse p (← on c e) a) else do some (.run (.ifE (← ex n c boolTy q) a none))) b')
        else some (after (.run (← if names then do some (.ifLet p (← on c e) b' (orElse a)) else do some (.ifE (← ex n c boolTy (norm c (.not q))) b' (orElse a)))) (← more c))
      | none => do
        let test ← ex n c boolTy q
        let a ← assuming (la.no alone) later' [(true, q)] a
        if alone then some (after (.run (.ifE test a none)) (← assuming last later [(false, q)] rest))
        else some (after (.run (.ifE test a (orElse (← assuming la later' [(false, q)] b)))) (← more c))
    | .switch k cs d :: rest => do
      let la := last.no !rest.isEmpty
      let later' := (live · rest)
      let other ← assuming la later' (cs.map fun (n, _) => (false, .eqs k n)) d
      let same (b : B) : Bool := Model.agreesB b other
      let (x, data, arms, value) ← match k with
        | .mem e "tag" => do
          let data ← (ty c e).bind c.data
          let arms ← cs.mapM fun (n', b) => do
            let (b, p, names) ← naming c e n' fun c => sts n f c la later' b
            some (n', [p], b, names)
          some (← on c e, data, arms, some e)
        | k => do
          let data ← (ty c k).bind c.data
          let arms ← cs.mapM fun (n', b) => do some (n', [Pat.path (c.ctor data n')], ← sts n f c la later' b, false)
          some (← on c k, data, arms, none)
      let arms := arms.filter fun (_, _, b, names) => names || !same b
      let others := (data.ctors.map (·.1)).filter fun n => !arms.any (·.1 == n)
      let arms := merge (arms.map (·.2))
      let final ← match others, value with
        | [], _ => some []
        | [n'], some e => do
          let (b, p, _) ← naming c e n' fun c => sts n f c la later' ((cs.lookup n').getD d)
          some [([p], b, true)]
        | [n'], none => some [([Pat.path (c.ctor data n')], other, false)]
        | _, _ => some [([Pat.wild], other, false)]
      let arms := arms ++ final
      let more ← sts n f c last later rest
      let arm : B → RE
        | .mk [.run (.ret e)] none => .ret e
        | .mk [] (some e) => if la == .result || (la matches .gives _) then e else .block (.mk [] (some e))
        | b => .block b
      let whole := after (.run (.matchE x (arms.map fun (ps, b, _) => (ps, arm b)))) more
      match arms with
      | [_] => some (andThen other more)
      -- which of two
      | [(ps, .mk [] (some (.path [a])), false), (_, .mk [] (some (.path [b])), false)] =>
        if la != .round && a == "true" && b == "false" then some (andThen (gives (.isMatch x ps)) more)
        else if la != .round && a == "false" && b == "true" then some (andThen (gives (.un "!" (.isMatch x ps))) more)
        else some whole
      | _ => some whole

/-- A function of type `ts → r`. -/
def fn (fuel : Nat) (c : Cx) (name : String) (f : JFn) (ts : List Ty) (r : Ty) : Option Read.Fn := do
  let (c, ps) := (f.params.zip ts).foldl (init := (c, ([] : List String))) fun (c, ps) (x, t) => let (c, y) := c.declare x t; (c, ps ++ [y])
  let start (x : String) : Bool := f.loop && (f.params.contains x || live x false false f.body)
  some ⟨name, ps, f.loop, ← sts fuel ⟨r, start⟩ c (if f.loop then .round else .result) (fun _ => false) f.body⟩

end Leanto.Backend.Rust.Tree
