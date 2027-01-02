import Leanto.Backend.Java.JavaFile
import tests.fixtures.small.Cover
/-!
# The model of Java, against Java

Methods made at random, of what gen writes, that call Rt.java, each other and functions that the host passes in.
`lean --run RandomJava.lean <dir> [<n> [<seed>]]` writes them as a program, `gen/M.java` and `Main.java`, that fails if a call of one gives
anything but what the model says of the method that `File.read` makes of its tree.
-/
open Leanto.Backend.Java Leanto.Backend.Java.Model Leanto.Backend.Dyn
attribute [local instance] javaDy javaHold

cover_model "../../../Leanto/Backend/Dyn/Model.lean" as CoveredRun broken
cover_model "../../../Leanto/Backend/Java/JavaModel.lean" as Covered broken
open Ast (Ty E S Item Method)

abbrev G := StateM StdGen
def upto (n : Nat) : G Nat := do let (k, g) := randNat (← get) 0 (n - 1); set g; return k
def pick {α} [Inhabited α] (xs : List α) : G α := return xs[← upto xs.length]!
def few {α} (n : Nat) (g : G α) : G (List α) := do (List.range (← upto n)).mapM fun _ => g

/-- `int`: a Java `int`; `opt`: a natural number or `null`, and `box` a `Long`; `longs`: a list of those; the types from `rcd` on are declared in `classes`. -/
inductive T where | nat | whole | u | int | bool | str | list | longs | arr | opt | box | flag | some | pair | rcd | num | cell | plain | shape deriving BEq, Inhabited
def types : List T := [.nat, .nat, .nat, .whole, .u, .u, .u, .int, .int, .bool, .str, .list, .longs, .arr, .opt, .box, .box, .flag, .some, .pair, .rcd, .num, .cell, .plain, .shape]
def big : Ty := .name "BigInteger"
def T.ty : T → Ty
  | .nat | .whole | .opt => big | .u => .name "long" | .int => .name "int" | .bool => .name "boolean" | .str => .name "String" | .list => .app "Rt.List" [big] | .longs => .app "Rt.List" [.name "Long"]
  | .arr => .app "Rt.Array" [big] | .box => .name "Long" | .flag => .name "Boolean" | .some => .app "Rt.Some" [big] | .pair => .app "Rt.Pair" [big, .name "String"] | .rcd => .name "Rec" | .num => .name "Num"
  | .cell => .app "Cell" [.name "Long"] | .plain => .name "Plain" | .shape => .name "Shape"
/-- `Rt.f(es)`, `e.f(es)` -/
def rt (f : String) (es : List E) : E := .call (.id ("Rt." ++ f)) es
def dot (e : E) (f : String) (es : List E := []) : E := .call (.mem e f) es
def null : E := .id "null"
def each (q : E → E) : E := .lambda "each" (q (.id "each"))
def nats : List Nat := [0, 1, 2, 3, 7, 10, 97, 255, 256, 0xd800, 0x1f600, 2 ^ 31, 2 ^ 32 - 1, 2 ^ 53, 2 ^ 63, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 70]
def small : List Nat := [0, 1, 1, 2, 3]
def longs : List Nat := [0, 1, 1, 2, 3, 7, 8, 255, 256, 2 ^ 31, 2 ^ 32 - 1, 2 ^ 32, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64 - 1]
def ints : List Nat := [0, 1, 2, 97, 98, 48, 39, 255, 0xd800, 0xfffd, 0x1f600, 2 ^ 31 - 1]
def strs : List String := ["", "a", "b", "ab", "\"", "\\n", "é", "a😀", "\ufffd", "\ue000", "\n", "#", "\\u0041"]
def plains : List String := ["RED", "GREEN", "BLUE"]

/-- Java that gives a value. -/
partial def code : Val → Option E
  | .int i => some (if 0 ≤ i ∧ i < 2 ^ 31 then .call (.id "BigInteger.valueOf") [.int i.toNat] else .id (number i))
  | .fix 64 n => some (.int n true) | .fix 32 n => if n < 2 ^ 31 then some (.int n) else none
  | .bool b => some (.id s!"{b}") | .str s => some (.str s) | .sym s => some (.id s!"Plain.{s}") | .nil => some null
  | .tup vs => do vs.foldlM (fun s v => return rt "push" [s, ← code v]) (rt "empty" [])
  | .data k fs => return .new k (k.startsWith "Rt." || k == "Cell") (← fs.mapM fun (_, v) => code v)
  | _ => none
/-- The same, outside of `M`. -/
partial def codeMain : Val → Option E
  | .int i => some (.new "BigInteger" false [.str s!"{i}"])
  | .fix 32 n => some (if n < 2 ^ 31 then .int n else .bin "-" (.un "-" (.int (2 ^ 32 - n - 1))) (.int 1))
  | .sym s => some (.id s!"M.Plain.{s}")
  | .tup vs => return rt "Array.of" (← vs.mapM codeMain)
  | .data k fs => return .new (if k.startsWith "Rt." then k else "M." ++ k) (k.startsWith "Rt." || k == "Cell") (← fs.mapM fun (_, v) => codeMain v)
  | v => code v
/-- What `Main.shown` makes of a value. -/
partial def shown : Val → Option String
  | .int i => some s!"{i}" | .fix 64 n => some s!"{signed 64 n}L" | .fix 32 n => some s!"{signed 32 n}i" | .bool b => some s!"{b}" | .sym s => some s!":{s}" | .nil => some "null"
  | .str s => some s!"\"{" ".intercalate (s.toList.map fun c => toString c.toNat)}\""
  | .tup vs => return s!"[{", ".intercalate (← vs.mapM shown)}]"
  | .data k fs => return s!"{k}({", ".intercalate (← fs.mapM fun (_, v) => shown v)})"
  | _ => none
partial def value : T → G Val
  | .nat => do return .int (← pick (← pick [small, nats]))
  | .whole => do let n ← pick (small ++ nats); return .int (if (← upto 2) == 0 then n else -n)
  | .u => do return .fix 64 (← pick longs)
  | .int => do return .fix 32 (← pick ints)
  | .bool => do return .bool ((← upto 2) == 0)
  | .str => do return .str (← pick strs)
  | .list => do return Model.ofItems (← few 5 (value .nat))
  | .longs => do return Model.ofItems (← few 5 (value .u))
  | .arr => do return .tup (← few 5 (value .nat))
  | .opt => do if (← upto 3) == 0 then return .nil else value .nat
  | .box => do if (← upto 3) == 0 then return .nil else value .u
  | .flag => do if (← upto 3) == 0 then return .nil else value .bool
  | .some => do if (← upto 3) == 0 then return .nil else return .data "Rt.Some" [("val", ← value .opt)]
  | .pair => do return .data "Rt.Pair" [("first", ← value .nat), ("second", ← value .str)]
  | .rcd => do return .data "Rec" [("a", ← value .nat), ("s", ← value .str)]
  | .num => do return .data "Num" [("w", .fix 64 ((← pick longs) % 2 ^ 32)), ("c", ← value .int), ("b", ← value .bool)]
  | .cell => do return .data "Cell" [("x", ← value .u)]
  | .plain => do return .sym (← pick plains)
  | .shape => do match ← upto 3 with
    | 0 => return .data "Shape.Dot" []
    | 1 => return .data "Shape.Circle" [("r", ← value .u)]
    | _ => return .data "Shape.Box" [("w", ← value .nat), ("h", ← value .box)]

structure Ctx where
  vars : List (String × T)
  /-- names for `h` as one of its records -/
  known : List (String × String) := []
  loops : List (String × T) := []
def Ctx.add (c : Ctx) (x : String) (t : T) : Ctx := { c with vars := (x, t) :: c.vars.filter (·.1 != x) }
def var (c : Ctx) (t : T) : G E := E.id <$> pick ((c.vars.filter (·.2 == t)).map (·.1))

/-- An expression of type `t`. -/
partial def exprOf (c : Ctx) (d : Nat) (t : T) : G E := do
  let e (t : T) := exprOf c (d - 1) t
  if d == 0 || (← upto 6) == 0 then
    if (← upto 4) != 0 then return ← var c t
    let v ← value t
    -- (`null` itself is no operand)
    if v matches .nil && [T.box, .flag].contains t then return ← var c t
    return (code v).getD (← var c t)
  if (← upto 10) == 0 then if let some (f, _) := c.loops.find? (·.2 == t) then return .call (.id f) [← e .list, ← e t, .id "f", .id "g"]
  let long (x : E) : E := .cast (.name "Long") x
  if (← upto 9) == 0 then
    -- (of two that may be `null` one side says that it is an object)
    if t == .box then return .cond (← e .bool) (← pick [null, long (← e .box), long (← e .u)]) (← pick [long (← e .box), long (← e .u)])
    if t == .u then return .cond (← e .bool) (← e (← pick [T.u, .box])) (← e (← pick [T.u, .box]))
    if t == .bool then return .cond (← e .bool) (← e (← pick [T.bool, .flag])) (← e (← pick [T.bool, .flag]))
    return .cond (← e .bool) (← e t) (← e t)
  let op (x y : T) (os : List String) : G E := return .bin (← pick os) (← e x) (← e y)
  let one : G T := pick [T.u, .u, .box, .int]
  let cmp := ["<", "<=", ">", ">="]; let eqs := ["==", "!="]
  let shape (k : String) : G E := return .cast (.name ("Shape." ++ k)) (← var c .shape)
  match t with
  | .nat | .whole => match ← upto 24 with
    | 0 => return rt "natSub" [← e .nat, ← e .nat]
    | 1 => return rt "natDiv" [← e .nat, ← e .nat]
    | 2 => return rt "natMod" [← e .nat, ← e .nat]
    | 3 => return rt "intToNat" [← e .whole]
    | 4 => return .call (.id "BigInteger.valueOf") [dot (← var c .arr) "size"]
    | 5 => return dot (← var c .arr) "get" [dot (← e .nat) "intValue"]
    | 6 => return dot (← var c .arr) "get" [.int (← upto 3)]
    | 7 => return dot (← var c .list) "head"
    | 8 => return dot (dot (← var c .list) "tail") "head"
    | 9 => return dot (← e .rcd) "a"
    | 10 | 11 => return rt "hostResult" [dot (.id "f") "apply" [← e .nat], .lambda "hv" (rt "badNat" [.id "hv"]), .str "a number"]
    | 12 => match c.known.find? (·.2 == "Box") with | some (y, _) => return dot (.id y) "w" | none => return dot (← shape "Box") "w"
    | 13 => return dot (← var c .pair) "first"
    | 14 => return ← var c .opt
    | 15 => return dot (← var c .some) "val"
    | 16 => return rt "ofU64" [← e .u]
    | 17 => return .call (.id "BigInteger.valueOf") [← e (← pick [T.u, .int])]
    | 18 => return rt (← pick ["intDiv", "intMod"]) [← e .whole, ← e .whole]
    | 19 => return dot (← e t) "mod" [← e .nat]
    | _ => return dot (← e t) (← pick (if t == .nat then ["add", "add", "multiply"] else ["add", "subtract", "multiply"])) [← e t]
  | .u => match ← upto 18 with
    | 0 => return dot (← e .nat) "longValue"
    | 1 | 2 => return .bin "&" (← e t) (.int (2 ^ (← pick [8, 16, 32]) - 1) true)
    | 3 | 4 => return .bin ">>>" (← e t) (.int (← upto 70))
    | 5 => return .bin ">>>" (← e t) (.bin "&" (← e t) (.int 63))
    | 6 => return .cast (.name "long") (← e (← pick [T.int, .box, .u]))
    | 7 => match c.known.find? (·.2 == "Circle") with | some (y, _) => return dot (.id y) "r" | none => return dot (← shape "Circle") "r"
    | 8 => return dot (← var c .longs) "head"
    | 9 => return dot (← var c .cell) "x"
    | 10 => return dot (← e .num) "w"
    | 11 => return ← var c .box
    | 12 => op .int .u ["+", "-", "*", "&", "^"]
    | _ => op t (← pick [T.u, .box]) ["+", "-", "*", "&", "^"]
  | .int => match ← upto 8 with
    | 0 => return rt "charOfNat" [← e .nat]
    | 1 => return dot (rt "chars" [← e .str]) "head"
    | 2 => return dot (← e .num) "c"
    | 3 => return .bin ">>>" (← e t) (.int (← upto 40))
    | 4 => let x ← e .nat; pick [dot x "signum", dot x "compareTo" [.id "b"]]
    | _ => op t t ["+", "-", "*", "&", "^"]
  | .bool => match ← upto 22 with
    | 0 | 1 => return .un "!" (← e t)
    | 2 | 3 => op t (← pick [T.bool, .flag]) ["&&", "||"]
    | 4 => return rt "strLt" [← e .str, ← e .str]
    | 5 | 6 => return .bin (← pick eqs) (← var c (← pick [T.list, .opt, .some, .box, .flag, .longs])) null
    | 7 | 8 => return .is (← var c .shape) (.name (← pick ["Shape.Dot", "Shape.Circle", "Shape.Box"])) none
    | 9 | 10 => return rt "hostResult" [dot (.id "g") "apply" [← e .nat, ← e .nat], .lambda "hv" (.bin "==" (.id "hv") null), .str "a boolean"]
    | 11 => return dot (← e .str) "equals" [← e .str]
    | 12 => return dot (← e .whole) "equals" [← e .whole]
    | 13 => let x ← e .whole; return .bin (← pick (cmp ++ eqs)) (← pick [dot x "compareTo" [← e .whole], dot x "signum"]) (.int 0)
    | 14 => op .plain .plain eqs
    | 15 => return .bin (← pick ["<", "==", "!=", ">="]) (← e .int) (.chr (← pick ['a', '0', '\'', '\\']))
    | 16 => return dot (← e .num) "b"
    | 17 => pick [rt "badArray" [← var c .arr, each fun x => rt "badNat" [x]], rt "badList" [← var c .list, each fun x => .bin "==" x null], rt "badChar" [← e .int]]
    -- (`==` of two that may be objects is refused)
    | 18 | 19 => return .bin (← pick eqs) (.cast (.name "long") (← e (← one))) (← e (← one))
    | _ => op (← pick [T.u, .int]) (← one) cmp
  | .str => match ← upto 6 with
    | 0 | 1 => return dot (← e .nat) "toString"
    | 2 => let l := rt "chars" [← e t]; return rt "string" [← pick [rt "reverse" [l], l]]
    | 3 => return dot (← e .rcd) "s"
    | 4 => return dot (← var c .pair) "second"
    | _ => op t t ["+"]
  | .list => match ← upto 7 with
    | 0 => return rt "reverse" [← e t]
    | 1 => return rt "reverseOnto" [← e t, ← e t]
    | 2 => return rt "listOf" [← var c .arr]
    | 3 => return dot (← var c t) "tail"
    | _ => return .new "Rt.List" true [← e .nat, ← e t]
  | .longs => match ← upto 4 with
    | 0 => return rt "reverse" [← e t] | 1 => return dot (← var c t) "tail" | _ => return .new "Rt.List" true [← e .u, ← e t]
  | .arr => match ← upto 8 with
    | 0 => return rt "set" [← e t, ← e .nat, ← e .nat]
    | 1 => return rt "append" [← e t, ← e t]
    | 2 | 3 => return rt "slice" [← e t, ← e .nat, ← e .nat]
    | 4 => return rt "array" [← e .list]
    | _ => return rt "push" [← e t, ← e .nat]
  | .opt => match ← upto 3 with | 0 => return dot (← var c .some) "val" | 1 => return null | _ => e .nat
  | .box => match ← upto 4 with | 0 => return dot (← var c .longs) "head" | 1 => return dot (← var c .cell) "x" | 2 => return dot (← shape "Box") "h" | _ => e .u
  | .flag => e .bool
  | .some => return .new "Rt.Some" true [← e .nat]
  | .pair => return .new "Rt.Pair" true [← e .nat, ← e .str]
  -- (a check of these refuses some)
  | .rcd => return .new "Rec" false [← e (← pick [T.nat, .nat, .whole]), ← e .str]
  | .num => return .new "Num" false [← e (← pick [T.u, .box]), ← e .int, ← e (← pick [T.bool, .flag])]
  | .cell => return .new "Cell" true [← e .u]
  | .plain => return .id s!"Plain.{← pick plains}"
  | .shape => match ← upto 3 with
    | 0 => return .new "Shape.Dot" false [] | 1 => return .new "Shape.Circle" false [← e .u] | _ => return .new "Shape.Box" false [← e .nat, ← e .box]

/-- Something new for a variable. (What `h` is has names, so it stays.) -/
def change (c : Ctx) : G S := do let (y, s) ← pick (c.vars.filter fun (x, _) => x != "l" && x != "h"); return .set (.id y) (← exprOf c 2 s)
/-- `x` has more than `w` bits. -/
def wide (x : E) (w : Nat) : E := .bin "!=" (.bin "&" x (.un "~" (.int (2 ^ w - 1) true))) (.int 0)
def refuse (x : E) : T → G (Option E)
  | .nat | .whole => some <$> pick [rt "badNat" [x], .bin "==" x null] | .u => return some (wide x 8) | .str => return some (rt "badString" [x]) | .rcd | .shape | .plain | .num => return some (.bin "==" x null)
  | .box => return some (.bin "||" (.bin "==" x null) (wide x 16)) | .opt => return some (.bin "&&" (.bin "!=" x null) (rt "badNat" [x]))
  | .pair => return some (.bin "||" (.bin "||" (.bin "==" x null) (rt "badNat" [dot x "first"])) (rt "badString" [dot x "second"]))
  | .arr => some <$> pick [rt "badArray" [x, each fun x => rt "badNat" [x]], .bin "==" x null] | .list => return some (rt "badList" [x, each fun x => rt "badNat" [x]]) | _ => return none
def refused (q : E) (place what : String) (x : E) : S := .ifS q [.throw (rt "refused" [.str place, .str what, x])] []
/-- Statements that return a `t`. -/
partial def body (c : Ctx) (d : Nat) (t : T) : G (List S) := do
  let more (c : Ctx) := body c (d - 1) t
  if d == 0 then return [.ret (← exprOf c 2 t)]
  let x := s!"x{d}"; let y := s!"y{d}"
  let as_ (k : String) : Ctx := { c with known := (y, k) :: c.known }
  let case (k : String) : Ast.Case := .type (.name ("Shape." ++ k)) y
  let q := exprOf c 2 .bool
  match ← upto 14 with
  | 0 | 1 | 2 => do let s ← pick types; return .decl x s.ty (some (← exprOf c 2 s)) :: (← more (c.add x s))
  | 3 => return (← change c) :: (← more c)
  | 4 => return .ifS (← q) [← change c, ← change c] [← change c] :: (← more c)
  | 5 => do
    let s ← pick types
    return .decl x s.ty none :: .ifS (← q) [← change c, .set (.id x) (← exprOf c 2 s)] [.set (.id x) (← exprOf c 2 s)] :: (← more (c.add x s))
  | 6 => return .ifS (.is (.id "h") (.name "Shape.Box") (some y)) (← more (as_ "Box")) [] :: (← more c)
  | 7 => return .ifS (.un "!" (.is (.id "h") (.name "Shape.Circle") (some y))) (← more c) [] :: (← more (as_ "Circle"))
  | 8 => return [.ifS (← q) (← more c) [.ifS (← q) (← more c) (← more c)]]
  | 9 => return .ifS (← q) (← more c) [] :: (← more c)
  | 10 =>
    let cs := [(case "Circle", ← more (as_ "Circle")), (case "Box", ← more (as_ "Box"))]; let last ← more c
    return [← pick [.switch (.id "h") (cs ++ [(.type (.name "Shape.Dot") s!"z{d}", last)]) none, .switch (.id "h") cs (some last)]]
  | 11 => return [.switch (← exprOf c 2 .plain) [(.consts ["RED", "BLUE"], ← more c)] (some (← more c))]
  -- (names of a block are free after it)
  | 12 => do let s ← pick types; return .block [.decl x s.ty (some (← exprOf c 2 s)), ← change (c.add x s)] :: (← more c)
  -- a check that lets some through
  | _ => do let (y, s) ← pick c.vars; match ← refuse (.id y) s with | some q => return refused q y "another" (.id y) :: (← more c) | none => more c

def params : List (String × T) := [("a", .nat), ("b", .nat), ("i", .whole), ("u", .u), ("w", .u), ("q", .bool), ("c", .int), ("s", .str), ("l0", .list), ("ls", .longs),
  ("xs", .arr), ("o", .opt), ("ol", .box), ("ob", .flag), ("so", .some), ("pr", .pair), ("r", .rcd), ("n", .num), ("ce", .cell), ("k", .plain), ("h", .shape)]
/-- Functions of the host: of one number, and of two. Some give what they shouldn't. -/
def host : Nat → List Val → Option Val
  | 0, [.int n] => some (.int (n * n + 1)) | 1, [.int n] => some (.int (n / 2)) | 4, [.int n] => some (.int (3 - n))
  | 2, [.int n, .int m] => some (.bool (n < m)) | 3, [.int n, .int m] => some (.bool ((n + m) % 2 == 0)) | 5, [.int _, .int _] => some .nil | _, _ => none

def callbacks : List (String × Ty) := [("f", .app "java.util.function.Function" [big, big]), ("g", .app "java.util.function.BiFunction" [big, big, .name "Boolean"])]
/-- A loop over a list, that gathers a `t`. -/
def loopFn (name : String) (t : T) : G Method := do
  let c : Ctx := { vars := ("l", .list) :: ("acc", t) :: params }
  let next : S := .set (.id "l") (dot (.id "l") "tail")
  let lets ← params.mapM fun (x, t) => return S.decl x t.ty (some ((code (← value t)).getD null))
  let skip ← if (← upto 2) == 0 then pure [S.ifS (← exprOf c 2 .bool) [next, .cont] []] else pure []
  let b := S.ifS (.bin "==" (.id "l") null) [.ret (.id "acc")] [] :: lets ++ [S.set (.id "a") (dot (.id "l") "head")] ++ skip ++ [S.set (.id "acc") (← exprOf c 2 t), next]
  return { mods := "private static", gives := t.ty, name, params := ("l", .app "Rt.List" [big]) :: ("acc", t.ty) :: callbacks, body := [.whileS (.id "true") b] }

def classes : List Item :=
  let record (mods n : String) (gs : List String) (fs : List (String × Ty)) (cs : List S) (of : List Ty := []) : Item := .record [] mods n gs fs of (if cs.isEmpty then [] else [.ctor [] "public" n none cs])
  let shape := record "record" (of := [.name "Shape"]) (gs := [])
  [record "public record" "Rec" [] [("a", big), ("s", .name "String")] [refused (rt "badNat" [.id "a"]) "a" "a number" (.id "a"), refused (rt "badString" [.id "s"]) "s" "a string" (.id "s")],
   record "public record" "Num" [] [("w", .name "long"), ("c", .name "int"), ("b", .name "boolean")] [refused (wide (.id "w") 32) "w" "a number of 32 bits" (.id "w")],
   record "public record" "Cell" ["A"] [("x", .name "A")] [refused (.bin "==" (.cast (.name "Long") (.cast (.name "Object") (.id "x"))) null) "x" "a long" (.id "x")],
   .enum [] "Plain" plains,
   .union [] "Shape" [] [shape "Dot" [] [], shape "Circle" [("r", .name "long")] [], shape "Box" [("w", big), ("h", .name "Long")] [refused (rt "badNat" [.id "w"]) "w" "a number" (.id "w")]]]
def main_ := r##"import java.math.BigInteger;
import java.util.function.BiFunction;
import java.util.function.Function;
import java.util.function.Supplier;
import leanto.Rt;
import gen.M;

public class Main {
  static int wrong = 0;

  static String shown(Object v) {
    if (v == null) return "null";
    if (v instanceof Long n) return n + "L";
    if (v instanceof Integer n) return n + "i";
    if (v instanceof String s) return "\"" + s.codePoints().mapToObj(Integer::toString).collect(java.util.stream.Collectors.joining(" ")) + "\"";
    if (v instanceof Enum<?> e) return ":" + e.name();
    if (v instanceof Rt.Array<?> a) return "[" + a.stream().map(Main::shown).collect(java.util.stream.Collectors.joining(", ")) + "]";
    if (v instanceof Record r) {
      try {
        var parts = new java.util.ArrayList<String>();
        for (var c : r.getClass().getRecordComponents()) parts.add(shown(c.getAccessor().invoke(r)));
        return r.getClass().getCanonicalName().replace("leanto.Rt.", "Rt.").replace("gen.M.", "") + "(" + String.join(", ", parts) + ")";
      } catch (ReflectiveOperationException e) {
        throw new AssertionError(e);
      }
    }
    return v.toString();
  }

  static void is(String name, String want, Supplier<Object> f) {
    String got;
    try {
      got = shown(f.get());
    } catch (RuntimeException e) {
      got = "throws " + e;
    }
    if (!got.equals(want) && ++wrong < 6) System.err.println(name + ": " + got + ", and the model gives " + want);
  }

  @SafeVarargs
  static void isnt(String fault, String[] want, Supplier<Object>... fs) {
    for (int k = 0; k < fs.length; k++) {
      try {
        if (!shown(fs[k].get()).equals(want[k])) return;
      } catch (RuntimeException e) {
        return;
      }
    }
    wrong++;
    System.err.println("the model can have this wrong, and no program shows it: " + fault);
  }

  static final Function<BigInteger, BigInteger> F0 = n -> n.multiply(n).add(BigInteger.ONE);
  static final Function<BigInteger, BigInteger> F1 = n -> Rt.intDiv(n, BigInteger.TWO);
  static final BiFunction<BigInteger, BigInteger, Boolean> F2 = (n, m) -> n.compareTo(m) < 0;
  static final BiFunction<BigInteger, BigInteger, Boolean> F3 = (n, m) -> !n.add(m).testBit(0);
  static final Function<BigInteger, BigInteger> F4 = n -> BigInteger.valueOf(3).subtract(n);
  static final BiFunction<BigInteger, BigInteger, Boolean> F5 = (n, m) -> null;

"##

/-- Methods that take the branches of the models that the random ones don't: what each returns, and its body. -/
def chosen : List (T × List S) :=
  let ret (e : E) : List S := [.ret e]
  let object (t : Ty) (x : String) : E := .cast t (.cast (.name "Object") (.id x))
  let map : S := .decl "m" (.app "Rt.Map" [big, .name "String"]) (some (.new "Rt.Map" true [.id "a", .id "b", .id "s", .new "Rt.Map" true [.id "a", .id "a", .id "s", null, null], null]))
  let isNull (x : E) : E := .bin "==" x null
  [(.bool, ret (.is (.id "so") (.name "Rt.Some") none)),
   (.bool, ret (rt "badNat" [.id "o"])),
   (.bool, ret (.bin "&&" (.bin "&&" (rt "badChar" [null]) (rt "badString" [null])) (rt "badArray" [null, each isNull]))),
   (.int, ret (object (.name "Integer") "c")),
   (.flag, ret (object (.name "Boolean") "q")),
   (.opt, ret (object big "o")),
   (.str, ret (object (.name "String") "s")),
   (.arr, ret (object (.app "Rt.Array" [big]) "xs")),
   (.arr, [.decl "ys" (.app "Rt.Array" [big]) (some (rt "Array.copyOf" [.id "xs"])), .ret (.id "ys")]),
   (.bool, [map, .ret (rt "badMap" [.id "m", each fun x => rt "badString" [dot x "val"], .str "m"])]),
   (.bool, [map, .ret (rt "badMap" [.id "m", each fun x => isNull (dot x "left"), .str "m"])]),
   -- (the numbers that Java has names for, and a `null` where Java wants a number or a constant)
   (.nat, ret (["ZERO", "ONE", "TWO", "TEN"].foldl (fun e n => .call (.mem (.call (.mem e "multiply") [.id "a"]) "add") [.id ("BigInteger." ++ n)]) (.id "b"))),
   (.u, ret (.id "ol")),
   (.nat, [.decl "p" (.name "Plain") (some null), .switch (.id "p") [(.consts (plains.take 1), ret (.id "a"))] (some (ret (.id "b")))]),
   -- (numbers of two sizes, the first of them less than 0, and a sum that is too large)
   (.u, ret (.bin "+" (.bin "-" (.int 0) (.int 1)) (.id "u"))),
   (.u, ret (.bin "+" (.id "u") (.bin "-" (.int 0) (.int 1)))),
   (.u, ret (.cast (.name "long") (.bin "-" (.int 0) (.int 1)))),
   (.u, ret (.bin ">>>" (.bin "+" (.bin "-" (.int 0) (.int 1)) (.id "u")) (.int 1))),
   (.arr, ret (rt "slice" [.id "xs", .id "i", .id "b"])), (.arr, ret (rt "slice" [.id "xs", .id "b", .id "i"])),
   -- (and some that would show what is wrong with a model: `blind`)
   (.u, ret (dot (.call (.id "BigInteger.valueOf") [.bin "-" (.int 0 true) (.int 1 true)]) "longValue")),
   (.arr, ret (rt "set" [.id "xs", .call (.id "BigInteger.valueOf") [dot (.id "xs") "size"], .id "a"]))]
/-- The faults that no program can show, and why: of the model that three languages share, and of this one's own. -/
def blindRun : List (String × String) := [
  ("isOf: ((M.cls u).map (·.kinds.contains t)).getD (Dy.isA v t), its argument alone", "JavaFile.lean refuses `instanceof` of an interface"),
  ("isLabel: (a = b), turned around", "a `switch` is on a constant or on records (JavaFile.lean)"),
  ("isLabel: (a = b), turned around (2)", "a `switch` is on a constant or on records (JavaFile.lean)"),
  ("isLabel: false, true", "a `switch` is on a constant or on records (JavaFile.lean)"),
  ("isCase: isLabel v u, arguments 1 and 2 changed for each other", "it is the same question"),
  ("isCase: false, true", "a `switch` is on a constant or on records (JavaFile.lean)"),
  ("renewed: …", "Java has no `with`"),
  ("eval: c.copies && …", "Java has no `with`"),
  ("eval: held v, its argument alone", "Java's compiler refuses to read a variable that has no value"),
  ("eval: Dy.slice v i, arguments 1 and 2 changed for each other", "Java's is Rt.java's `slice`"),
  ("stmt: ts.any (isOf M v), turned around", "JavaFile.lean writes what a name in a pattern stands for in its place")]
def blind : List (String × String) := [
  ("fn: 0 ≤ a ∧ 0 ≤ b…", "Java.lean's `natDiv` and `natMod` say what Rt.java's do of less than 0 too"),
  ("heads: false, true", "a list's tail is a list, by its type"),
  ("int: k < 2 ^ 31, ≤", "Java's compiler refuses a number that its type doesn't hold"),
  ("int: 2, 3", "Java's compiler refuses a number that its type doesn't hold"),
  ("int: 31, 32", "Java's compiler refuses a number that its type doesn't hold"),
  ("int: k < 2 ^ 64, ≤", "Java's compiler refuses a number that its type doesn't hold"),
  ("int: 2, 3 (2)", "Java's compiler refuses a number that its type doesn't hold"),
  ("int: 64, 65", "Java's compiler refuses a number that its type doesn't hold"),
  ("binop: max v w, arguments 1 and 2 changed for each other", "it is the same question"),
  ("index: n < 2 ^ 31, ≤", "no array has an element there"),
  ("index: 2, 3", "no array has an element there"),
  ("index: 31, 32", "no array has an element there"),
  ("method: some (sign (a - b)), its argument alone", "Lean writes the `some` itself"),
  ("fn: 64, 65", "only whether it is one is asked"),
  ("fn: .fix 64 n, arguments 1 and 2 changed for each other", "only whether it is one is asked"),
  ("fn: 32, 33", "only whether it is one is asked"),
  ("fn: .fix 32 n, arguments 1 and 2 changed for each other", "only whether it is one is asked"),
  ("fn: a < 0, ≤", "0 is given for 0 in both ways"),
  ("fn: 0, 1 (5)", "0 is given for 0 in both ways"),
  ("fn: some (ofItems (s.toList.map fun c => .fix 32 c.toNat)), its argument alone", "Lean writes the `some` itself")]
/-- The branches of the shared evaluator that nothing here can take, and why. -/
def neverRun : List (String × String) := [
  ("isLabel: decide (a = b)", "a `switch` is on a constant or on records (JavaFile.lean)"),
  ("isLabel: decide (a = b) (2)", "a `switch` is on a constant or on records (JavaFile.lean)"),
  ("isLabel: false", "a `switch` is on a constant or on records (JavaFile.lean)"),
  ("isCase: false", "a `switch` is on a constant or on records (JavaFile.lean)"),
  ("named: (y, v) :: ρ", "JavaFile.lean writes what a name in a pattern stands for in its place"),
  ("eval: (eval n M ρ a).bind fun v => (eval n M ρ i).bind fun i => (eval n M ρ j)…", "Java's is Rt.java's `slice`"),
  ("eval: (evals n M ρ es).map .tup", "Java's arrays are Rt.java's"),
  ("eval: some (clsVal c)", "a class is no value"),
  ("eval: M.host k vs (2)", "a function is called with `apply`"),
  ("eval: make n M f vs", "an object is made with `new`"),
  ("kwargs: …", "Java has no `with`"),
  ("eval: (renewed …", "Java has no `with`"),
  ("eval: (M.cls t).bind fun c => …", "Java has no `with`"),
  ("eval: (eval n M ρ e).bind fun v => (kwargs …", "Java has no `with`"),
  ("evals: (evals n M ρ es).map (us ++ ·)", "Java has no `*xs`"),
  ("evals: (eval n M ρ e).bind fun v => match …", "Java has no `*xs`"),
  ("stmt: stmts n M ρ b", "JavaFile.lean writes a block's statements in its place"),
  ("stmt: stmts n M ((y, v) :: ρ) a", "JavaFile.lean writes what a name in a pattern stands for in its place"),
  ("stmt: stmts n M ρ b (2)", "JavaFile.lean writes what a name in a pattern stands for in its place"),
  ("stmt: (eval n M ρ e).bind fun v => if ts.any …", "JavaFile.lean writes what a name in a pattern stands for in its place")]
/-- The same, of the language's own model. -/
def never : List (String × String) := [
  ("pair: …", "it is how Java holds a pair, for the proofs: a program makes one with `new`"),
  ("heads: ([], false)", "a list's tail is a list, by its type")]

def main (args : List String) : IO UInt32 := do
  let n := (args[1]?.bind String.toNat?).getD Small.Cover.programs
  let mut g := mkStdGen ((args[2]?.bind String.toNat?).getD 1)
  let dir : System.FilePath := (args.headD "." : String)
  let mut methods : List Method := []
  let mut tries : Array (Nat × List (List Val × List Nat)) := #[]
  let method (i : Nat) (t : T) (b : List S) : Method := { mods := "public static", gives := t.ty, name := s!"f{i}", params := params.map (fun (x, t) => (x, t.ty)) ++ callbacks, body := b }
  for i in List.range n do
    let make : G (List Method × List (List Val × List Nat)) := do
      let t ← pick types; let s ← pick types
      let loops ← [t, s].zipIdx.mapM fun (t, k) => return (s!"l{i}_{k}", ← loopFn s!"l{i}_{k}" t, t)
      let b ← body { vars := params, loops := loops.map fun (n, _, t) => (n, t) } 4 t
      return (loops.map (·.2.1) ++ [method i t b], ← (List.range 8).mapM fun _ => return (← params.mapM (value ·.2), [← pick [0, 1, 0, 1, 4], ← pick [2, 3, 2, 3, 5]]))
    let ((texts, argss), g') := make.run g
    g := g'
    methods := methods ++ texts
    tries := tries.push (i, argss)
  for ((t, b), i) in chosen.zipIdx n do
    let (argss, g') := ((List.range 12).mapM fun _ => return (← params.mapM (value ·.2), [0, 2]) : G (List (List Val × List Nat))).run g
    g := g'
    methods := methods ++ [method i t b]
    tries := tries.push (i, argss)
  let numbers := (nats.flatMap fun (n : Nat) => [(n : Int), -n]).eraseDups.filter (![0, 1, 2, 10].contains ·) |>.map numberDecl
  let file : Ast.File := { package := "gen", imports := importsOf, name := "M", has := numbers ++ [.ctor [] "private" "M" (some []) []] ++ classes ++ methods.map .method }
  IO.FS.createDirAll (dir / "gen")
  IO.FS.writeFile (dir / "gen" / "M.java") file.text
  let p := File.partsOf file
  unless (File.odd file p).isEmpty do IO.eprintln s!"{File.odd file p}"; return 1
  let f := File.read ⟨"", p⟩ []
  unless f.not.isEmpty do IO.eprintln s!"{f.not}"; return 1
  let fns := f.fns.toArray
  let mut known := 0
  let mut asked : Array (Small.Cover.Call String) := #[]
  let mut taken : Std.HashSet Nat := {}
  let mut out := main_
  for (i, argss) in tries do
    let own := if i < n then [fns[3 * i]!, fns[3 * i + 1]!, fns[3 * i + 2]!] else [fns[2 * n + i]!]
    out := out ++ s!"  static void t{i}() \{\n"
    for (vs, ks) in argss do
      if let some us := vs.mapM (fun v => (codeMain v).map E.text) then
        let text := s!"M.f{i}({", ".intercalate (us ++ ks.map fun k => s!"F{k}")})"
        asked := asked.push ⟨s!"f{i}", text, (call 400 ⟨own, Tree.rtClasses ++ f.classes, host⟩ s!"f{i}" (vs ++ ks.map .fn)).bind shown,
          fun _ => (@Leanto.Backend.CoveredRun.call Covered.javaDy 400 ⟨own, Tree.rtClasses ++ f.classes, host⟩ s!"f{i}" (vs ++ ks.map .fn)).bind shown⟩
      if let some v := call 400 ⟨own, Tree.rtClasses ++ f.classes, host⟩ s!"f{i}" (vs ++ ks.map .fn) then
        let some w := shown v | IO.eprintln s!"f{i} gives {repr v}"; return 1
        let some us := vs.mapM (fun v => (codeMain v).map E.text) | IO.eprintln s!"no value"; return 1
        let (again, hits) ← Small.Cover.taking fun _ => @Leanto.Backend.CoveredRun.call Covered.javaDy 400 ⟨own, Tree.rtClasses ++ f.classes, host⟩ s!"f{i}" (vs ++ ks.map .fn)
        unless again == some v do IO.eprintln s!"f{i}: the model with its branches noted gives something else"; return 1
        taken := taken.insertMany hits
        known := known + 1
        out := out ++ s!"    is(\"f{i}\", {Ast.strText w}, () -> M.f{i}({", ".intercalate (us ++ ks.map fun k => s!"F{k}")}));\n"
    out := out ++ "  }\n\n"
  -- (fewer programs, or others, may miss a branch that is rare)
  let mut told := ""
  let mut asks : List (String × List (String × String)) := []
  let rules := Leanto.Backend.CoveredRun.rules ++ Covered.rules
  let took := (rules.filter (taken.contains ·.at_)).length
  if args.length ≤ 1 then
    let wrong := Small.Cover.wrong "Leanto/Backend/Dyn/Model.lean" Leanto.Backend.CoveredRun.rules taken neverRun ++ Small.Cover.wrong "Leanto/Backend/Java/JavaModel.lean" Covered.rules taken never
    for w in wrong do IO.eprintln w
    unless wrong.isEmpty do return 1
    let some (what, more) ← Small.Cover.judge [("Leanto/Backend/Dyn/Model.lean", Leanto.Backend.CoveredRun.faults, blindRun), ("Leanto/Backend/Java/JavaModel.lean", Covered.faults, blind)] asked | return 1
    told := s!"; {what}"
    asks := more
  -- a model that says nothing is not one that agrees
  if known < 2 * n then IO.eprintln s!"the model gives only {known} of {8 * n}"; return 1
  out := out ++ s!"  public static void main(String[] args) \{\n{String.join ((List.range (n + chosen.length)).map fun i => s!"    t{i}();\n")}{String.join (asks.map fun (fault, cs) => s!"    isnt({Ast.strText fault}, new String[] \{{", ".intercalate (cs.map (Ast.strText ·.1))}}, {", ".intercalate (cs.map fun (_, text) => s!"() -> {text}")});\n")}    if (wrong > 0) \{\n      System.err.println(wrong + \" wrong\");\n      System.exit(1);\n    }\n"
  IO.FS.writeFile (dir / "Main.java") (out ++ s!"    System.out.println(\"the model gives what Java's program gives: {known} calls of {n + chosen.length} methods, on {took} of the {rules.length} branches{told}\");\n  }\n}\n")
  return 0
