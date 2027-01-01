import Leanto.Backend.Java.JavaFile
import tests.fixtures.small.Cover
/-!
# The model of Java, against Java

Methods made at random, of what gen writes, that call Rt.java, each other and functions that the host passes in.
`lean --run RandomJava.lean <dir> [<n> [<seed>]]` writes them as a program, `gen/M.java` and `Main.java`, that fails if a call of one gives
anything but what the model says of the method that `File.parse` and `File.read` make of its text.
-/
open Leanto.Backend.Java Leanto.Backend.Java.Model Leanto.Backend.Dyn Leanto.Backend.Check.Read
attribute [local instance] javaDy javaHold

cover_model "../../../Leanto/Backend/Dyn/Model.lean" as CoveredRun broken
cover_model "../../../Leanto/Backend/Java/JavaModel.lean" as Covered broken

abbrev G := StateM StdGen
def upto (n : Nat) : G Nat := do let (k, g) := randNat (← get) 0 (n - 1); set g; return k
def pick {α} [Inhabited α] (xs : List α) : G α := return xs[← upto xs.length]!
def few {α} (n : Nat) (g : G α) : G (List α) := do (List.range (← upto n)).mapM fun _ => g

/-- `int`: a Java `int`; `opt`: a natural number or `null`, and `box` a `Long`; `longs`: a list of those; the types from `rcd` on are declared in `classes`. -/
inductive T where | nat | whole | u | int | bool | str | list | longs | arr | opt | box | flag | some | pair | rcd | num | cell | plain | shape deriving BEq, Inhabited
def types : List T := [.nat, .nat, .nat, .whole, .u, .u, .u, .int, .int, .bool, .str, .list, .longs, .arr, .opt, .box, .box, .flag, .some, .pair, .rcd, .num, .cell, .plain, .shape]
def T.text : T → String
  | .nat | .whole | .opt => "BigInteger" | .u => "long" | .int => "int" | .bool => "boolean" | .str => "String" | .list => "Rt.List<BigInteger>" | .longs => "Rt.List<Long>"
  | .arr => "Rt.Array<BigInteger>" | .box => "Long" | .flag => "Boolean" | .some => "Rt.Some<BigInteger>" | .pair => "Rt.Pair<BigInteger, String>" | .rcd => "Rec" | .num => "Num" | .cell => "Cell<Long>"
  | .plain => "Plain" | .shape => "Shape"
def nats : List Nat := [0, 1, 2, 3, 7, 10, 97, 255, 256, 0xd800, 0x1f600, 2 ^ 31, 2 ^ 32 - 1, 2 ^ 53, 2 ^ 63, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 70]
def small : List Nat := [0, 1, 1, 2, 3]
def longs : List Nat := [0, 1, 1, 2, 3, 7, 8, 255, 256, 2 ^ 31, 2 ^ 32 - 1, 2 ^ 32, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64 - 1]
def ints : List Nat := [0, 1, 2, 97, 98, 48, 39, 255, 0xd800, 0xfffd, 0x1f600, 2 ^ 31 - 1]
def strs : List String := ["", "a", "b", "ab", "\"", "\\n", "é", "a😀", "\ufffd", "\ue000", "\n", "#", "\\u0041"]
def plains : List String := ["RED", "GREEN", "BLUE"]

/-- Java that gives a value: in `M`, or in `Main`. -/
partial def code (main : Bool) : Val → Option String
  | .int i => some (if main then s!"new BigInteger(\"{i}\")" else if 0 ≤ i ∧ i < 2 ^ 31 then s!"BigInteger.valueOf({i})" else number i)
  | .fix 64 n => some (long n) | .fix 32 n => if n < 2 ^ 31 then some s!"{n}" else if main then some s!"({(n : Int) - 2 ^ 32})" else none
  | .bool b => some s!"{b}" | .str s => some (quote s) | .sym s => some s!"{if main then "M." else ""}Plain.{s}" | .nil => some "null"
  | .tup vs => do if main then return s!"Rt.Array.of({", ".intercalate (← vs.mapM (code main))})" else vs.foldlM (fun s v => return s!"Rt.push({s}, {← code main v})") "Rt.empty()"
  | .data k fs => return s!"new {if main && !k.startsWith "Rt." then "M." else ""}{k}{if k.startsWith "Rt." || k == "Cell" then "<>" else ""}({", ".intercalate (← fs.mapM fun (_, v) => code main v)})"
  | _ => none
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
def var (c : Ctx) (t : T) : G String := pick ((c.vars.filter (·.2 == t)).map (·.1))

/-- An expression of type `t`; `bare`: it needs no brackets where it is. -/
partial def exprOf (c : Ctx) (d : Nat) (t : T) (bare : Bool := false) : G String := do
  let e (t : T) := exprOf c (d - 1) t
  let a (t : T) := exprOf c (d - 1) t true
  let par (s : String) := if bare then s else s!"({s})"
  if d == 0 || (← upto 6) == 0 then
    if (← upto 4) != 0 then return ← var c t
    let v ← value t
    -- (`null` itself is no operand)
    if v matches .nil && [T.box, .flag].contains t then return ← var c t
    return (code false v).getD (← var c t)
  if (← upto 10) == 0 then if let some (f, _) := c.loops.find? (·.2 == t) then return s!"{f}({← a .list}, {← a t}, f, g)"
  if (← upto 9) == 0 then
    -- (of two that may be `null` one side says that it is an object)
    if t == .box then return par s!"{← e .bool} ? {← pick ["null", s!"(Long) {← e .box}", s!"(Long) {← e .u}"]} : {← pick [s!"(Long) {← e .box}", s!"(Long) {← e .u}"]}"
    if t == .u then return par s!"{← e .bool} ? {← e (← pick [T.u, .box])} : {← a (← pick [T.u, .box])}"
    if t == .bool then return par s!"{← e .bool} ? {← e (← pick [T.bool, .flag])} : {← a (← pick [T.bool, .flag])}"
    return par s!"{← e .bool} ? {← a t} : {← a t}"
  -- operators group as they do where nothing says otherwise
  let op (x y : T) (os : List String) : G String := return par s!"{← exprOf c (d - 1) x (← upto 3 <&> (· == 0))} {← pick os} {← e y}"
  let one : G T := pick [T.u, .u, .box, .int]
  match t with
  | .nat | .whole => match ← upto 24 with
    | 0 => return s!"Rt.natSub({← a .nat}, {← a .nat})"
    | 1 => return s!"Rt.natDiv({← a .nat}, {← a .nat})"
    | 2 => return s!"Rt.natMod({← a .nat}, {← a .nat})"
    | 3 => return s!"Rt.intToNat({← a .whole})"
    | 4 => return s!"BigInteger.valueOf({← var c .arr}.size())"
    | 5 => return s!"{← var c .arr}.get({← e .nat}.intValue())"
    | 6 => return s!"{← var c .arr}.get({← upto 3})"
    | 7 => return s!"{← var c .list}.head()"
    | 8 => return s!"{← var c .list}.tail().head()"
    | 9 => return s!"{← e .rcd}.a()"
    | 10 | 11 => return s!"Rt.hostResult(f.apply({← a .nat}), hv -> Rt.badNat(hv), \"a number\")"
    | 12 => match c.known.find? (·.2 == "Box") with | some (y, _) => return s!"{y}.w()" | none => return s!"((Shape.Box) {← var c .shape}).w()"
    | 13 => return s!"{← var c .pair}.first()"
    | 14 => return ← var c .opt
    | 15 => return s!"{← var c .some}.val()"
    | 16 => return s!"Rt.ofU64({← a .u})"
    | 17 => return s!"BigInteger.valueOf({← a (← pick [T.u, .int])})"
    | 18 => return s!"Rt.{← pick ["intDiv", "intMod"]}({← a .whole}, {← a .whole})"
    | 19 => return s!"{← e t}.mod({← a .nat})"
    | _ => return s!"{← e t}.{← pick (if t == .nat then ["add", "add", "multiply"] else ["add", "subtract", "multiply"])}({← a t})"
  | .u => match ← upto 18 with
    | 0 => return s!"{← e .nat}.longValue()"
    | 1 | 2 => return par s!"{← e t} & {mask (← pick [8, 16, 32])}"
    | 3 | 4 => return par s!"{← e t} >>> {← upto 70}"
    | 5 => return par s!"{← e t} >>> ({← e t} & 63)"
    | 6 => return par s!"(long) {← e (← pick [T.int, .box, .u])}"
    | 7 => match c.known.find? (·.2 == "Circle") with | some (y, _) => return s!"{y}.r()" | none => return s!"((Shape.Circle) {← var c .shape}).r()"
    | 8 => return s!"{← var c .longs}.head()"
    | 9 => return s!"{← var c .cell}.x()"
    | 10 => return s!"{← e .num}.w()"
    | 11 => return ← var c .box
    | 12 => return par s!"{← e .int} {← pick ["+", "-", "*", "&", "^"]} {← e .u}"
    | _ => op t (← pick [T.u, .box]) ["+", "-", "*", "&", "^"]
  | .int => match ← upto 8 with
    | 0 => return s!"Rt.charOfNat({← a .nat})"
    | 1 => return s!"Rt.chars({← a .str}).head()"
    | 2 => return s!"{← e .num}.c()"
    | 3 => return par s!"{← e t} >>> {← upto 40}"
    | 4 => return s!"{← e .nat}.{← pick ["signum()", "compareTo(b)"]}"
    | _ => op t t ["+", "-", "*", "&", "^"]
  | .bool => match ← upto 22 with
    | 0 | 1 => return par s!"!{← e t}"
    | 2 | 3 => op t (← pick [T.bool, .flag]) ["&&", "||"]
    | 4 => return s!"Rt.strLt({← a .str}, {← a .str})"
    | 5 | 6 => return par s!"{← var c (← pick [T.list, .opt, .some, .box, .flag, .longs])} {← pick ["==", "!="]} null"
    | 7 | 8 => return par s!"{← var c .shape} instanceof {← pick ["Shape.Dot", "Shape.Circle", "Shape.Box"]}"
    | 9 | 10 => return s!"Rt.hostResult(g.apply({← a .nat}, {← a .nat}), hv -> hv == null, \"a boolean\")"
    | 11 => return s!"{← e .str}.equals({← a .str})"
    | 12 => return s!"{← e .whole}.equals({← a .whole})"
    | 13 => return par s!"{← e .whole}.{← pick [s!"compareTo({← a .whole})", "signum()"]} {← pick ["<", "<=", ">", ">=", "==", "!="]} 0"
    | 14 => return par s!"{← e .plain} {← pick ["==", "!="]} {← e .plain}"
    | 15 => return par s!"{← e .int} {← pick ["<", "==", "!=", ">="]} {← pick ["'a'", "'0'", "'\\''"]}"
    | 16 => return s!"{← e .num}.b()"
    | 17 => return s!"{← pick [s!"Rt.badArray({← var c .arr}, each -> Rt.badNat(each))", s!"Rt.badList({← var c .list}, each -> each == null)", s!"Rt.badChar({← a .int})"]}"
    -- (`==` of two that may be objects is refused)
    | 18 | 19 => return par s!"(long) {← e (← one)} {← pick ["==", "!="]} {← e (← one)}"
    | _ => return par s!"{← e (← pick [T.u, .int])} {← pick ["<", "<=", ">", ">="]} {← e (← one)}"
  | .str => match ← upto 6 with
    | 0 | 1 => return s!"{← e .nat}.toString()"
    | 2 => return s!"Rt.string({← pick ["Rt.reverse", ""]}(Rt.chars({← a t})))"
    | 3 => return s!"{← e .rcd}.s()"
    | 4 => return s!"{← var c .pair}.second()"
    | _ => op t t ["+"]
  | .list => match ← upto 7 with
    | 0 => return s!"Rt.reverse({← a t})"
    | 1 => return s!"Rt.reverseOnto({← a t}, {← a t})"
    | 2 => return s!"Rt.listOf({← var c .arr})"
    | 3 => return s!"{← var c t}.tail()"
    | _ => return s!"new Rt.List<>({← a .nat}, {← a t})"
  | .longs => match ← upto 4 with
    | 0 => return s!"Rt.reverse({← a t})" | 1 => return s!"{← var c t}.tail()" | _ => return s!"new Rt.List<>({← a .u}, {← a t})"
  | .arr => match ← upto 8 with
    | 0 => return s!"Rt.set({← a t}, {← a .nat}, {← a .nat})"
    | 1 => return s!"Rt.append({← a t}, {← a t})"
    | 2 | 3 => return s!"Rt.slice({← a t}, {← a .nat}, {← a .nat})"
    | 4 => return s!"Rt.array({← a .list})"
    | _ => return s!"Rt.push({← a t}, {← a .nat})"
  | .opt => match ← upto 3 with | 0 => return s!"{← var c .some}.val()" | 1 => pure "null" | _ => e .nat
  | .box => match ← upto 4 with | 0 => return s!"{← var c .longs}.head()" | 1 => return s!"{← var c .cell}.x()" | 2 => return s!"((Shape.Box) {← var c .shape}).h()" | _ => e .u
  | .flag => e .bool
  | .some => return s!"new Rt.Some<>({← a .nat})"
  | .pair => return s!"new Rt.Pair<>({← a .nat}, {← a .str})"
  -- (a check of these refuses some)
  | .rcd => return s!"new Rec({← a (← pick [T.nat, .nat, .whole])}, {← a .str})"
  | .num => return s!"new Num({← a (← pick [T.u, .box])}, {← a .int}, {← a (← pick [T.bool, .flag])})"
  | .cell => return s!"new Cell<>({← a .u})"
  | .plain => return s!"Plain.{← pick plains}"
  | .shape => match ← upto 3 with
    | 0 => pure "new Shape.Dot()" | 1 => return s!"new Shape.Circle({← a .u})" | _ => return s!"new Shape.Box({← a .nat}, {← a .box})"

def within_ (ls : List String) : List String := ls.map ("  " ++ ·)
/-- Something new for a variable. (What `h` is has names, so it stays.) -/
def change (c : Ctx) : G String := do let (y, s) ← pick (c.vars.filter fun (x, _) => x != "l" && x != "h"); return s!"{y} = {← exprOf c 2 s true};"
def refuse : T → G (Option String)
  | .nat | .whole => some <$> pick ["Rt.badNat(#)", "# == null"] | .u => return "(# & ~0xffL) != 0" | .str => return "Rt.badString(#)" | .rcd | .shape | .plain | .num => return "# == null"
  | .box => return "# == null || (# & ~0xffffL) != 0" | .opt => return "# != null && Rt.badNat(#)" | .pair => return "# == null || Rt.badNat(#.first()) || Rt.badString(#.second())"
  | .arr => some <$> pick ["Rt.badArray(#, each -> Rt.badNat(each))", "# == null"] | .list => return "Rt.badList(#, each -> Rt.badNat(each))" | _ => return none
/-- Lines that return a `t`. -/
partial def body (c : Ctx) (d : Nat) (t : T) : G (List String) := do
  let more (c : Ctx) := body c (d - 1) t
  if d == 0 then return [s!"return {← exprOf c 2 t true};"]
  let x := s!"x{d}"; let y := s!"y{d}"
  match ← upto 14 with
  | 0 | 1 | 2 => do
    let s ← pick types
    return s!"{s.text} {x} = {← exprOf c 2 s true};" :: (← more (c.add x s))
  | 3 => return (← change c) :: (← more c)
  | 4 => return s!"if ({← exprOf c 2 .bool true}) \{" :: within_ [← change c, ← change c] ++ "} else {" :: within_ [← change c] ++ "}" :: (← more c)
  | 5 => do
    let s ← pick types
    return s!"{s.text} {x};" :: s!"if ({← exprOf c 2 .bool true}) \{" :: within_ [← change c, s!"{x} = {← exprOf c 2 s true};"] ++ "} else {" :: within_ [s!"{x} = {← exprOf c 2 s true};"] ++ "}" :: (← more (c.add x s))
  | 6 => return s!"if (h instanceof Shape.Box {y}) \{" :: within_ (← more { c with known := (y, "Box") :: c.known }) ++ "}" :: (← more c)
  | 7 => return s!"if (!(h instanceof Shape.Circle {y})) \{" :: within_ (← more c) ++ "}" :: (← more { c with known := (y, "Circle") :: c.known })
  | 8 => return s!"if ({← exprOf c 2 .bool true}) \{" :: within_ (← more c) ++ s!"} else if ({← exprOf c 2 .bool true}) \{" :: within_ (← more c) ++ "} else {" :: within_ (← more c) ++ ["}"]
  | 9 => return s!"if ({← exprOf c 2 .bool true}) \{" :: within_ (← more c) ++ "}" :: (← more c)
  | 10 => return "switch (h) {" :: s!"  case Shape.Circle {y} -> \{" :: within_ (within_ (← more { c with known := (y, "Circle") :: c.known })) ++ "  }" :: s!"  case Shape.Box {y} -> \{" :: within_ (within_ (← more { c with known := (y, "Box") :: c.known })) ++
      "  }" :: (← pick [[s!"  case Shape.Dot z{d} -> \{"], ["  default -> {"]]) ++ within_ (within_ (← more c)) ++ ["  }", "}"]
  | 11 => return s!"switch ({← exprOf c 2 .plain true}) \{" :: "  case RED, BLUE -> {" :: within_ (within_ (← more c)) ++ "  }" :: "  default -> {" :: within_ (within_ (← more c)) ++ ["  }", "}"]
  -- (names of a block are free after it)
  | 12 => do let s ← pick types; return "{" :: within_ [s!"{s.text} {x} = {← exprOf c 2 s true};", ← change (c.add x s)] ++ "}" :: (← more c)
  -- a check that lets some through
  | _ => do let (y, s) ← pick c.vars; match ← refuse s with
    | some q => return s!"if ({q.replace "#" y}) throw Rt.refused(\"{y}\", \"another\", {y});" :: (← more c) | none => more c

def params : List (String × T) := [("a", .nat), ("b", .nat), ("i", .whole), ("u", .u), ("w", .u), ("q", .bool), ("c", .int), ("s", .str), ("l0", .list), ("ls", .longs),
  ("xs", .arr), ("o", .opt), ("ol", .box), ("ob", .flag), ("so", .some), ("pr", .pair), ("r", .rcd), ("n", .num), ("ce", .cell), ("k", .plain), ("h", .shape)]
/-- Functions of the host: of one number, and of two. Some give what they shouldn't. -/
def host : Nat → List Val → Option Val
  | 0, [.int n] => some (.int (n * n + 1)) | 1, [.int n] => some (.int (n / 2)) | 4, [.int n] => some (.int (3 - n))
  | 2, [.int n, .int m] => some (.bool (n < m)) | 3, [.int n, .int m] => some (.bool ((n + m) % 2 == 0)) | 5, [.int _, .int _] => some .nil | _, _ => none

def callbacks : String := "java.util.function.Function<BigInteger, BigInteger> f, java.util.function.BiFunction<BigInteger, BigInteger, Boolean> g"
/-- A loop over a list, that gathers a `t`. -/
def loopFn (name : String) (t : T) : G (List String) := do
  let c : Ctx := { vars := ("l", .list) :: ("acc", t) :: params }
  let lets ← params.mapM fun (x, t) => return s!"{t.text} {x} = {(code false (← value t)).getD "null"};"
  let skip ← if (← upto 2) == 0 then pure (s!"if ({← exprOf c 2 .bool true}) \{" :: within_ ["l = l.tail();", "continue;"] ++ ["}"]) else pure []
  let b := "if (l == null) {" :: "  return acc;" :: "}" :: lets ++ "a = l.head();" :: skip ++ [s!"acc = {← exprOf c 2 t true};", "l = l.tail();"]
  return s!"private static {t.text} {name}(Rt.List<BigInteger> l, {t.text} acc, {callbacks}) \{" :: within_ ("while (true) {" :: within_ b ++ ["}"]) ++ ["}"]

def classes : List String := ["public record Rec(BigInteger a, String s) {", "  public Rec {", "    if (Rt.badNat(a)) throw Rt.refused(\"a\", \"a number\", a);", "    if (Rt.badString(s)) throw Rt.refused(\"s\", \"a string\", s);", "  }", "}", "",
  "public record Num(long w, int c, boolean b) {", "  public Num {", "    if ((w & ~0xffff_ffffL) != 0) throw Rt.refused(\"w\", \"a number of 32 bits\", w);", "  }", "}", "",
  "public record Cell<A>(A x) {", "  public Cell {", "    if (((Long) (Object) x) == null) throw Rt.refused(\"x\", \"a long\", x);", "  }", "}", "",
  "public enum Plain { RED, GREEN, BLUE }", "", "public sealed interface Shape {", "  record Dot() implements Shape {}", "", "  record Circle(long r) implements Shape {}", "",
  "  record Box(BigInteger w, Long h) implements Shape {", "    public Box {", "      if (Rt.badNat(w)) throw Rt.refused(\"w\", \"a number\", w);", "    }", "  }", "}", ""]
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
def chosen : List (T × List String) := [
  (.bool, ["return so instanceof Rt.Some;"]),
  (.bool, ["return Rt.badNat(o);"]),
  (.bool, ["return Rt.badChar(null) && Rt.badString(null) && Rt.badArray(null, each -> each == null);"]),
  (.int, ["return (Integer) (Object) c;"]),
  (.flag, ["return (Boolean) (Object) q;"]),
  (.opt, ["return (BigInteger) (Object) o;"]),
  (.str, ["return (String) (Object) s;"]),
  (.arr, ["return (Rt.Array<BigInteger>) (Object) xs;"]),
  (.arr, ["Rt.Array<BigInteger> ys = Rt.Array.copyOf(xs);", "return ys;"]),
  (.bool, ["Rt.Map<BigInteger, String> m = new Rt.Map<>(a, b, s, new Rt.Map<>(a, a, s, null, null), null);", "return Rt.badMap(m, each -> Rt.badString(each.val()), \"m\");"]),
  (.bool, ["Rt.Map<BigInteger, String> m = new Rt.Map<>(a, b, s, new Rt.Map<>(a, a, s, null, null), null);", "return Rt.badMap(m, each -> each.left() == null, \"m\");"]),
  -- (and some that would show what is wrong with a model: `blind`)
  (.u, ["return BigInteger.valueOf(0L - 1L).longValue();"]),
  (.arr, ["return Rt.set(xs, BigInteger.valueOf(xs.size()), a);"])]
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
  let mut methods : List (List String) := []
  let mut tries : Array (Nat × List (List Val × List Nat)) := #[]
  let head (i : Nat) (t : T) := s!"public static {t.text} f{i}({", ".intercalate (params.map fun (x, t) => s!"{t.text} {x}")}, {callbacks}) \{"
  for i in List.range n do
    let make : G (List (List String) × List (List Val × List Nat)) := do
      let t ← pick types; let s ← pick types
      let loops ← [t, s].zipIdx.mapM fun (t, k) => return (s!"l{i}_{k}", ← loopFn s!"l{i}_{k}" t, t)
      let b ← body { vars := params, loops := loops.map fun (n, _, t) => (n, t) } 4 t
      return (loops.map (·.2.1) ++ [head i t :: within_ b ++ ["}"]], ← (List.range 8).mapM fun _ => return (← params.mapM (value ·.2), [← pick [0, 1, 0, 1, 4], ← pick [2, 3, 2, 3, 5]]))
    let ((texts, argss), g') := make.run g
    g := g'
    methods := methods ++ texts
    tries := tries.push (i, argss)
  for ((t, b), i) in chosen.zipIdx n do
    let (argss, g') := ((List.range 12).mapM fun _ => return (← params.mapM (value ·.2), [0, 2]) : G (List (List Val × List Nat))).run g
    g := g'
    methods := methods ++ [head i t :: within_ b ++ ["}"]]
    tries := tries.push (i, argss)
  let numbers := (nats.flatMap fun (n : Nat) => [(n : Int), -n]).eraseDups.filter (![0, 1, 2, 10].contains ·) |>.map numberDecl
  let text := "\n".intercalate (["package gen;", "", "import java.math.BigInteger;", "import leanto.Rt;", "", "public final class M {"] ++ within_ (numbers ++ ["", "private M() {}", ""] ++ classes ++ [""].intercalate methods) ++ ["}", ""])
  IO.FS.createDirAll (dir / "gen")
  IO.FS.writeFile (dir / "gen" / "M.java") text
  let p ← match File.parse text with
    | .ok p => pure p
    | .error e => IO.eprintln s!"not read: {e}"; return 1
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
      if let some us := vs.mapM (code true) then
        let text := s!"M.f{i}({", ".intercalate (us ++ ks.map fun k => s!"F{k}")})"
        asked := asked.push ⟨s!"f{i}", text, (call 400 ⟨own, Tree.rtClasses ++ f.classes, host⟩ s!"f{i}" (vs ++ ks.map .fn)).bind shown,
          fun _ => (@Leanto.Backend.CoveredRun.call Covered.javaDy 400 ⟨own, Tree.rtClasses ++ f.classes, host⟩ s!"f{i}" (vs ++ ks.map .fn)).bind shown⟩
      if let some v := call 400 ⟨own, Tree.rtClasses ++ f.classes, host⟩ s!"f{i}" (vs ++ ks.map .fn) then
        let some w := shown v | IO.eprintln s!"f{i} gives {repr v}"; return 1
        let some us := vs.mapM (code true) | IO.eprintln s!"no value"; return 1
        let (again, hits) ← Small.Cover.taking fun _ => @Leanto.Backend.CoveredRun.call Covered.javaDy 400 ⟨own, Tree.rtClasses ++ f.classes, host⟩ s!"f{i}" (vs ++ ks.map .fn)
        unless again == some v do IO.eprintln s!"f{i}: the model with its branches noted gives something else"; return 1
        taken := taken.insertMany hits
        known := known + 1
        out := out ++ s!"    is(\"f{i}\", {quote w}, () -> M.f{i}({", ".intercalate (us ++ ks.map fun k => s!"F{k}")}));\n"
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
  out := out ++ s!"  public static void main(String[] args) \{\n{String.join ((List.range (n + chosen.length)).map fun i => s!"    t{i}();\n")}{String.join (asks.map fun (fault, cs) => s!"    isnt({quote fault}, new String[] \{{", ".intercalate (cs.map (quote ·.1))}}, {", ".intercalate (cs.map fun (_, text) => s!"() -> {text}")});\n")}    if (wrong > 0) \{\n      System.err.println(wrong + \" wrong\");\n      System.exit(1);\n    }\n"
  IO.FS.writeFile (dir / "Main.java") (out ++ s!"    System.out.println(\"the model gives what Java's program gives: {known} calls of {n + chosen.length} methods, on {took} of the {rules.length} branches{told}\");\n  }\n}\n")
  return 0
