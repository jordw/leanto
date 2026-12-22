import Leanto.Backend.Python.PyHost
import Leanto.Backend.Python.PyRead
/-!
# The model of Python, against Python

Functions and classes made at random, of what gen writes, that call rt.py, each other and functions that the host passes in.
`lean --run RandomPy.lean <n>` writes them as a program that fails if a call of one gives anything but what the model says of the
function that `readFn` reads its text as.
-/
open Leanto.Backend.Python Leanto.Backend.Python.Model Leanto.Backend.Dyn Leanto.Backend.Check.Read
attribute [local instance] pyDy pyHold

abbrev G := StateM StdGen
def upto (n : Nat) : G Nat := do let (k, g) := randNat (← get) 0 (n - 1); set g; return k
def pick {α} [Inhabited α] (xs : List α) : G α := return xs[← upto xs.length]!
def few {α} (n : Nat) (g : G α) : G (List α) := do (List.range (← upto n)).mapM fun _ => g

/-- `list`, `arr` and `opt`: of natural numbers; `some`: an optional value that can be `None`; the last three are declared in `classes`. -/
inductive T where | nat | int | u (w : Nat) | bool | chr | str | list | arr | opt | some | pair | record | plain | shape deriving BEq, Inhabited
def types : List T := [.nat, .nat, .nat, .int, .int, .u 8, .u 64, .bool, .chr, .str, .list, .list, .arr, .arr, .opt, .some, .pair, .record, .record, .plain, .shape]
def nats : List Nat := [0, 1, 2, 3, 7, 10, 97, 255, 256, 0xd800, 0x1f600, 2 ^ 32 - 1, 2 ^ 53, 2 ^ 63, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 70]
def small : List Nat := [0, 1, 1, 2, 3]
def chrs : List Nat := [97, 98, 122, 48, 39, 92, 10, 233, 0xfffd, 0x1f600]
def strs : List String := ["", "a", "b", "ab", "\"", "\\n", "é", "a😀", "\ufffd", "\ue000", "\n"]
def plains : List String := ["Red", "Green", "Blue"]
def quote (s : String) := "\"" ++ String.join (s.toList.map fun c => if c == '"' || c == '\\' then s!"\\{c}" else if c == '\n' then "\\n" else c.toString) ++ "\""
def tupled (xs : List String) : String := match xs with | [x] => s!"({x},)" | xs => s!"({", ".intercalate xs})"

/-- What a value is shown as, here and in `start`: Python that gives it. -/
partial def shown : Val → Option String
  | .int i => some s!"{i}" | .bool b => some (if b then "True" else "False") | .str s => some (quote s) | .nil => some "None"
  | .tup vs => return tupled (← vs.mapM shown)
  | .data k fs => return s!"{k}({", ".intercalate (← fs.mapM fun (_, v) => shown v)})"
  | _ => none
partial def value : T → G Val
  | .nat => do return .int (← pick (← pick [small, nats]))
  | .int => do let n ← pick (small ++ nats); return .int (if (← upto 2) == 0 then n else -n)
  | .u w => do return .int ((← pick (small ++ nats)) % 2 ^ w : Nat)
  | .bool => do return .bool ((← upto 2) == 0)
  | .chr => do return .int (← pick chrs)
  | .str => do return .str (← pick strs)
  | .list => do return Model.ofItems (← few 5 (value .nat))
  | .arr => do return .tup (← few 5 (value .nat))
  | .opt => do if (← upto 3) == 0 then return .nil else value .nat
  | .some => do if (← upto 3) == 0 then return .nil else return .data "rt.Some" [("val", ← value .opt)]
  | .pair => do return .tup [← value .nat, ← value .str]
  | .record => do return .data "Rec" [("a", ← value .nat), ("s", ← value .str)]
  | .plain => do return .str (← pick plains)
  | .shape => do match ← upto 3 with
    | 0 => return .data "Dot" []
    | 1 => return .data "Circle" [("r", ← value (.u 64))]
    | _ => return .data "Box" [("w", ← value .nat), ("h", ← value .nat)]

structure Ctx where
  vars : List (String × T)
  loops : List (String × T) := []
def Ctx.add (c : Ctx) (x : String) (t : T) : Ctx := { c with vars := (x, t) :: c.vars.filter (·.1 != x) }
def var (c : Ctx) (t : T) : G String := do
  let xs := (c.vars.filter (·.2 == t)).map (·.1)
  if xs.isEmpty then return "None" else pick xs

/-- That `x` is no `t`. -/
def check (x : String) : T → String
  | .nat => s!"type({x}) is not int or {x} < 0" | .int => s!"type({x}) is not int" | .u w => s!"type({x}) is not int or not 0 <= {x} <= {2 ^ w - 1}"
  | .bool => s!"type({x}) is not bool" | .chr => s!"rt.bad_char({x})" | .str => s!"rt.bad_str({x})"
  | .list => s!"rt.bad_list({x}, lambda v: type(v) is not int or v < 0)" | .arr => s!"rt.bad_nats({x})"
  | .opt => s!"{x} is not None and (type({x}) is not int or {x} < 0)" | .some => s!"{x} is not None and type({x}) is not rt.Some"
  | .pair => s!"type({x}) is not tuple or len({x}) != 2 or type({x}[0]) is not int or rt.bad_str({x}[1])"
  | .record => s!"type({x}) is not Rec" | .plain => s!"{x} not in (\"Red\", \"Green\", \"Blue\")" | .shape => s!"not isinstance({x}, (Dot, Circle, Box))"

/-- An expression of type `t`. `bare`: with nothing around it that keeps an operator out. -/
partial def expr (c : Ctx) (d : Nat) (t : T) (bare : Bool := false) : G String := do
  let e (t : T) := expr c (d - 1) t
  let a (t : T) := expr c (d - 1) t true
  let here := (c.vars.filter (·.2 == t)).map (·.1)
  let par (s : String) := if bare then s else s!"({s})"
  if d == 0 || (← upto 6) == 0 then
    if (← upto 4) != 0 && !here.isEmpty then return ← pick here
    -- (a number alone has no field)
    return ← match t with
      | .some => pure "None"
      | t => do match shown (← value t) with | some s => pure (if s.startsWith "-" then par s else s) | none => pure "None"
  if (← upto 10) == 0 then if let some (f, _) := c.loops.find? (·.2 == t) then return s!"{f}({← a .list}, {← a t}, f, g)"
  if (← upto 12) == 0 then return par s!"{← expr c (d - 1) t} if {← e .bool} else {← a t}"
  -- operators group as they do where nothing says otherwise
  let op (t : T) (os : List String) : G String := return par s!"{← expr c (d - 1) t (← upto 2 <&> (· == 0))} {← pick os} {← e t}"
  match t with
  | .nat => match ← upto 22 with
    | 0 => return s!"rt.nat_sub({← a t}, {← a t})"
    | 1 => return s!"rt.nat_div({← a t}, {← a t})"
    | 2 => return s!"rt.nat_mod({← a t}, {← a t})"
    | 3 => return s!"rt.int_to_nat({← a .int})"
    | 4 => return s!"len({← a .arr})"
    | 5 => return s!"{← e .arr}[{← a .nat}]"
    | 6 => return s!"{← e .arr}[{← upto 3}]"
    | 7 => return s!"{← e .list}[0]"
    | 8 => return s!"{← var c .list}[1][0]"
    | 9 => return s!"{← e .record}.a"
    | 10 | 11 => return s!"rt.host_result(f({← a .nat}), lambda v: {check "v" .nat}, \"an int, not negative\")"
    | 12 => return s!"{← var c .shape}.{← pick ["r", "w", "h"]}"
    | 13 => return s!"{← e .pair}[0]"
    | 14 => return ← var c .opt
    | 15 => return s!"{← var c .some}.val"
    | 16 => return ← e (← pick [T.u 8, .u 64, .chr])
    | _ => op t ["+", "+", "*"]
  | .int => match ← upto 9 with
    | 0 => return s!"rt.int_div({← a t}, {← a t})"
    | 1 => return s!"rt.int_mod({← a t}, {← a t})"
    | 2 => return par s!"-{← e t}"
    | 3 => return ← e .nat
    | _ => op t ["+", "+", "-", "*", "//", "%"]
  | .u w => match ← upto 9 with
    | 0 => return par s!"{← e .nat} & {2 ^ w - 1}"
    | 1 => return par s!"{← e .nat} % {2 ^ w}"
    | 2 | 3 => return par s!"{← e t} >> {← upto 70}"
    | 4 => return par s!"{← e t} & {← pick [0, 1, 7, 255]}"
    | 5 => op t ["//", "%"]
    | _ => op t ["^", "^"]
  | .bool => match ← upto 18 with
    | 0 => return par s!"not {← e t}"
    | 1 | 2 | 3 => op t ["and", "or"]
    | 4 => return par s!"{← e .str} < {← e .str}"
    | 5 | 6 => return par s!"{← var c (← pick [T.list, .opt, .some])} is {← pick ["", "not "]}None"
    | 7 => return par s!"isinstance({← a .shape}, {← pick ["Dot", "Circle", "Box", "(Dot, Box)", "(Circle, Box)"]})"
    | 8 => return s!"rt.host_result(g({← a .nat}, {← a .nat}), lambda v: {check "v" .bool}, \"a bool\")"
    | 9 | 10 => let s ← pick [T.str, .plain, .nat, .int]; return par s!"{← e s} {← pick ["==", "!="]} {← e s}"
    | 11 => return par s!"{← e (← pick [T.plain, .str])} {← pick ["", "not "]}in {← pick ["(\"Red\",)", "(\"Red\", \"Blue\")", "(\"a\", \"b\", \"\")"]}"
    | 12 => return par s!"{← upto 3} <= {← e .nat} <= {← pick nats}"
    | 13 | 14 => let s ← pick types; let x ← var c s; let q := check x (← pick [s, s, ← pick types]); return par q
    | 15 => return par s!"rt.bad_types({← pick [s!"({← a .record}, {← a .record})", "()", ← var c .arr]}, Rec)"
    | _ => let s ← pick [T.nat, .int, .chr]; return par s!"{← e s} {← pick ["<", "<=", ">", ">=", "==", "!="]} {← e s}"
  | .chr => match ← upto 3 with
    | 0 => return s!"rt.char_of_nat({← a .nat})"
    | 1 => return s!"rt.chars({← a .str})[0]"
    | _ => return s!"{← pick chrs}"
  | .str => match ← upto 6 with
    | 0 | 1 => return s!"rt.nat_repr({← a .nat})"
    | 2 => return s!"rt.string({← pick ["rt.reverse(", "("]}rt.chars({← a t})))"
    | 3 => return s!"{← e .record}.s"
    | 4 => return s!"{← e .pair}[1]"
    | _ => op t ["+"]
  | .list => match ← upto 8 with
    | 0 => return s!"rt.reverse({← a t})"
    | 1 => return s!"rt.reverse_onto({← a t}, {← a t})"
    | 2 => return s!"rt.list_of({← a .arr})"
    | 3 => return s!"{← e t}[1]"
    | 4 => return s!"rt.chars({← a .str})"
    | _ => return s!"({← a .nat}, {← a t})"
  | .arr => match ← upto 8 with
    | 0 => return s!"rt.arr_set({← a t}, {← a .nat}, {← a .nat})"
    | 1 => op t ["+"]
    | 2 | 3 => return s!"{← e t}[{← a .nat}:{← a .nat}]"
    | 4 => return s!"rt.array({← a .list})"
    | 5 => return s!"rt.untyped({← a t})"
    | _ => return s!"rt.push({← a t}, {← a .nat})"
  | .opt => match ← upto 3 with | 0 => return s!"{← var c .some}.val" | 1 => pure "None" | _ => e .nat
  | .some => return s!"rt.Some({← a .opt})"
  | .pair => return s!"({← a .nat}, {← a .str})"
  | .record => return s!"Rec({← a .nat}, {← a .str})"
  | .plain => return quote (← pick plains)
  | .shape => match ← upto 3 with
    | 0 => pure "Dot()" | 1 => return s!"Circle({← a .nat})" | _ => return s!"Box({← a .nat}, {← a .nat})"

def inner (ls : List String) : List String := ls.map ("    " ++ ·)
/-- Something new for a variable. -/
def change (c : Ctx) : G String := do let (y, s) ← pick (c.vars.filter (·.1 != "l")); return s!"{y} = {← expr c 2 s true}"
/-- Lines that return a `t`. -/
partial def body (c : Ctx) (d : Nat) (t : T) : G (List String) := do
  let more (c : Ctx) := body c (d - 1) t
  if d == 0 then return [s!"return {← expr c 2 t true}"]
  let x := s!"x{d}"
  match ← upto 12 with
  | 0 | 1 | 2 => do
    let s ← pick types
    return (← pick [s!"{x} = {← expr c 2 s true}", s!"{x}: Any = {← expr c 2 s true}"]) :: (← more (c.add x s))
  | 3 | 4 => return (← change c) :: (← more c)
  | 5 | 6 => return s!"if {← expr c 2 .bool true}:" :: inner [← change c, ← change c] ++ "else:" :: inner [← change c] ++ (← more c)
  | 7 => return s!"if {← var c .opt} is not None:" :: inner (← more c) ++ (← more c)
  | 8 => return s!"if {← expr c 2 .bool true}:" :: inner (← more c) ++ s!"elif {← expr c 2 .bool true}:" :: inner (← more c) ++ "else:" :: inner (← more c)
  | 9 => return s!"if {← expr c 2 .bool true}:" :: inner (← more c) ++ (← more c)
  | 10 => return s!"if isinstance({← var c .shape}, Circle):" :: inner (← more c) ++ ["else:"] ++ inner (← more c)
  -- a check that lets some through
  | _ => let s ← pick types; let y ← var c s; return s!"if {check y s}:" :: inner ["raise rt.refused(\"f: x\", \"something else\", 0)"] ++ (← more c)

def params : List (String × T) := [("a", .nat), ("b", .nat), ("i", .int), ("u", .u 8), ("w", .u 64), ("q", .bool), ("c", .chr), ("s", .str), ("l0", .list),
  ("xs", .arr), ("o", .opt), ("so", .some), ("pr", .pair), ("r", .record), ("p", .plain), ("h", .shape)]
/-- Functions of the host: of one number, and of two. The last two give what they shouldn't. -/
def host : Nat → List Val → Option Val
  | 0, [.int n] => some (.int (n * n + 1)) | 1, [.int n] => some (.int (n / 2)) | 4, [.int n] => some (.int (3 - n))
  | 2, [.int n, .int m] => some (.bool (n < m)) | 3, [.int n, .int m] => some (.bool ((n + m) % 2 == 0)) | 5, [.int n, .int _] => some (.int n) | _, _ => none

/-- A loop over a list, that gathers a `t`. -/
def loopFn (name : String) (t : T) : G String := do
  let c : Ctx := { vars := ("l", .list) :: ("acc", t) :: params }
  let lets ← params.mapM fun (x, t) => return s!"{x} = {(shown (← value t)).getD "None"}"
  let skip ← if (← upto 2) == 0 then pure (s!"if {← expr c 2 .bool true}:" :: inner ["l = l[1]", "continue"]) else pure []
  let b := "if l is None:" :: inner ["return acc"] ++ lets ++ "a = l[0]" :: skip ++ [s!"acc = {← expr c 2 t true}", "l = l[1]"]
  return "\n".intercalate (s!"def {name}(l: Any, acc: Any, f: Any, g: Any) -> Any:" :: inner ("while True:" :: inner b))

def classes : List String := ["class Rec:\n    a: int\n    s: str\n\n    def __post_init__(self) -> None:\n        if type(self.a) is not int or self.a < 0:\n            raise rt.refused(\"Rec.a\", \"an int\", self.a)\n        if rt.bad_str(rt.untyped(self.s)):\n            raise rt.refused(\"Rec.s\", \"a str\", self.s)",
  "class Dot:\n    pass", "class Circle:\n    r: int\n\n    def __post_init__(self) -> None:\n        if type(self.r) is not int or not 0 <= self.r <= 18446744073709551615:\n            raise rt.refused(\"Circle.r\", \"an int\", self.r)",
  "class Box:\n    w: int\n    h: int"]
def start := r#"import sys
from collections.abc import Callable
from typing import Any

import rt


def shown(v: Any) -> str:
    if v is None or type(v) in (int, bool):
        return repr(v)
    if type(v) is str:
        return '"' + "".join("\\" + c if c in '"\\' else "\\n" if c == "\n" else c for c in v) + '"'
    if type(v) is tuple:
        return "(" + ", ".join(map(shown, v)) + ("," if len(v) == 1 else "") + ")"
    name = "rt.Some" if type(v) is rt.Some else type(v).__name__
    return name + "(" + ", ".join(shown(getattr(v, f)) for f in type(v).__slots__) + ")"


wrong = 0


def is_(name: str, want: str, f: Callable[[], Any]) -> None:
    global wrong
    try:
        got = shown(f())
    except Exception as e:
        got = "raises " + repr(e)
    if got != want:
        wrong += 1
        if wrong < 6:
            print(f"{name}: {got}, and the model gives {want}", file=sys.stderr)


hosts: list[Any] = [lambda n: n * n + 1, lambda n: n // 2, lambda n, m: n < m, lambda n, m: (n + m) % 2 == 0, lambda n: 3 - n, lambda n, _: n]
"#

def main (args : List String) : IO UInt32 := do
  let n := (args.head?.bind String.toNat?).getD 300
  let mut g := mkStdGen ((args[1]?.bind String.toNat?).getD 1)
  let mut known := 0
  let mut calls : Array String := #[]
  let mut cls := Tree.rtClasses
  IO.println start
  for t in classes do
    match Leanto.Backend.Check.Read.run Read.lang Read.cls t with
    | .ok c => cls := cls ++ [c]
    | .error e => IO.eprintln s!"not read: {e}\n{t}"; return 1
    IO.println s!"@rt.record\n{t}\n"
  for i in List.range n do
    let make : G (List String × List (List Val × List Nat)) := do
      let t ← pick types; let s ← pick types
      let loops ← [t, s].zipIdx.mapM fun (t, k) => return (s!"l{i}_{k}", ← loopFn s!"l{i}_{k}" t, t)
      let b ← body { vars := params, loops := loops.map fun (n, _, t) => (n, t) } 4 t
      let head := s!"def f{i}({", ".intercalate (params.map fun (x, _) => s!"{x}: Any")}, f: Any, g: Any) -> Any:"
      return (loops.map (·.2.1) ++ ["\n".intercalate (head :: inner b)], ← (List.range 8).mapM fun _ => return (← params.mapM (value ·.2), [← pick [0, 1, 0, 1, 4], ← pick [2, 3, 2, 3, 5]]))
    let ((texts, argss), g') := make.run g
    g := g'
    let mut fns := []
    for t in texts do
      match Read.readFn t with
      | .ok f => fns := fns ++ [f]
      | .error e => IO.eprintln s!"not read: {e}\n{t}"; return 1
      IO.println (t ++ "\n")
    for (vs, ks) in argss do
      if let some v := call 400 ⟨fns, cls, host⟩ s!"f{i}" (vs ++ ks.map .fn) then
        let some w := shown v | IO.eprintln s!"f{i} gives {repr v}"; return 1
        let some us := vs.mapM shown | IO.eprintln s!"no value"; return 1
        known := known + 1
        calls := calls.push s!"is_(\"f{i}\", {quote w}, lambda: f{i}({", ".intercalate (us ++ ks.map fun k => s!"hosts[{k}]")}))"
  -- a model that says nothing is not one that agrees
  if known < 2 * n then IO.eprintln s!"the model gives only {known} of {8 * n}"; return 1
  for c in calls do IO.println c
  IO.println s!"if wrong:\n    sys.exit(f\"\{wrong} wrong\")\nprint(\"the model gives what Python's program gives: {known} calls of {n} functions\")"
  return 0
