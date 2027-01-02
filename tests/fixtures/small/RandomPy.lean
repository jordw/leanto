import Leanto.Backend.Text
import Leanto.Backend.Python.PyText
import tests.fixtures.small.Cover
/-!
# The model of Python, against Python

Functions and classes made at random, of what gen writes, that call rt.py, each other and functions that the host passes in.
`lean --run RandomPy.lean [<n> [<seed>]]` writes them as a program that fails if a call of one gives anything but what the model says of the
functions and classes that `partOf` (PyText.lean) has of the file's tree, as for the theorems.
-/
open Leanto.Backend.Python hiding quote inner
open Leanto.Backend.Python.Model Leanto.Backend.Dyn Leanto.Backend.Check.Code
attribute [local instance] pyDy pyHold

cover_model "../../../Leanto/Backend/Dyn/Model.lean" as CoveredRun broken
cover_model "../../../Leanto/Backend/Python/PyModel.lean" as Covered broken

abbrev G := StateM StdGen
def upto (n : Nat) : G Nat := do let (k, g) := randNat (← get) 0 (n - 1); set g; return k
def pick {α} [Inhabited α] (xs : List α) : G α := return xs[← upto xs.length]!
def few {α} (n : Nat) (g : G α) : G (List α) := do (List.range (← upto n)).mapM fun _ => g

/-- `list`, `arr` and `opt`: of natural numbers; `some`: an optional value that can be `None`; the last three are declared in `records`. -/
inductive T where | nat | int | u (w : Nat) | bool | chr | str | list | arr | opt | some | pair | record | plain | shape deriving BEq, Inhabited
def types : List T := [.nat, .nat, .nat, .int, .int, .u 8, .u 64, .bool, .chr, .str, .list, .list, .arr, .arr, .opt, .some, .pair, .record, .record, .plain, .shape]
def nats : List Nat := [0, 1, 2, 3, 7, 10, 97, 255, 256, 0xd800, 0x1f600, 2 ^ 32 - 1, 2 ^ 53, 2 ^ 63, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 70]
def small : List Nat := [0, 1, 1, 2, 3]
def chrs : List Nat := [97, 98, 122, 48, 39, 92, 10, 233, 0xfffd, 0x1f600]
def strs : List String := ["", "a", "b", "ab", "\"", "\\n", "é", "a😀", "\ufffd", "\ue000", "\n"]
def plains : List String := ["Red", "Green", "Blue"]
def quote (s : String) := "\"" ++ String.join (s.toList.map fun c => if c == '"' || c == '\\' then s!"\\{c}" else if c == '\n' then "\\n" else c.toString) ++ "\""
/-! Trees, shortly -/

def v (x : String) : X := .id x
def n (k : Nat) : X := .int k
def num (i : Int) : X := if i < 0 then .un "-" (.int i.natAbs) else .int i.natAbs
def call_ (f : String) (es : List X) : X := .call (.id f) es
def no (e : X) : X := .un "!" e
def or_ (a b : X) : X := .bin "||" a b
/-- Whether `e` is a `t`. -/
def is_ (e : X) (t : String) : X := .isA e [t] none
def in_ (e : X) (es : List X) : X := .call (.id "in") (e :: es)
def lambda (x : String) (e : X) : X := .obj "lambda" [(x, e)]
/-- `0 <= e <= m` -/
def upTo (e : X) (m : Nat) (from_ : Nat := 0) : X := .bin "&&" (.bin "<=" (n from_) e) (.bin "<=" e (n m))
def raise (e : X) : S := .run (.call (.id "raise") [e])

def tupled (xs : List String) : String := match xs with | [x] => s!"({x},)" | xs => s!"({", ".intercalate xs})"

/-- What a value is shown as, here and in `start`: Python that gives it. -/
partial def shown : Val → Option String
  | .int i => some s!"{i}" | .bool b => some (if b then "True" else "False") | .str s => some (quote s) | .nil => some "None"
  | .tup vs => return tupled (← vs.mapM shown)
  | .data k fs => return s!"{k}({", ".intercalate (← fs.mapM fun (_, v) => shown v)})"
  | _ => none
/-- The tree of it. -/
partial def tree : Val → X
  | .int i => num i | .bool b => v (if b then "True" else "False") | .str s => .str s
  | .tup vs => .tup (vs.map tree) | .data k fs => call_ k (fs.map (tree ·.2)) | _ => v "None"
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
def var (c : Ctx) (t : T) : G X := do
  let xs := (c.vars.filter (·.2 == t)).map (·.1)
  if xs.isEmpty then return v "None" else return v (← pick xs)

def notNat (x : X) : X := or_ (no (is_ x "int")) (.bin "<" x (n 0))
/-- That `x` is no `t`. -/
def check (x : X) : T → X
  | .nat => notNat x | .int => no (is_ x "int") | .u w => or_ (no (is_ x "int")) (no (upTo x (2 ^ w - 1)))
  | .bool => no (is_ x "bool") | .chr => call_ "rt.bad_char" [x] | .str => call_ "rt.bad_str" [x]
  | .list => call_ "rt.bad_list" [x, lambda "v" (notNat (v "v"))] | .arr => call_ "rt.bad_nats" [x]
  | .opt => .bin "&&" (no (.isNull x)) (notNat x) | .some => .bin "&&" (no (.isNull x)) (no (is_ x "rt.Some"))
  | .pair => or_ (or_ (or_ (no (is_ x "tuple")) (.bin "!=" (call_ "len" [x]) (n 2))) (no (is_ (.idx x (n 0)) "int"))) (call_ "rt.bad_str" [.idx x (n 1)])
  | .record => no (is_ x "Rec") | .plain => no (in_ x (plains.map .str)) | .shape => no (.isA x ["Dot", "Circle", "Box"] none)

/-- An expression of type `t`. -/
partial def expr (c : Ctx) (d : Nat) (t : T) : G X := do
  let e (t : T) := expr c (d - 1) t
  let here := (c.vars.filter (·.2 == t)).map (·.1)
  if d == 0 || (← upto 6) == 0 then
    if (← upto 4) != 0 && !here.isEmpty then return v (← pick here)
    return ← if t == .some then pure (v "None") else tree <$> value t
  if (← upto 10) == 0 then if let some (f, _) := c.loops.find? (·.2 == t) then return call_ f [← e .list, ← e t, v "f", v "g"]
  if (← upto 12) == 0 then return .cond (← e .bool) (← e t) (← e t)
  let op (t : T) (os : List String) : G X := return .bin (← pick os) (← e t) (← e t)
  match t with
  | .nat => match ← upto 22 with
    | 0 => return call_ "rt.nat_sub" [← e t, ← e t]
    | 1 => return call_ "rt.nat_div" [← e t, ← e t]
    | 2 => return call_ "rt.nat_mod" [← e t, ← e t]
    | 3 => return call_ "rt.int_to_nat" [← e .int]
    | 4 => return call_ "len" [← e .arr]
    | 5 => return .idx (← e .arr) (← e .nat)
    | 6 => return .idx (← e .arr) (n (← upto 3))
    | 7 => return .idx (← e .list) (n 0)
    | 8 => return .idx (.idx (← var c .list) (n 1)) (n 0)
    | 9 => return .mem (← e .record) "a"
    | 10 | 11 => return call_ "rt.host_result" [call_ "f" [← e .nat], lambda "v" (check (v "v") .nat), .str "an int, not negative"]
    | 12 => return .mem (← var c .shape) (← pick ["r", "w", "h"])
    | 13 => return .idx (← e .pair) (n 0)
    | 14 => return ← var c .opt
    | 15 => return .mem (← var c .some) "val"
    | 16 => return ← e (← pick [T.u 8, .u 64, .chr])
    | _ => op t ["+", "+", "*"]
  | .int => match ← upto 9 with
    | 0 => return call_ "rt.int_div" [← e t, ← e t]
    | 1 => return call_ "rt.int_mod" [← e t, ← e t]
    | 2 => return .un "-" (← e t)
    | 3 => return ← e .nat
    | _ => op t ["+", "+", "-", "*", "//", "%"]
  | .u w => match ← upto 9 with
    | 0 => return .bin "&" (← e .nat) (n (2 ^ w - 1))
    | 1 => return .bin "%" (← e .nat) (n (2 ^ w))
    | 2 | 3 => return .bin ">>" (← e t) (n (← upto 70))
    | 4 => return .bin "&" (← e t) (n (← pick [0, 1, 7, 255]))
    | 5 => op t ["//", "%"]
    | _ => op t ["^", "^"]
  | .bool => match ← upto 18 with
    | 0 => return no (← e t)
    | 1 | 2 | 3 => op t ["&&", "||"]
    | 4 => return .bin "<" (← e .str) (← e .str)
    | 5 | 6 => let q := .isNull (← var c (← pick [T.list, .opt, .some])); pick [q, no q]
    | 7 => return .isA (← e .shape) (← pick [["Dot"], ["Circle"], ["Box"], ["Dot", "Box"], ["Circle", "Box"]]) none
    | 8 => return call_ "rt.host_result" [call_ "g" [← e .nat, ← e .nat], lambda "v" (check (v "v") .bool), .str "a bool"]
    | 9 | 10 => let s ← pick [T.str, .plain, .nat, .int]; return .bin (← pick ["==", "!="]) (← e s) (← e s)
    | 11 => let q := in_ (← e (← pick [T.plain, .str])) ((← pick [["Red"], ["Red", "Blue"], ["a", "b", ""]]).map .str); pick [q, no q]
    | 12 => return upTo (← e .nat) (← pick nats) (← upto 3)
    | 13 | 14 => let s ← pick types; let x ← var c s; return check x (← pick [s, s, ← pick types])
    | 15 => return call_ "rt.bad_types" [← pick [.tup [← e .record, ← e .record], .tup [], ← var c .arr], v "Rec"]
    | _ => let s ← pick [T.nat, .int, .chr]; return .bin (← pick ["<", "<=", ">", ">=", "==", "!="]) (← e s) (← e s)
  | .chr => match ← upto 3 with
    | 0 => return call_ "rt.char_of_nat" [← e .nat]
    | 1 => return .idx (call_ "rt.chars" [← e .str]) (n 0)
    | _ => return n (← pick chrs)
  | .str => match ← upto 6 with
    | 0 | 1 => return call_ "rt.nat_repr" [← e .nat]
    | 2 => let cs := call_ "rt.chars" [← e t]; return call_ "rt.string" [← pick [cs, call_ "rt.reverse" [cs]]]
    | 3 => return .mem (← e .record) "s"
    | 4 => return .idx (← e .pair) (n 1)
    | _ => op t ["+"]
  | .list => match ← upto 8 with
    | 0 => return call_ "rt.reverse" [← e t]
    | 1 => return call_ "rt.reverse_onto" [← e t, ← e t]
    | 2 => return call_ "rt.list_of" [← e .arr]
    | 3 => return .idx (← e t) (n 1)
    | 4 => return call_ "rt.chars" [← e .str]
    | _ => return .tup [← e .nat, ← e t]
  | .arr => match ← upto 8 with
    | 0 => return call_ "rt.arr_set" [← e t, ← e .nat, ← e .nat]
    | 1 => op t ["+"]
    | 2 | 3 => return .slice (← e t) (← e .nat) (← e .nat)
    | 4 => return call_ "rt.array" [← e .list]
    | 5 => return call_ "rt.untyped" [← e t]
    | _ => return call_ "rt.push" [← e t, ← e .nat]
  | .opt => match ← upto 3 with | 0 => return .mem (← var c .some) "val" | 1 => return v "None" | _ => e .nat
  | .some => return call_ "rt.Some" [← e .opt]
  | .pair => return .tup [← e .nat, ← e .str]
  | .record => return call_ "Rec" [← e .nat, ← e .str]
  | .plain => return .str (← pick plains)
  | .shape => match ← upto 3 with
    | 0 => return call_ "Dot" [] | 1 => return call_ "Circle" [← e .nat] | _ => return call_ "Box" [← e .nat, ← e .nat]

/-- Something new for a variable. -/
def change (c : Ctx) : G S := do let (y, s) ← pick (c.vars.filter (·.1 != "l")); return .set y (← expr c 2 s)
/-- Statements that return a `t`. -/
partial def body (c : Ctx) (d : Nat) (t : T) : G (List S) := do
  let more (c : Ctx) := body c (d - 1) t
  if d == 0 then return [.ret (← expr c 2 t)]
  let x := s!"x{d}"
  match ← upto 12 with
  | 0 | 1 | 2 => do
    let s ← pick types; let e ← expr c 2 s
    return (← pick [.set x e, .decl x "Any" (some e)]) :: (← more (c.add x s))
  | 3 | 4 => return (← change c) :: (← more c)
  | 5 | 6 => return .ifS (← expr c 2 .bool) [← change c, ← change c] [← change c] :: (← more c)
  | 7 => return .ifS (no (.isNull (← var c .opt))) (← more c) [] :: (← more c)
  | 8 => return [.ifS (← expr c 2 .bool) (← more c) [.ifS (← expr c 2 .bool) (← more c) (← more c)]]
  | 9 => return .ifS (← expr c 2 .bool) (← more c) [] :: (← more c)
  | 10 => return [.ifS (is_ (← var c .shape) "Circle") (← more c) (← more c)]
  -- a check that lets some through
  | _ => let s ← pick types; let y ← var c s; return .ifS (check y s) [raise (call_ "rt.refused" [.str "f: x", .str "something else", n 0])] [] :: (← more c)

def params : List (String × T) := [("a", .nat), ("b", .nat), ("i", .int), ("u", .u 8), ("w", .u 64), ("q", .bool), ("c", .chr), ("s", .str), ("l0", .list),
  ("xs", .arr), ("o", .opt), ("so", .some), ("pr", .pair), ("r", .record), ("p", .plain), ("h", .shape)]
/-- Functions of the host: of one number, and of two. The last two give what they shouldn't. -/
def host : Nat → List Val → Option Val
  | 0, [.int n] => some (.int (n * n + 1)) | 1, [.int n] => some (.int (n / 2)) | 4, [.int n] => some (.int (3 - n))
  | 2, [.int n, .int m] => some (.bool (n < m)) | 3, [.int n, .int m] => some (.bool ((n + m) % 2 == 0)) | 5, [.int n, .int _] => some (.int n) | _, _ => none

def any : PyTy := .simple "Any"
/-- A function with the parameters `ps`, and two of the host's. -/
def function (name : String) (ps : List String) (body : List S) : PyItem :=
  let ps := ps ++ ["f", "g"]
  .func [] ⟨name, ps.map (·, ""), body⟩ (ps.map fun _ => any) any

/-- A loop over a list, that gathers a `t`. -/
def loopFn (name : String) (t : T) : G PyItem := do
  let c : Ctx := { vars := ("l", .list) :: ("acc", t) :: params }
  let lets ← params.mapM fun (x, t) => return .set x (tree (← value t))
  let l := v "l"; let on : S := .set "l" (.idx l (n 1))
  let skip ← if (← upto 2) == 0 then pure [S.ifS (← expr c 2 .bool) [on, .cont] []] else pure []
  return function name ["l", "acc"] [.loop (.ifS (.isNull l) [.ret (v "acc")] [] :: lets ++ .set "a" (.idx l (n 0)) :: skip ++ [.set "acc" (← expr c 2 t), on])]

def records : List PyItem :=
  let int : PyTy := .simple "int"
  let a := X.mem (v "self") "a"; let s := X.mem (v "self") "s"; let r := X.mem (v "self") "r"
  let refuse (q : X) (at_ want : String) (e : X) : S := .ifS q [raise (call_ "rt.refused" [.str at_, .str want, e])] []
  [.record [] "Rec" [] [("a", int), ("s", .simple "str")] [refuse (notNat a) "Rec.a" "an int" a, refuse (call_ "rt.bad_str" [call_ "rt.untyped" [s]]) "Rec.s" "a str" s],
   .record [] "Dot" [] [] [], .record [] "Circle" [] [("r", int)] [refuse (check r (.u 64)) "Circle.r" "an int" r], .record [] "Box" [] [("w", int), ("h", int)] []]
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


def isnt(fault: str, *calls: tuple[str, Callable[[], Any]]) -> None:
    global wrong
    for want, f in calls:
        try:
            if shown(f()) != want:
                return
        except Exception:
            return
    wrong += 1
    print("the model can have this wrong, and no program shows it: " + fault, file=sys.stderr)


hosts: list[Any] = [lambda n: n * n + 1, lambda n: n // 2, lambda n, m: n < m, lambda n, m: (n + m) % 2 == 0, lambda n: 3 - n, lambda n, _: n]
"#

/-- The bodies of functions that take the branches of the models that the random ones don't. -/
def chosen : List (List S) := [
  [.decl "x" "int" none, .ifS (v "q") [.set "x" (v "a")] [.set "x" (v "b")], .ret (v "x")],
  [.ret (.bin "&&" (call_ "callable" [v "f"]) (no (call_ "callable" [v "a"])))],
  [.ret (is_ (v "so") "int")],
  [.ret (call_ "rt.bad_nats" [.tup [v "a", v "s"]])],
  [.ret (.tup [call_ "rt.bad_char" [v "s"], call_ "rt.bad_nats" [v "a"], is_ (v "s") "str", call_ "rt.bad_list" [v "a", lambda "v" (no (is_ (v "v") "int"))], in_ (v "a") [.str "a", .str "b"]])],
  [.ret (.tup [call_ "rt.bad_types" [.tup [v "r", v "r"], v "Rec"], call_ "rt.bad_types" [.tup [v "a", v "r"], v "Rec"], call_ "rt.bad_types" [v "a", v "Rec"]])],
  [.ret (.tup [call_ "rt.bad_array" [v "xs", lambda "v" (no (is_ (v "v") "int"))], call_ "rt.bad_array" [v "a", lambda "v" (no (is_ (v "v") "int"))]])],
  [.set "m" (call_ "rt.Node" [n 2, v "a", v "s", call_ "rt.Node" [n 1, v "b", v "s", v "None", v "None"], v "None"]), .ret (.tup [call_ "rt.bad_map" [v "m", lambda "v" (no (is_ (.mem (v "v") "val") "str")), .str "m"], call_ "rt.bad_map" [v "m", lambda "v" (.bin "<" (.mem (v "v") "key") (n 3)), .str "n"], call_ "rt.bad_map" [v "m", lambda "v" (no (is_ (.mem (v "v") "size") "str")), .str "o"]])],
  [.ret (.tup [call_ "rt.bad_map" [v "None", lambda "v" (is_ (v "v") "int"), .str "m"], call_ "rt.bad_map" [v "a", lambda "v" (is_ (v "v") "int"), .str "m"], call_ "rt.bad_map" [call_ "rt.Node" [n 1, v "a", v "s", n 3, v "None"], lambda "v" (is_ (v "v") "int"), .str "m"]])],
  [.ret (call_ "rt.bad_map" [call_ "rt.Node" [n 1, v "a", v "s", v "None", call_ "rt.Node" [n 1, v "b", v "s", v "None", v "s"]], lambda "v" (is_ (v "v") "int"), .str "m"])],
  -- (and some that would show what is wrong with a model: `blind`)
  [.ret (call_ "rt.bad_types" [.tup [v "r", v "r"], v "Dot"])],
  [.ret (.bin "<" (call_ "rt.string" [.tup [n 55296, v "None"]]) (.str "a"))],
  [.ret (.bin "<" (call_ "rt.string" [.tup [n 0, v "None"]]) (.str "a"))],
  [.ret (.bin "^" (.un "-" (n 5)) (n 3))],
  [.ret (.bin ">>" (.un "-" (n 5)) (n 1))],
  [.ret (.slice (.tup [n 1, n 2, n 3]) (.un "-" (n 1)) (n 2))],
  [.ret (.tup [call_ "rt.bad_char" [.un "-" (n 1)], call_ "rt.bad_char" [n 0], call_ "rt.bad_char" [n 55296]])]]
/-- The faults that no program can show, and why: of the model that three languages share, and of this one's own. -/
def blindRun : List (String × String) := [
  ("isLabel: …", "there is no `match`"),
  ("isCase: …", "there is no `match`"),
  ("caseOf: …", "there is no `match`"),
  ("renewed: …", "there is no `with`"),
  ("isOf: ((M.cls u).map (·.kinds.contains t)).getD (Dy.isA v t), its argument alone", "`isinstance` is asked of the classes themselves, and not of what they are a kind of"),
  ("eval: held v, its argument alone", "a variable is there when it has a value"),
  ("eval: c.copies && …", "there is no `with`"),
  ("eval: Dy.applies m, turned around", "no method is called"),
  ("stmt: .next ((x, .unset) :: ρ), .cont", "an annotation without a value is no statement of what a file means (PySyntax.lean)"),
  ("stmt: ts.any (isOf M v), turned around", "`isinstance` gives no name"),
  ("stmt: .next ρ, .cont", "only `raise` is a statement of its own, and nothing is said of what raises")]
def blind : List (String × String) := [
  ("pyDy: false, true", "no method is called")]
/-- The branches of the shared evaluator that nothing here can take, and why. -/
def neverRun : List (String × String) := [
  ("stmt: some (.next ((x, .unset) :: ρ))", "an annotation without a value is no statement of what a file means (PySyntax.lean)"),
  ("isLabel: …", "there is no `match`"),
  ("isCase: …", "there is no `match`"),
  ("caseOf: …", "there is no `match`"),
  ("named: …", "there is no `match`"),
  ("stmt: (eval n M ρ e).bind fun v => (caseOf …", "there is no `match`"),
  ("kwargs: …", "there is no `with`"),
  ("eval: (renewed …", "there is no `with`"),
  ("eval: (M.cls t).bind fun c => …", "there is no `with`"),
  ("eval: (eval n M ρ e).bind fun v => (kwargs …", "there is no `with`"),
  ("evals: (evals n M ρ es).map (us ++ ·)", "there is no `*xs`"),
  ("evals: (eval n M ρ e).bind fun v => match …", "there is no `*xs`"),
  ("stmt: stmts n M ρ b", "Python has no blocks"),
  ("stmt: stmts n M ((y, v) :: ρ) a", "`isinstance` gives no name"),
  ("stmt: stmts n M ρ b (2)", "`isinstance` gives no name"),
  ("stmt: (eval n M ρ e).bind fun v => if ts.any …", "`isinstance` gives no name"),
  ("eval: some (.sym s)", "Python's constants are strings"),
  ("eval: (eval n M ρ e).bind (Dy.cast t)", "Python has no casts"),
  ("eval: (evals n M ρ es).bind (make n M t)", "an object is made by calling its class's name"),
  ("eval: some (clsVal c)", "an object is made by calling its class's name"),
  ("eval: M.host k vs", "no method is called"),
  ("eval: Dy.method v m vs", "no method is called"),
  ("eval: (eval n M ρ e).bind fun v => (evals n M ρ es).bind fun vs => match …", "no method is called"),
  ("stmt: (eval n M ρ e).map fun _ => .next ρ", "only `raise` is a statement of its own, and nothing is said of what raises")]
/-- The same, of the language's own model. -/
def never : List (String × String) := []

def main (args : List String) : IO UInt32 := do
  let n := (args.head?.bind String.toNat?).getD Small.Cover.programs
  let mut g := mkStdGen ((args[1]?.bind String.toNat?).getD 1)
  let mut known := 0
  let mut asked : Array (Small.Cover.Call String) := #[]
  let mut taken : Std.HashSet Nat := {}
  let mut calls : Array String := #[]
  let mut cls := Tree.rtClasses
  IO.println start
  for c in records do IO.println ("\n".intercalate (c.lines ++ [""]))
  let meant (items : List PyItem) : IO FileOf := do
    let (f, _) := partOf "" "." [] { items := records ++ items, notes := [any, .simple "int"] }
    unless f.not.isEmpty do throw (.userError s!"not written, for {f.not}:\n{"\n".intercalate (items.flatMap PyItem.lines)}")
    return f
  cls := cls ++ (← meant []).classes
  for i in List.range (n + chosen.length) do
    let make : G (List PyItem × List (List Val × List Nat)) := do
      if let some b := chosen[i - n]? then if n ≤ i then
        return ([function s!"f{i}" (params.map (·.1)) b], ← (List.range 12).mapM fun _ => return (← params.mapM (value ·.2), [0, 2]))
      let t ← pick types; let s ← pick types
      let loops ← [t, s].zipIdx.mapM fun (t, k) => return (s!"l{i}_{k}", ← loopFn s!"l{i}_{k}" t, t)
      let b ← body { vars := params, loops := loops.map fun (n, _, t) => (n, t) } 4 t
      return (loops.map (·.2.1) ++ [function s!"f{i}" (params.map (·.1)) b], ← (List.range 8).mapM fun _ => return (← params.mapM (value ·.2), [← pick [0, 1, 0, 1, 4], ← pick [2, 3, 2, 3, 5]]))
    let ((items, argss), g') := make.run g
    g := g'
    for f in items do IO.println ("\n".intercalate (f.lines ++ [""]))
    let fns := (← meant items).fns
    for (vs, ks) in argss do
      let own := fns; let all := cls
      if let some us := vs.mapM shown then
        let text := s!"f{i}({", ".intercalate (us ++ ks.map fun k => s!"hosts[{k}]")})"
        asked := asked.push ⟨s!"f{i}", text, (call 400 ⟨own, all, host⟩ s!"f{i}" (vs ++ ks.map .fn)).bind shown,
          fun _ => (@Leanto.Backend.CoveredRun.call Covered.pyDy 400 ⟨own, all, host⟩ s!"f{i}" (vs ++ ks.map .fn)).bind shown⟩
      if let some v := call 400 ⟨fns, cls, host⟩ s!"f{i}" (vs ++ ks.map .fn) then
        let some w := shown v | IO.eprintln s!"f{i} gives {repr v}"; return 1
        let some us := vs.mapM shown | IO.eprintln s!"no value"; return 1
        let (again, hits) ← Small.Cover.taking fun _ => @Leanto.Backend.CoveredRun.call Covered.pyDy 400 ⟨fns, cls, host⟩ s!"f{i}" (vs ++ ks.map .fn)
        if again != some v then IO.eprintln s!"f{i}: the model with its branches noted gives something else"; return 1
        taken := taken.insertMany hits
        known := known + 1
        calls := calls.push s!"is_(\"f{i}\", {quote w}, lambda: f{i}({", ".intercalate (us ++ ks.map fun k => s!"hosts[{k}]")}))"
  -- (fewer programs, or others, may miss a branch that is rare)
  let mut told := ""
  let mut asks : List (String × List (String × String)) := []
  let rules := Leanto.Backend.CoveredRun.rules ++ Covered.rules
  let took := (rules.filter (taken.contains ·.at_)).length
  if args.isEmpty then
    let wrong := Small.Cover.wrong "Leanto/Backend/Dyn/Model.lean" Leanto.Backend.CoveredRun.rules taken neverRun ++ Small.Cover.wrong "Leanto/Backend/Python/PyModel.lean" Covered.rules taken never
    for w in wrong do IO.eprintln w
    unless wrong.isEmpty do return 1
    let some (what, more) ← Small.Cover.judge [("Leanto/Backend/Dyn/Model.lean", Leanto.Backend.CoveredRun.faults, blindRun), ("Leanto/Backend/Python/PyModel.lean", Covered.faults, blind)] asked | return 1
    told := s!"; {what}"
    asks := more
  -- a model that says nothing is not one that agrees
  if known < 2 * n then IO.eprintln s!"the model gives only {known} of {8 * n}"; return 1
  for c in calls do IO.println c
  for (fault, cs) in asks do IO.println s!"isnt({quote fault}, {", ".intercalate (cs.map fun (v, text) => s!"({quote v}, lambda: {text})")})"
  IO.println s!"if wrong:\n    sys.exit(f\"\{wrong} wrong\")\nprint(\"the model gives what Python's program gives: {known} calls of {n + chosen.length} functions, on {took} of the {rules.length} branches{told}\")"
  return 0
