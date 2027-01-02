import Leanto.Backend.Go.GoModel
import Leanto.Backend.Go.GoSyntax
import tests.fixtures.small.Cover
/-!
# The model of Go, against Go's compiler

Functions made at random, of what gen writes, that call rt.go, each other and functions that the host passes in; and some that are
chosen, so that every branch of the model is taken (Cover.lean).
`lean --run RandomGo.lean [<n> [<seed>]]` writes them as a program that fails if a call of one gives anything but what the model says of
the function, a tree that is written as gen writes one (GoAst.lean) and that the model has as `Ast.Fn.erase` says.
-/
open Leanto.Backend.Go Leanto.Backend.Go.Model

section
open Leanto.Backend.Check.Read
cover_model "../../../Leanto/Backend/Go/GoModel.lean" as Covered broken dots Ctl.leave 1
end
open Ast (E Ty)

abbrev G := StateM StdGen
def upto (n : Nat) : G Nat := do let (k, g) := randNat (← get) 0 (n - 1); set g; return k
def pick {α} [Inhabited α] (xs : List α) : G α := return xs[← upto xs.length]!
def few {α} (n : Nat) (g : G α) : G (List α) := do (List.range (← upto n)).mapM fun _ => g

/-- `list`, `arr` and `opt`: of `Nat`s; the last three are declared in `start`. -/
inductive T where | nat | int | u (w : Nat) | bool | chr | str | chars | list | arr | opt | record | plain | shape deriving BEq, Inhabited
def name (n : String) : Ty := .app (n.splitOn ".") []
def natT : Ty := name "rt.Nat"
def listT (t : Ty) : Ty := .ptr (.app ["rt", "List"] [t])
def T.go : T → Ty
  | .nat => natT | .int => name "rt.Int" | .u w => name s!"uint{w}" | .bool => name "bool" | .chr => name "rune" | .str => name "string" | .chars => name "rt.Chars"
  | .list => listT natT | .arr => .slice natT | .opt => .ptr natT | .record => name "Rec" | .plain => name "Plain" | .shape => name "Shape"
def types : List T := [.nat, .nat, .nat, .int, .int, .u 8, .u 32, .u 64, .bool, .chr, .str, .chars, .chars, .chars, .list, .list, .arr, .arr, .opt, .record, .record, .plain, .shape]
def nats : List Nat := [0, 1, 2, 3, 7, 10, 97, 255, 256, 0xd800, 0x1f600, 2 ^ 32 - 1, 2 ^ 53, 2 ^ 63, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 70]
def small : List Nat := [0, 1, 1, 2, 3]
def chrs : List Char := ['a', 'b', 'z', '0', '\'', '\\', '\n', 'é', '\ufffd', '😀']
def strs : List String := ["", "a", "b", "ab", "\"", "\\n", "é", "a😀", "\ufffd", "\ue000"]
def plains : List String := ["Red", "Green", "Blue"]
def quote (s : String) := "\"" ++ String.join (s.toList.map fun c => if c == '"' || c == '\\' then s!"\\{c}" else if c == '\n' then "\\n" else c.toString) ++ "\""

/-- A value, and Go that gives it. -/
partial def value : T → G (Val × String)
  | .nat => do let n ← pick (← pick [small, nats]); return (.nat n, s!"rt.NatFromString(\"{n}\")")
  | .int => do let n ← pick (small ++ nats); let i : Int := if (← upto 2) == 0 then n else -n; return (.int i, s!"rt.IntFromString(\"{i}\")")
  | .u w => do let n := (← pick (small ++ nats)) % 2 ^ w; return (.u w n, s!"uint{w}({n})")
  | .bool => do let b := (← upto 2) == 0; return (.bool b, s!"{b}")
  | .chr => do let c ← pick chrs; return (.chr c.toNat, s!"rune({c.toNat})")
  | .str => do let s ← pick strs; return (.str s, quote s)
  | .chars => do let s := (← pick strs) ++ (← pick strs); return (.chars (s.toList.map (·.toNat)), s!"rt.StrChars({quote s})")
  | .list => do let vs ← few 5 (value .nat); return (ofItems (vs.map (·.1)), s!"rt.ToList([]rt.Nat\{{", ".intercalate (vs.map (·.2))}})")
  | .arr => do let vs ← few 5 (value .nat); return (.arr (vs.map (·.1)), s!"[]rt.Nat\{{", ".intercalate (vs.map (·.2))}}")
  | .opt => do if (← upto 3) == 0 then return (.nil, "nil") else let (v, t) ← value .nat; return (.ptr v, s!"rt.Some({t})")
  | .record => do let (a, x) ← value .nat; let (s, y) ← value .str; return (.data "Rec" [("A", a), ("S", s)], s!"Rec\{{x}, {y}}")
  | .plain => do let k ← pick plains; return (.data k [], k)
  | .shape => do
    let (a, x) ← value .nat; let (b, y) ← value .nat
    match ← upto 3 with
    | 0 => return (.data "Dot" [], "Dot{}")
    | 1 => return (.data "Circle" [("R", a)], s!"Circle\{{x}}")
    | _ => return (.data "Box" [("W", a), ("H", b)], s!"Box\{{x}, {y}}")

/-! ## Trees, shortly -/

def v (x : String) : E := .id x
def call_ (f : String) (es : List E) : E := .call (.name (f.splitOn ".") []) es false
/-- `e.m(es)` -/
def _root_.Leanto.Backend.Go.Ast.E.dot (e : E) (m : String) (es : List E := []) : E := .call (.mem e m) es false
def int (n : Nat) : E := .int n
def conv (t : String) (e : E) : E := .conv (name t) e
def num (n : Nat) : E := call_ "rt.NatOf" [int n]
def rec_ (a s : E) : E := .lit (name "Rec") [("A", a), ("S", s)]
def asks (e : E) (t : String) : E := .is e (name t)
def nils : E := v "nil"
def noNats : E := .lit (.slice natT) []
def ret (e : E) : Ast.S := .ret [e]
def ifS (q : E) (a : List Ast.S) (b : List Ast.S := []) : Ast.S := .ifS none q a b

structure Ctx where
  vars : List (String × T)
  /-- the loops that can be called: the type of what each gathers and gives -/
  loops : List (String × T) := []
def Ctx.add (c : Ctx) (x : String) (t : T) : Ctx := { c with vars := (x, t) :: c.vars.filter (·.1 != x) }
def var (c : Ctx) (t : T) : G E := do return v (← pick ((c.vars.filter (·.2 == t)).map (·.1)))

/-- An expression of type `t`. (`rt.Same`: Go works out what is constant, and refuses one that doesn't fit.) -/
partial def expr (c : Ctx) (d : Nat) (t : T) : G E := do
  let e (t : T) := expr c (d - 1) t
  let here := (c.vars.filter (·.2 == t)).map (·.1)
  let lit : G E := match t with
    | .nat => do if (← upto 3) == 0 then return call_ "rt.NatFromString" [.str s!"{← pick nats}"] else return num (← pick small)
    | .int => do if (← upto 4) == 0 then return call_ "rt.IntFromString" [.str s!"-{← pick nats}"] else return call_ "rt.IntOf" [← pick [.un "-" (int 3), .un "-" (int 1), int 0, int 2, int 7]]
    | .u w => return call_ "rt.Same" [conv s!"uint{w}" (int ((← pick (small ++ nats)) % 2 ^ w))]
    | .bool => return v (← pick ["true", "false"])
    | .chr => do let c ← pick chrs; if (← upto 2) == 0 then return .chr c.toNat else return conv "rune" (int (← pick [10, 233, 65535, 128512]))
    | .str => return .str (← pick strs)
    | .chars => pick [.lit (name "rt.Chars") [], call_ "rt.CharsOf" [.chr 97], call_ "rt.CharsOf" [.chr 98, conv "rune" (int 233), .chr 99]]
    | .list => return call_ "rt.Cons" [← expr c 0 .nat, nils] | .arr => pure noNats
    | .opt => return call_ "rt.Some" [← expr c 0 .nat]
    | .record => return rec_ (← expr c 0 .nat) (← expr c 0 .str)
    | .plain => return v (← pick plains)
    | .shape => return .lit (name "Dot") []
  if d == 0 || (← upto 6) == 0 then
    if (← upto 4) != 0 && !here.isEmpty then return v (← pick here) else return ← lit
  if (← upto 10) == 0 then if let some (f, _) := c.loops.find? (·.2 == t) then
    return call_ f [← e .list, ← e t, v "f", v "g"]
  let arith (t : T) : G E := return (← e t).dot (← pick ["Add", "Add", "Sub", "Mul", "Div", "Mod"]) [← e t]
  match t with
  | .nat => match ← upto 15 with
    | 0 => return call_ "rt.NatOf" [← e (.u 64)]
    | 1 => return call_ "rt.NatOf" [conv "uint64" (← e (← pick [T.u 8, .u 32, .chr]))]
    | 2 => return (← e .int).dot "ToNat"
    | 3 => return call_ "rt.Len" [← e .arr]
    | 4 => return .idx (← var c .arr) ((← e .nat).dot "Int")
    | 5 => return .idx (← var c .arr) (int (← upto 3))
    | 6 => return .mem (← var c .list) "Head"
    | 7 => return .mem (.mem (← var c .list) "Tail") "Head"
    | 8 => return .mem (← e .record) "A"
    | 9 => return call_ "f" [← e .nat]
    | 10 => return .un "*" (← var c .opt)
    | 11 =>
      let h ← var c .shape
      pick [.mem (asks h "Circle") "R", .mem (asks h "Box") "W", .mem (asks h "Box") "H"]
    | _ => arith t
  | .int => match ← upto 6 with
    | 0 => return (← e .nat).dot "ToInt"
    | _ => arith t
  | .u w => match ← upto 9 with
    | 0 => return conv s!"uint{w}" (← e (.u (← pick [8, 32, 64])))
    | 1 => return conv s!"uint{w}" (← var c .chr)
    | 2 => do let x := (← e .nat).dot "Low64"; return if w == 64 then x else conv s!"uint{w}" x
    | 3 => return .bin ">>" (← e t) (int (← upto 70))
    | 4 => return .bin ">>" (← e t) (.bin "&" (← e t) (int (w - 1)))
    | _ => return .bin (← pick ["+", "+", "-", "*", "^", "&"]) (← e t) (← e t)
  | .bool => match ← upto 16 with
    | 0 => return .un "!" (← e t)
    | 1 | 2 | 3 => return .bin (← pick ["&&", "||"]) (← e t) (← e t)
    | 4 => return call_ "rt.StrLt" [← e .str, ← e .str]
    | 5 => return (← e .chars).dot "IsEmpty"
    | 6 => return .bin (← pick ["==", "!="]) (← var c (← pick [T.list, .opt])) nils
    | 7 => return .call (.name ["rt", "Is"] [name (← pick ["Dot", "Circle", "Box"])]) [← e .shape] false
    | 8 => return call_ "g" [← e .nat, ← e .nat]
    | 9 | 10 => let s ← pick [T.str, .plain, .bool, .nat, .int]; return .bin (← pick ["==", "!="]) (← e s) (← e s)
    | 11 | 12 => let s ← pick [T.nat, .int]; return (← e s).dot (← pick ["Lt", "Le"]) [← e s]
    | _ => do
      let s ← pick [T.u 8, .u 32, .u 64, .chr]
      let o ← pick ["<", "<=", ">", ">=", "==", "!="]
      match ← upto 3 with
      | 0 => return .bin o (← var c s) (int (← pick small))
      | 1 => return .bin o (conv "uint64" (← var c .chr)) (conv "uint64" (← e (.u 32)))
      | _ => return .bin o (← e s) (← e s)
  | .chr => match ← upto 3 with
    | 0 => return call_ "rt.CharOfNat" [← e .nat]
    | 1 => return (← e .chars).dot "Head"
    | _ => lit
  | .str => match ← upto 5 with
    | 0 => return (← e .nat).dot "String"
    | 1 | 2 => return call_ "rt.StrOfChars" [← e .chars]
    | 3 => return .mem (← e .record) "S"
    | _ => return .bin "+" (← e t) (← e t)
  | .chars => match ← upto 10 with
    | 0 => return call_ "rt.StrChars" [← e .str]
    | 1 | 2 => return call_ "rt.ReverseChars" [← e t]
    | 3 => return call_ "rt.ReverseCharsOnto" [← e t, ← e t]
    | 4 | 5 => return (← e t).dot "Tail"
    | 6 => return .call (.name ["rt", "CharsOf"] []) [call_ "rt.SliceOfChars" [← e t]] true
    | _ => return call_ "rt.ConsChar" [← e .chr, ← e t]
  | .list => match ← upto 7 with
    | 0 => return call_ "rt.Reverse" [← e t]
    | 1 => return call_ "rt.ReverseOnto" [← e t, ← e t]
    | 2 => return call_ "rt.ToList" [← e .arr]
    | 3 => return .mem (← var c t) "Tail"
    | _ => return call_ "rt.Cons" [← e .nat, ← e t]
  | .arr => match ← upto 7 with
    | 0 => return call_ "rt.SetAt" [← e t, ← e .nat, ← e .nat]
    | 1 => return call_ "rt.Append" [← e t, ← e t]
    | 2 | 3 => return call_ "rt.Slice" [← e t, ← e .nat, ← e .nat]
    | 4 => return call_ "rt.OfList" [← e .list]
    | _ => return call_ "rt.Push" [← e t, ← e .nat]
  | .opt => return call_ "rt.Some" [← e .nat]
  | .record => if (← upto 2) == 0 then return rec_ (← e .nat) (← e .str) else return .lit (name "Rec") [("S", ← e .str), ("A", ← e .nat)]
  | .plain => lit
  | .shape => match ← upto 2 with
    | 0 => return .lit (name "Circle") [("R", ← e .nat)]
    | _ => return .lit (name "Box") [("W", ← e .nat), ("H", ← e .nat)]

/-- (Go refuses a variable that nothing uses.) -/
def used (x : String) : Ast.S := .set [v "_"] [v x]
def new (x : String) (t : T) (e : E) : List Ast.S := [.var [x] t.go (some e), used x]
def decl (x : String) (e : E) : Ast.S := .decl [x] [e]
def set (l e : E) : Ast.S := .set [l] [e]
/-- Something new for a variable, or for a field. -/
def change (c : Ctx) : G Ast.S := do
  if (← upto 3) == 0 then
    let r ← var c .record
    if (← upto 2) == 0 then return set (.mem r "A") (← expr c 2 .nat) else return set (.mem r "S") (← expr c 2 .str)
  let (y, s) ← pick (c.vars.filter (·.1 != "l"))
  if s == .opt && (← upto 3) == 0 then return set (v y) nils else return set (v y) (← expr c 2 s)
/-- Two values made of one that may have room to grow, and all three seen: what is done to one mustn't show in another. -/
def shared (c : Ctx) (t : T) : G (List Ast.S) := do
  let n := expr c 1 .nat
  let ch := expr c 1 .chr
  let z := v "z"; let z1 := v "z1"; let z2 := v "z2"; let xs := v "xs"
  let append (a b : E) : E := call_ "rt.Append" [a, b]
  let push (a b : E) : E := call_ "rt.Push" [a, b]
  let cons (a b : E) : E := call_ "rt.ConsChar" [a, b]
  if t == .arr then
    let one := return push noNats (← n)
    let grow := do pick [append z (← one), append z (← one), append z (← expr c 1 t), append z (push xs (← n)), push z (← n), call_ "rt.SetAt" [z, num 0, ← n]]
    -- (the first: Go's `append` makes room for more than it needs)
    let first ← pick [append (append xs xs) (← one), append (← expr c 1 t) (push xs (← n)), call_ "rt.Slice" [xs, num (← upto 2), num (← upto 4)], call_ "rt.OfList" [call_ "rt.Cons" [← n, v "l0"]]]
    return [decl "z" first, decl "z1" (← grow), decl "z2" (← grow), ret (append (append z1 z2) (append z xs))]
  let onto (a b : E) : E := call_ "rt.ReverseCharsOnto" [a, b]
  let grow := do pick [cons (← ch) z, cons (← ch) (cons (← ch) z), cons (← ch) (z.dot "Tail"), onto (← var c .chars) z]
  let out (e : E) : Ast.S := ret (if t == .str then call_ "rt.StrOfChars" [e] else e)
  -- (the longest that a room of 32 bytes may get, and beyond: a character of four bytes at each place there)
  if (← upto 4) == 0 then
    return decl "z" (call_ "rt.CharsOf" (List.replicate (1 + (← upto 8)) (.chr 97))) ::
      (List.range 9).map (fun _ => set z (cons (conv "rune" (int 128512)) (cons (.chr 97) z))) ++ [out z]
  return [decl "z" (cons (← ch) (cons (← ch) (← expr c 1 .chars))), decl "z1" (← grow), decl "z2" (← grow), out (onto z1 (onto z2 z))]
/-- Statements that return a `t`. -/
partial def body (c : Ctx) (d : Nat) (t : T) : G (List Ast.S) := do
  if [T.arr, .chars, .str].contains t && (← upto 3) == 0 then return ← shared c t
  let more (c : Ctx) := body c (d - 1) t
  if d == 0 then return [ret (← if t == .opt && (← upto 3) == 0 then pure nils else expr c 2 t)]
  let x := s!"x{d}"
  let y := s!"y{d}"
  match ← upto 15 with
  | 0 | 1 => do
    let s ← pick types
    return new x s (← if s == .opt && (← upto 3) == 0 then pure nils else expr c 2 s) ++ (← more (c.add x s))
  -- a copy, and then something new for one of the two
  | 2 | 3 => do
    let r ← var c .record
    let c := c.add x .record
    return [decl x r, used x, set (.mem (← pick [v x, r]) "A") (← expr c 2 .nat)] ++ (← more c)
  | 4 | 5 => return (← change c) :: (← more c)
  -- a block that goes on after it: what it declares is its own, and what it sets is not
  | 6 => do
    let (z, s) ← pick (c.vars.filter fun (z, _) => z != "l" && z != "f" && z != "g")
    let b := new z s (← if s == .opt then pure nils else expr c 2 s) ++ [← change c, ← change c]
    return .block b :: (← more c)
  | 7 => return ifS (← expr c 2 .bool) [← change c, ← change c] [← change c] :: (← more c)
  | 8 => return ifS (.bin "!=" (← var c .opt) nils) (← more c) :: (← more c)
  | 9 => return [ifS (← expr c 2 .bool) (← more c) (← more c)]
  | 10 => return ifS (← expr c 2 .bool) (← more c) [ifS (← expr c 2 .bool) (← more c)] :: (← more c)
  | 11 => return .ifS (some (.decl [y, "ok"] [asks (← var c .shape) "Circle"])) (v "ok") (new x .nat (.mem (v y) "R") ++ (← more (c.add x .nat))) [] :: (← more c)
  | 12 =>
    return [.typeSwitch (some y) (← var c .shape) [([name "Circle"], new x .nat (.mem (v y) "R") ++ (← more (c.add x .nat))),
      ([name "Box"], new x .nat ((E.mem (v y) "W").dot "Sub" [.mem (v y) "H"]) ++ (← more (c.add x .nat)))] (some (← more c))]
  | 13 => return .typeSwitch none (← var c .shape) [([name "Dot", name "Box"], [← change c])] (some [← change c]) :: (← more c)
  | _ => return [.switch (some (← expr c 1 .plain)) [(← pick [[v "Red"], [v "Red", v "Blue"]], ← more c)] (some (← more c))]

def params : List (String × T) := [("a", .nat), ("b", .nat), ("i", .int), ("u", .u 8), ("v", .u 32), ("w", .u 64), ("q", .bool), ("c", .chr), ("s", .str), ("cs", .chars), ("l0", .list),
  ("xs", .arr), ("o", .opt), ("r", .record), ("p", .plain), ("h", .shape)]
/-- Functions of the host: of one number, and of two. -/
def host : Nat → List Val → Option Val
  | 0, [.nat n] => some (.nat (n * n + 1)) | 1, [.nat n] => some (.nat (n / 2))
  | 2, [.nat n, .nat m] => some (.bool (n < m)) | 3, [.nat n, .nat m] => some (.bool ((n + m) % 2 == 0)) | _, _ => none
/-- A function with the parameters `ps`, and two of the host's. -/
def function (name_ : String) (ps : List (String × T)) (t : T) (body : List Ast.S) : Ast.Fn :=
  { name := name_, rets := [t.go], body
    params := ps.map (fun (x, t) => (x, t.go)) ++ [("f", .func [natT] [natT]), ("g", .func [natT, natT] [name "bool"])] }

/-- A loop over a list, that gathers a `t`. -/
def loopFn (name : String) (t : T) : G Ast.Fn := do
  -- (each variable that an expression may need, of some value)
  let c : Ctx := { vars := ("l", .list) :: ("acc", t) :: params }
  let lets ← params.mapM fun (x, t) => return new x t (← fixed t)
  let on := set (v "l") (.mem (v "l") "Tail")
  let skip ← if (← upto 2) == 0 then pure [ifS (← expr c 2 .bool) [on, .cont]] else pure []
  return function name [("l", .list), ("acc", t)] t [.forS none none none (ifS (.bin "==" (v "l") nils) [ret (← expr { vars := [("acc", t)] } 0 t)] :: lets.flatten ++
    set (v "a") (.mem (v "l") "Head") :: skip ++ [set (v "acc") (← expr c 2 t), on])]
where fixed (t : T) : G E := match t with
  | .opt => pure (call_ "rt.Some" [num 2]) | .list => pure (v "l") | .arr => pure (call_ "rt.OfList" [v "l"])
  | t => expr { vars := [] } 0 t

/-- What a value is shown as, here and in `start`. -/
partial def shown (v : Val) : Option String := match items v with
  | some vs@(_ :: _) => return s!"[{", ".intercalate (← vs.mapM shown)}]"
  | _ => match v with
  | .nat n | .u _ n | .chr n => some s!"{n}" | .int i => some s!"{i}" | .bool b => some s!"{b}"
  | .str s => some s!"{s.toList.map (·.toNat)}" | .chars cs => some s!"{cs}"
  | .arr vs => return s!"[{", ".intercalate (← vs.mapM shown)}]"
  | .nil => some "nil" | .ptr v => return s!"Some({← shown v})"
  | .data "Rec" fs => return s!"Rec({← shown (← fs.lookup "A")}, {← shown (← fs.lookup "S")})"
  | .data "Circle" fs => return s!"Circle({← shown (← fs.lookup "R")})"
  | .data "Box" fs => return s!"Box({← shown (← fs.lookup "W")}, {← shown (← fs.lookup "H")})"
  | .data k [] => some k
  | _ => none

def start := r#"package main

import (
	"fmt"
	"os"
	"strings"

	"leanto/rt"
)

type Rec struct {
	A rt.Nat
	S string
}
type Plain uint8

const (
	Red Plain = iota
	Green
	Blue
)

type Shape interface{ isShape() }
type Dot struct{}
type Circle struct{ R rt.Nat }
type Box struct{ W, H rt.Nat }

func (Dot) isShape()    {}
func (Circle) isShape() {}
func (Box) isShape()    {}

func list[T any](xs []T) string {
	var out []string
	for _, x := range xs {
		out = append(out, shown(x))
	}
	return "[" + strings.Join(out, ", ") + "]"
}
func shown(x any) string {
	switch x := x.(type) {
	case rt.Nat:
		return x.String()
	case rt.Int:
		return x.String()
	case string:
		return list([]rune(x))
	case rt.Chars:
		return shown(rt.StrOfChars(x))
	case *rt.List[rt.Nat]:
		if x == nil {
			return "nil"
		}
		return list(rt.OfList(x))
	case []rt.Nat:
		return list(x)
	case *rt.Nat:
		if x == nil {
			return "nil"
		}
		return "Some(" + x.String() + ")"
	case Rec:
		return "Rec(" + shown(x.A) + ", " + shown(x.S) + ")"
	case Plain:
		return []string{"Red", "Green", "Blue"}[x]
	case Dot:
		return "Dot"
	case Circle:
		return "Circle(" + shown(x.R) + ")"
	case Box:
		return "Box(" + shown(x.W) + ", " + shown(x.H) + ")"
	}
	return fmt.Sprint(x)
}

var wrong = 0

func is(name, want string, f func() any) {
	got := func() (s string) {
		defer func() {
			if e := recover(); e != nil {
				s = fmt.Sprint("a panic: ", e)
			}
		}()
		return shown(f())
	}()
	if got != want {
		wrong++
		if wrong < 6 {
			fmt.Fprintf(os.Stderr, "%s: %s, and the model gives %s\n", name, got, want)
		}
	}
}

// What the model would give with a fault, of a call of which it says nothing without: the program must not.
func isnt(fault string, want []string, fs ...func() any) {
	gives := func(f func() any) (s string) {
		defer func() {
			if e := recover(); e != nil {
				s = "a panic"
			}
		}()
		return shown(f())
	}
	for k, f := range fs {
		if gives(f) != want[k] {
			return
		}
	}
	wrong++
	fmt.Fprintf(os.Stderr, "the model can have this wrong, and no program shows it: %s\n", fault)
}

func square(n rt.Nat) rt.Nat      { return n.Mul(n).Add(rt.NatOf(1)) }
func half(n rt.Nat) rt.Nat        { return n.Div(rt.NatOf(2)) }
func less(n, m rt.Nat) bool       { return n.Lt(m) }
func even(n, m rt.Nat) bool       { return n.Add(m).Mod(rt.NatOf(2)) == rt.NatOf(0) }
"#
def hostText : List String := ["square", "half", "less", "even"]

/-- Functions that take the branches of the model that the random ones don't: what each gives, and its body. -/
def chosen : List (T × List Ast.S) :=
  let a := v "a"; let b := v "b"; let s := v "s"; let c := v "c"; let u := v "u"; let w := v "w"; let x := v "x"; let y := v "y"; let xs := v "xs"; let l0 := v "l0"; let q := v "q"
  let same (e : E) : E := call_ "rt.Same" [e]
  let bin (o : String) (a b : E) : E := .bin o a b
  let mul (a b : E) : E := .bin "*" a b
  let or (es : List E) : E := match es with | e :: es => es.foldl (.bin "||") e | [] => v "false"
  let no (e : E) : E := .un "!" e
  let later : List Ast.S := [.var ["x"] natT none]
  let either : List Ast.S := [ifS q [set x a] [set x b], ret x]
  let mapT : Ty := .app ["rt", "Map"] [natT, natT]
  let node (size key left : E) : E := .un "&" (.lit mapT [("Size", size), ("Key", key), ("Val", b), ("Left", left), ("Right", nils)])
  let few (e : E) : E := e.dot "Asked" [v "isFew"]
  [(.nat, [decl "x" (conv "uint16" (int 3)), decl "y" (conv "uint16" (v "v")), ret (call_ "rt.NatOf" [conv "uint64" (bin "+" (bin "^" (mul x y) (conv "uint16" (a.dot "Low64"))) (conv "uint16" u))])]),
  (.str, [ret (bin "+" (same (call_ "rt.HostStr" [s])) (same s))]),
  (.chr, [ifS q [ret (call_ "rt.HostChar" [c])], ret (same c)]),
  (.chars, [ret (same (v "cs"))]),
  (.bool, [ret (bin "==" (call_ "rt.IsStr" [s]) (call_ "rt.IsChar" [c]))]),
  (.arr, [ret (same xs)]),
  (.list, [ret (same l0)]),
  (.record, [ret (same (v "r"))]),
  (.arr, [decl "xss" (call_ "rt.Push" [call_ "rt.Push" [.lit (.slice (.slice natT)) [], xs], call_ "rt.OfList" [l0]]), ifS q [ret (.idx (v "xss") (int 0))], ret (.idx (v "xss") (int 1))]),
  (.nat, [decl "t" (call_ "rt.PairOf" [a, s]), ifS (bin "==" (.mem (v "t") "B") (.str "a")) [ret b], ret (.mem (v "t") "A")]),
  (.str, [decl "x" (.un "&" (rec_ a s)), ret (bin "+" (.mem x "S") ((E.mem x "A").dot "String"))]),
  (.nat, later ++ either),
  -- what doesn't fit, and two that are the same
  (.u 8, [decl "x" (bin "^" u (int 16)), ret (mul (mul x x) (int 3))]), (.u 64, [decl "x" (bin "^" w (int 4294967311)), ret (mul (mul x x) x)]),
  (.nat, [decl "x" (bin "^" (conv "uint16" (v "v")) (int 511)), ret (call_ "rt.NatOf" [conv "uint64" (mul (mul x x) x)])]),
  -- (of these the model says nothing)
  (.nat, [ret (.lit natT [])]), (.int, [ret (.lit (name "rt.Int") [])]),
  (.u 8, [decl "x" (conv "uint8" (int 3)), decl "y" (conv "uint8" (int 200)), ret (bin "-" x y)]),
  (.u 64, [decl "x" (conv "uint64" (int 18446744073709551000)), ret (bin "-" (bin "+" (bin "+" x x) x) w)]),
  (.u 8, [decl "x" (conv "uint8" (int 200)), ret (bin "+" (bin "+" x x) x)]),
  (.bool, [decl "x" c, decl "y" c, ret (or [bin "<" x y, no (bin "<=" x y)])]),
  (.bool, [decl "x" u, decl "y" w, ret (or [bin "<" u x, bin ">" w y, no (bin "<=" (v "v") (v "v")), no (bin ">=" w y)])]),
  -- (the low half of a number of 65 bits)
  (.u 64, [ret ((call_ "rt.NatFromString" [.str s!"{2 ^ 64 + 2 ^ 63 + 5}"]).dot "Low64")]),
  -- a value that nothing uses, and a mention of a variable that has none yet
  (.nat, set (v "_") (a.dot "Add" [b]) :: later ++ used "x" :: either),
  (.nat, later ++ [ifS q [set x a], ret x]),
  (.bool, [decl "x" (node (num 1) a nils), decl "y" (node (num 70) b x), ret (bin "&&" (bin "&&" (few y) (few x)) (few y))])]
/-- One that `Asked` asks. -/
def isFew : Ast.Fn :=
  let x := v "v"; let below (side : String) : E := (E.mem x side).dot "Asked" [v "isFew"]
  { name := "isFew", params := [("v", .ptr (.app ["rt", "Map"] [natT, natT]))], rets := [name "bool"]
    body := [ret (.bin "||" (.bin "==" x nils) (.bin "&&" (.bin "&&" ((E.mem x "Key").dot "Lt" [num 1000]) (below "Left")) (below "Right")))] }
/-- The faults that no program can show, and why. -/
def blind : List (String × String) :=
  let large := "Go's compiler refuses a constant that its type doesn't hold"
  let same := "Lean takes it for the same"
  [("like: 0 ≤ i ∧ i < 2 ^ w, ∨", large), ("like: i < 2 ^ w, ≤", large), ("like: 2, 3", large),
    ("like: 0 ≤ i ∧ i < 2 ^ 31, ∨", large), ("like: i < 2 ^ 31, ≤", large), ("like: 2, 3 (2)", large), ("like: 31, 32", large),
    ("rt: 0 ≤ i ∧ i < 2 ^ 64, ∨", large), ("rt: i < 2 ^ 64, ≤", large), ("rt: 2, 3", large), ("rt: 64, 65", large),
    ("rt: -(2 ^ 63) ≤ i ∧ i < 2 ^ 63, ∨", large), ("rt: -(2 ^ 63) ≤ i, <", large), ("rt: 2, 3 (2)", large), ("rt: 63, 64", large),
    ("rt: i < 2 ^ 63, ≤", large), ("rt: 2, 3 (3)", large), ("rt: 63, 64 (2)", large),
    ("convert: 0, 1", "the number there only says the type"), ("convert: 0, 1 (2)", "the number there only says the type"),
    ("text: decide n.isValidChar, its argument alone", same), ("rt: some (cons a b), its argument alone", same),
    ("eval: held v, its argument alone", "`held` is asked again wherever the value goes"),
    ("make: t = \"[]\" ∨ t.startsWith \"[]\", ∧", "the tree of a generated function says `[]` of every slice; only the runtime's (GoRt.lean) says of what"),
    ("make: t = \"rt.List\" ∨ t = \"rt.Pair\", ∧", "gen writes no `rt.List{}`: its `nil` is the empty list")]
/-- The branches of the model that nothing can take, and why. -/
def never : List (String × String) := [("set: []", "`stmt` gives a value only to a variable, or a field, that there is")]

def main (args : List String) : IO UInt32 := do
  let n := (args.head?.bind String.toNat?).getD Small.Cover.programs
  let mut g := mkStdGen ((args[1]?.bind String.toNat?).getD 1)
  let mut known := 0
  let mut taken : Std.HashSet Nat := {}
  let mut calls : Array String := #[]
  let mut asked : Array (Small.Cover.Call String) := #[]
  IO.println start
  let write (f : Ast.Fn) : IO Leanto.Backend.Check.Read.Fun := do
    let wrong := GoFile.odd { items := [.fn f] }
    unless wrong.isEmpty do throw (.userError s!"not written, for {wrong}:\n{"\n".intercalate f.lines}")
    let some g := f.erase | throw (.userError s!"{f.name}: the model has no word for a part of it")
    IO.println ("\n".intercalate f.lines)
    return g
  let few ← write isFew
  for i in List.range (n + chosen.length) do
    let make : G (List Ast.Fn × List (List (Val × String) × List Nat)) := do
      if let some (t, b) := chosen[i - n]? then if n ≤ i then
        return ([function s!"f{i}" params t b], ← (List.range 12).mapM fun _ => return (← params.mapM (value ·.2), [0, 2]))
      let t ← pick types; let s ← pick types
      let loops ← [t, s].zipIdx.mapM fun (t, k) => return (s!"l{i}_{k}", ← loopFn s!"l{i}_{k}" t, t)
      let b ← body { vars := params, loops := loops.map fun (n, _, t) => (n, t) } 4 t
      return (loops.map (·.2.1) ++ [function s!"f{i}" params t b], ← (List.range 5).mapM fun _ => return (← params.mapM (value ·.2), [← upto 2, 2 + (← upto 2)]))
    let ((made, argss), g') := make.run g
    g := g'
    let mut fns := [few]
    for f in made do fns := fns ++ [← write f]
    for (vs, ks) in argss do
      let all := fns
      let again := fun _ => Covered.call (R := Leanto.Backend.Go.Covered.model) 400 ⟨all, host⟩ s!"f{i}" (vs.map (·.1) ++ ks.map .fn)
      let text := s!"f{i}({", ".intercalate (vs.map (·.2) ++ ks.map (hostText[·]!))})"
      asked := asked.push ⟨s!"f{i}", text, (call (R := Leanto.Backend.Go.Model.model) 400 ⟨fns, host⟩ s!"f{i}" (vs.map (·.1) ++ ks.map .fn)).bind shown, fun _ => (again ()).bind shown⟩
      if let some v := call (R := Leanto.Backend.Go.Model.model) 400 ⟨fns, host⟩ s!"f{i}" (vs.map (·.1) ++ ks.map .fn) then
        let some w := shown v | IO.eprintln s!"f{i} gives {repr v}"; return 1
        let (again, hits) ← Small.Cover.taking fun _ => Covered.call (R := Leanto.Backend.Go.Covered.model) 400 ⟨fns, host⟩ s!"f{i}" (vs.map (·.1) ++ ks.map .fn)
        unless again == some v do IO.eprintln s!"f{i}: the model with its branches noted gives something else"; return 1
        taken := taken.insertMany hits
        known := known + 1
        calls := calls.push s!"\tis(\"f{i}\", {quote w}, func() any \{ return f{i}({", ".intercalate (vs.map (·.2) ++ ks.map (hostText[·]!))}) })"
  -- (fewer programs, or others, may miss a branch that is rare)
  if args.isEmpty then
    let wrong := Small.Cover.wrong "Leanto/Backend/Go/GoModel.lean" Covered.rules taken never
    for w in wrong do IO.eprintln w
    unless wrong.isEmpty do return 1
  -- (with fewer programs, or others, one may not show)
  let mut told := ""
  let mut asks : List String := []
  if args.isEmpty then
    let some (what, more) ← Small.Cover.judge [("Leanto/Backend/Go/GoModel.lean", Covered.faults, blind)] asked | return 1
    told := s!"; {what}"
    asks := more.map fun (fault, cs) => s!"\tisnt({quote fault}, []string\{{", ".intercalate (cs.map (quote ·.1))}}, {", ".intercalate (cs.map fun (_, it) => s!"func() any \{ return {it} }")})"
  -- a model that says nothing is not one that agrees
  if known < 2 * n then IO.eprintln s!"the model gives only {known} of {5 * n}"; return 1
  -- (in parts: the compiler is slow with one long function)
  for k in List.range (calls.size / 50 + 1) do
    IO.println s!"func part{k}() \{\n{"\n".intercalate ((calls.toList.drop (50 * k)).take 50)}\n}"
  IO.println "func main() {"
  for k in List.range (calls.size / 50 + 1) do IO.println s!"\tpart{k}()"
  for a in asks do IO.println a
  IO.println s!"\tif wrong > 0 \{\n\t\tfmt.Fprintln(os.Stderr, wrong, \"wrong\")\n\t\tos.Exit(1)\n\t}\n\tfmt.Println(\"the model gives what Go's program gives: {known} calls of {n + chosen.length} functions, on all but {never.length} of its {Covered.rules.length} branches{told}\")\n}"
  return 0
