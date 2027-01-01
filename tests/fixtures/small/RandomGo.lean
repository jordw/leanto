import Leanto.Backend.Go.GoModel
import tests.fixtures.small.Cover
/-!
# The model of Go, against Go's compiler

Functions made at random, of what gen writes, that call rt.go, each other and functions that the host passes in; and some that are
chosen, so that every branch of the model is taken (Cover.lean).
`lean --run RandomGo.lean [<n> [<seed>]]` writes them as a program that fails if a call of one gives anything but what the model says of
the function that `readFn` reads its text as.
-/
open Leanto.Backend.Go Leanto.Backend.Go.Model Leanto.Backend.Check.Read

cover_model "../../../Leanto/Backend/Go/GoModel.lean" as Covered broken dots Ctl.leave 1

abbrev G := StateM StdGen
def upto (n : Nat) : G Nat := do let (k, g) := randNat (← get) 0 (n - 1); set g; return k
def pick {α} [Inhabited α] (xs : List α) : G α := return xs[← upto xs.length]!
def few {α} (n : Nat) (g : G α) : G (List α) := do (List.range (← upto n)).mapM fun _ => g

/-- `list`, `arr` and `opt`: of `Nat`s; the last three are declared in `start`. -/
inductive T where | nat | int | u (w : Nat) | bool | chr | str | chars | list | arr | opt | record | plain | shape deriving BEq, Inhabited
def T.go : T → String
  | .nat => "rt.Nat" | .int => "rt.Int" | .u w => s!"uint{w}" | .bool => "bool" | .chr => "rune" | .str => "string" | .chars => "rt.Chars"
  | .list => "*rt.List[rt.Nat]" | .arr => "[]rt.Nat" | .opt => "*rt.Nat" | .record => "Rec" | .plain => "Plain" | .shape => "Shape"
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

structure Ctx where
  vars : List (String × T)
  /-- the loops that can be called: the type of what each gathers and gives -/
  loops : List (String × T) := []
def Ctx.add (c : Ctx) (x : String) (t : T) : Ctx := { c with vars := (x, t) :: c.vars.filter (·.1 != x) }
def var (c : Ctx) (t : T) : G String := do pick ((c.vars.filter (·.2 == t)).map (·.1))

/-- An expression of type `t`. (`rt.Same`: Go works out what is constant, and refuses one that doesn't fit.) `bare`: with nothing
around it that keeps an operator out. -/
partial def expr (c : Ctx) (d : Nat) (t : T) (bare : Bool := false) : G String := do
  let e (t : T) := expr c (d - 1) t
  let a (t : T) := expr c (d - 1) t true
  let here := (c.vars.filter (·.2 == t)).map (·.1)
  let par (s : String) := if bare then s else s!"({s})"
  let lit : G String := match t with
    | .nat => do if (← upto 3) == 0 then return s!"rt.NatFromString(\"{← pick nats}\")" else return s!"rt.NatOf({← pick small})"
    | .int => do if (← upto 4) == 0 then return s!"rt.IntFromString(\"-{← pick nats}\")" else return s!"rt.IntOf({← pick ["-3", "-1", "0", "2", "7"]})"
    | .u w => do return s!"rt.Same(uint{w}({(← pick (small ++ nats)) % 2 ^ w}))"
    | .bool => pick ["true", "false"]
    | .chr => pick ["'a'", "'b'", "'\\''", "'\\\\'", "rune(10)", "rune(233)", "rune(65535)", "rune(128512)"]
    | .str => return quote (← pick strs)
    | .chars => pick ["rt.Chars{}", "rt.CharsOf('a')", "rt.CharsOf('b', rune(233), 'c')"]
    | .list => return s!"rt.Cons({← expr c 0 .nat true}, nil)" | .arr => pure "[]rt.Nat{}"
    | .opt => return s!"rt.Some({← expr c 0 .nat true})"
    | .record => return s!"Rec\{A: {← expr c 0 .nat true}, S: {← expr c 0 .str true}}"
    | .plain => pick plains
    | .shape => pure "Dot{}"
  -- (a structure's braces would be a block's, where one follows)
  let boxed (s : String) := if [T.record, .shape, .arr, .chars].contains t then s!"({s})" else s
  if d == 0 || (← upto 6) == 0 then
    if (← upto 4) != 0 && !here.isEmpty then return ← pick here else return boxed (← lit)
  if (← upto 10) == 0 then if let some (f, _) := c.loops.find? (·.2 == t) then
    return s!"{f}({← a .list}, {← a t}, f, g)"
  let arith (t : T) : G String := return s!"{← e t}.{← pick ["Add", "Add", "Sub", "Mul", "Div", "Mod"]}({← a t})"
  match t with
  | .nat => match ← upto 15 with
    | 0 => return s!"rt.NatOf({← a (.u 64)})"
    | 1 => return s!"rt.NatOf(uint64({← a (← pick [T.u 8, .u 32, .chr])}))"
    | 2 => return s!"{← e .int}.ToNat()"
    | 3 => return s!"rt.Len({← a .arr})"
    | 4 => return s!"{← var c .arr}[{← e .nat}.Int()]"
    | 5 => return s!"{← var c .arr}[{← upto 3}]"
    | 6 => return s!"{← var c .list}.Head"
    | 7 => return s!"{← var c .list}.Tail.Head"
    | 8 => return s!"{← e .record}.A"
    | 9 => return s!"f({← a .nat})"
    | 10 => return s!"(*{← var c .opt})"
    | 11 => return s!"{← var c .shape}.{← pick ["(Circle).R", "(Box).W", "(Box).H"]}"
    | _ => arith t
  | .int => match ← upto 6 with
    | 0 => return s!"{← e .nat}.ToInt()"
    | _ => arith t
  | .u w => match ← upto 9 with
    | 0 => return s!"uint{w}({← a (.u (← pick [8, 32, 64]))})"
    | 1 => return s!"uint{w}({← var c .chr})"
    | 2 => do let x ← e .nat; return if w == 64 then s!"{x}.Low64()" else s!"uint{w}({x}.Low64())"
    | 3 => return par s!"{← e t} >> {← upto 70}"
    | 4 => return par s!"{← e t} >> ({← e t} & {w - 1})"
    -- operators group as they do where nothing says otherwise
    | _ => return par s!"{← expr c (d - 1) t (← upto 2 <&> (· == 0))} {← pick ["+", "+", "-", "*", "^", "&"]} {← e t}"
  | .bool => match ← upto 16 with
    | 0 => return s!"!{← e t}"
    | 1 | 2 | 3 => return par s!"{← expr c (d - 1) t (← upto 2 <&> (· == 0))} {← pick ["&&", "||"]} {← e t}"
    | 4 => return s!"rt.StrLt({← a .str}, {← a .str})"
    | 5 => return s!"{← e .chars}.IsEmpty()"
    | 6 => return par s!"{← var c (← pick [T.list, .opt])} {← pick ["==", "!="]} nil"
    | 7 => return s!"rt.Is[{← pick ["Dot", "Circle", "Box"]}]({← a .shape})"
    | 8 => return s!"g({← a .nat}, {← a .nat})"
    | 9 | 10 => let s ← pick [T.str, .plain, .bool, .nat, .int]; return par s!"{← e s} {← pick ["==", "!="]} {← e s}"
    | 11 | 12 => let s ← pick [T.nat, .int]; return s!"{← e s}.{← pick ["Lt", "Le"]}({← a s})"
    | _ => do
      let s ← pick [T.u 8, .u 32, .u 64, .chr]
      let o ← pick ["<", "<=", ">", ">=", "==", "!="]
      match ← upto 3 with
      | 0 => return par s!"{← var c s} {o} {← pick small}"
      | 1 => return par s!"uint64({← var c .chr}) {o} uint64({← a (.u 32)})"
      | _ => return par s!"{← e s} {o} {← e s}"
  | .chr => match ← upto 3 with
    | 0 => return s!"rt.CharOfNat({← a .nat})"
    | 1 => return s!"{← e .chars}.Head()"
    | _ => lit
  | .str => match ← upto 5 with
    | 0 => return s!"{← e .nat}.String()"
    | 1 | 2 => return s!"rt.StrOfChars({← a .chars})"
    | 3 => return s!"{← e .record}.S"
    | _ => return par s!"{← e t} + {← e t}"
  | .chars => match ← upto 10 with
    | 0 => return s!"rt.StrChars({← a .str})"
    | 1 | 2 => return s!"rt.ReverseChars({← a t})"
    | 3 => return s!"rt.ReverseCharsOnto({← a t}, {← a t})"
    | 4 | 5 => return s!"{← e t}.Tail()"
    | 6 => return s!"rt.CharsOf(rt.SliceOfChars({← a t})...)"
    | _ => return s!"rt.ConsChar({← a .chr}, {← a t})"
  | .list => match ← upto 7 with
    | 0 => return s!"rt.Reverse({← a t})"
    | 1 => return s!"rt.ReverseOnto({← a t}, {← a t})"
    | 2 => return s!"rt.ToList({← a .arr})"
    | 3 => return s!"{← var c t}.Tail"
    | _ => return s!"rt.Cons({← a .nat}, {← a t})"
  | .arr => match ← upto 7 with
    | 0 => return s!"rt.SetAt({← a t}, {← a .nat}, {← a .nat})"
    | 1 => return s!"rt.Append({← a t}, {← a t})"
    | 2 | 3 => return s!"rt.Slice({← a t}, {← a .nat}, {← a .nat})"
    | 4 => return s!"rt.OfList({← a .list})"
    | _ => return s!"rt.Push({← a t}, {← a .nat})"
  | .opt => return s!"rt.Some({← a .nat})"
  | .record => if (← upto 2) == 0 then return s!"(Rec\{A: {← a .nat}, S: {← a .str}})" else return s!"(Rec\{S: {← a .str}, A: {← a .nat}})"
  | .plain => lit
  | .shape => match ← upto 2 with
    | 0 => return s!"(Circle\{R: {← a .nat}})"
    | _ => return s!"(Box\{W: {← a .nat}, H: {← a .nat}})"

def inner (ls : List String) : List String := ls.map ("\t" ++ ·)
/-- (Go refuses a variable that nothing uses.) -/
def new (x : String) (t : T) (e : String) : List String := [s!"var {x} {t.go} = {e}", s!"_ = {x}"]
/-- Something new for a variable, or for a field. -/
def change (c : Ctx) : G String := do
  if (← upto 3) == 0 then
    let r ← var c .record
    if (← upto 2) == 0 then return s!"{r}.A = {← expr c 2 .nat true}" else return s!"{r}.S = {← expr c 2 .str true}"
  let (y, s) ← pick (c.vars.filter (·.1 != "l"))
  if s == .opt && (← upto 3) == 0 then return s!"{y} = nil" else return s!"{y} = {← expr c 2 s true}"
/-- Two values made of one that may have room to grow, and all three seen: what is done to one mustn't show in another. -/
def shared (c : Ctx) (t : T) : G (List String) := do
  let n := expr c 1 .nat true
  let ch := expr c 1 .chr true
  if t == .arr then
    let one := return s!"rt.Push([]rt.Nat\{}, {← n})"
    let grow := do pick [s!"rt.Append(z, {← one})", s!"rt.Append(z, {← one})", s!"rt.Append(z, {← expr c 1 t true})", s!"rt.Append(z, rt.Push(xs, {← n}))", s!"rt.Push(z, {← n})", s!"rt.SetAt(z, rt.NatOf(0), {← n})"]
    -- (the first: Go's `append` makes room for more than it needs)
    let z ← pick [s!"rt.Append(rt.Append(xs, xs), {← one})", s!"rt.Append({← expr c 1 t true}, rt.Push(xs, {← n}))", s!"rt.Slice(xs, rt.NatOf({← upto 2}), rt.NatOf({← upto 4}))", s!"rt.OfList(rt.Cons({← n}, l0))"]
    return [s!"z := {z}", s!"z1 := {← grow}", s!"z2 := {← grow}", "return rt.Append(rt.Append(z1, z2), rt.Append(z, xs))"]
  let grow := do pick [s!"rt.ConsChar({← ch}, z)", s!"rt.ConsChar({← ch}, rt.ConsChar({← ch}, z))", s!"rt.ConsChar({← ch}, z.Tail())", s!"rt.ReverseCharsOnto({← var c .chars}, z)"]
  -- (the longest that a room of 32 bytes may get, and beyond: a character of four bytes at each place there)
  if (← upto 4) == 0 then
    return [s!"z := rt.CharsOf({", ".intercalate (List.replicate (1 + (← upto 8)) "'a'")})"] ++
      (List.range 9).map (fun _ => "z = rt.ConsChar(rune(128512), rt.ConsChar('a', z))") ++ [if t == .str then "return rt.StrOfChars(z)" else "return z"]
  let all := "rt.ReverseCharsOnto(z1, rt.ReverseCharsOnto(z2, z))"
  return [s!"z := rt.ConsChar({← ch}, rt.ConsChar({← ch}, {← expr c 1 .chars true}))", s!"z1 := {← grow}", s!"z2 := {← grow}",
    s!"return {if t == .str then s!"rt.StrOfChars({all})" else all}"]
/-- Lines that return a `t`. -/
partial def body (c : Ctx) (d : Nat) (t : T) : G (List String) := do
  if [T.arr, .chars, .str].contains t && (← upto 3) == 0 then return ← shared c t
  let more (c : Ctx) := body c (d - 1) t
  if d == 0 then return [s!"return {← if t == .opt && (← upto 3) == 0 then pure "nil" else expr c 2 t true}"]
  let x := s!"x{d}"
  let y := s!"y{d}"
  match ← upto 15 with
  | 0 | 1 => do
    let s ← pick types
    return new x s (← if s == .opt && (← upto 3) == 0 then pure "nil" else expr c 2 s true) ++ (← more (c.add x s))
  -- a copy, and then something new for one of the two
  | 2 | 3 => do
    let r ← var c .record
    let c := c.add x .record
    return [s!"{x} := {r}", s!"_ = {x}", s!"{← pick [x, r]}.A = {← expr c 2 .nat true}"] ++ (← more c)
  | 4 | 5 => return (← change c) :: (← more c)
  -- a block that goes on after it: what it declares is its own, and what it sets is not
  | 6 => do
    let (z, s) ← pick (c.vars.filter fun (z, _) => z != "l" && z != "f" && z != "g")
    let b := new z s (← if s == .opt then pure "nil" else expr c 2 s true) ++ [← change c, ← change c]
    return "{" :: inner b ++ "}" :: (← more c)
  | 7 => return s!"if {← expr c 2 .bool true} \{" :: inner [← change c, ← change c] ++ "} else {" :: inner [← change c] ++ "}" :: (← more c)
  | 8 => return s!"if {← var c .opt} != nil \{" :: inner (← more c) ++ "}" :: (← more c)
  | 9 => return s!"if {← expr c 2 .bool true} \{" :: inner (← more c) ++ "} else {" :: inner (← more c) ++ ["}"]
  | 10 => return s!"if {← expr c 2 .bool true} \{" :: inner (← more c) ++ s!"} else if {← expr c 2 .bool true} \{" :: inner (← more c) ++ "}" :: (← more c)
  | 11 => return s!"if {y}, ok := {← var c .shape}.(Circle); ok \{" :: inner (new x .nat s!"{y}.R" ++ (← more (c.add x .nat))) ++ "}" :: (← more c)
  | 12 =>
    return s!"switch {y} := {← var c .shape}.(type) \{" :: "case Circle:" :: inner (new x .nat s!"{y}.R" ++ (← more (c.add x .nat))) ++
      "case Box:" :: inner (new x .nat s!"{y}.W.Sub({y}.H)" ++ (← more (c.add x .nat))) ++ "default:" :: inner (← more c) ++ ["}"]
  | 13 =>
    return s!"switch {← var c .shape}.(type) \{" :: "case Dot, Box:" :: inner [← change c] ++ "default:" :: inner [← change c] ++ "}" :: (← more c)
  | _ =>
    return s!"switch {← expr c 1 .plain} \{" :: s!"case Red{← pick ["", ", Blue"]}:" :: inner (← more c) ++ "default:" :: inner (← more c) ++ ["}"]

def params : List (String × T) := [("a", .nat), ("b", .nat), ("i", .int), ("u", .u 8), ("v", .u 32), ("w", .u 64), ("q", .bool), ("c", .chr), ("s", .str), ("cs", .chars), ("l0", .list),
  ("xs", .arr), ("o", .opt), ("r", .record), ("p", .plain), ("h", .shape)]
/-- Functions of the host: of one number, and of two. -/
def host : Nat → List Val → Option Val
  | 0, [.nat n] => some (.nat (n * n + 1)) | 1, [.nat n] => some (.nat (n / 2))
  | 2, [.nat n, .nat m] => some (.bool (n < m)) | 3, [.nat n, .nat m] => some (.bool ((n + m) % 2 == 0)) | _, _ => none
def callbacks : String := "f func(rt.Nat) rt.Nat, g func(rt.Nat, rt.Nat) bool"

/-- A loop over a list, that gathers a `t`. -/
def loopFn (name : String) (t : T) : G String := do
  -- (each variable that an expression may need, of some value)
  let c : Ctx := { vars := ("l", .list) :: ("acc", t) :: params }
  let lets ← params.mapM fun (x, t) => return new x t (← fixed t)
  let skip ← if (← upto 2) == 0 then pure (s!"if {← expr c 2 .bool true} \{" :: inner ["l = l.Tail", "continue"] ++ ["}"]) else pure []
  let b := "if l == nil {" :: inner [s!"return {← expr { vars := [("acc", t)] } 0 t true}"] ++ "}" :: lets.flatten ++ "a = l.Head" :: skip ++
    [s!"acc = {← expr c 2 t true}", "l = l.Tail"]
  return "\n".intercalate (s!"func {name}(l *rt.List[rt.Nat], acc {t.go}, {callbacks}) {t.go} \{" :: inner ("for {" :: inner b ++ ["}"]) ++ ["}"])
where fixed (t : T) : G String := match t with
  | .opt => pure "rt.Some(rt.NatOf(2))" | .list => pure "l" | .arr => pure "rt.OfList(l)"
  | t => expr { vars := [] } 0 t true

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
func isnt(fault, want string, f func() any) {
	got := func() (s string) {
		defer func() {
			if e := recover(); e != nil {
				s = "a panic"
			}
		}()
		return shown(f())
	}()
	if got == want {
		wrong++
		fmt.Fprintf(os.Stderr, "the model can have this wrong, and no program shows it: %s\n", fault)
	}
}

func square(n rt.Nat) rt.Nat      { return n.Mul(n).Add(rt.NatOf(1)) }
func half(n rt.Nat) rt.Nat        { return n.Div(rt.NatOf(2)) }
func less(n, m rt.Nat) bool       { return n.Lt(m) }
func even(n, m rt.Nat) bool       { return n.Add(m).Mod(rt.NatOf(2)) == rt.NatOf(0) }
"#
def hostText : List String := ["square", "half", "less", "even"]

/-- Functions that take the branches of the model that the random ones don't: what each gives, and its body. -/
def chosen : List (T × List String) := [
  (.nat, ["x := uint16(3)", "y := uint16(v)", "return rt.NatOf(uint64((x*y ^ uint16(a.Low64())) + uint16(u)))"]),
  (.str, ["return rt.Same(rt.HostStr(s)) + rt.Same(s)"]),
  (.chr, ["if q {", "\treturn rt.HostChar(c)", "}", "return rt.Same(c)"]),
  (.chars, ["return rt.Same(cs)"]),
  (.bool, ["return rt.IsStr(s) == rt.IsChar(c)"]),
  (.arr, ["return rt.Same(xs)"]),
  (.list, ["return rt.Same(l0)"]),
  (.record, ["return rt.Same(r)"]),
  (.arr, ["xss := rt.Push(rt.Push([][]rt.Nat{}, xs), rt.OfList(l0))", "if q {", "\treturn xss[0]", "}", "return xss[1]"]),
  (.nat, ["t := rt.PairOf(a, s)", "if t.B == \"a\" {", "\treturn b", "}", "return t.A"]),
  (.str, ["x := &Rec{A: a, S: s}", "return x.S + x.A.String()"]),
  (.nat, ["var x rt.Nat", "if q {", "\tx = a", "} else {", "\tx = b", "}", "return x"]),
  -- what doesn't fit, and two that are the same
  (.u 8, ["x := u ^ 16", "return x * x * 3"]), (.u 64, ["x := w ^ 4294967311", "return x * x * x"]),
  (.nat, ["x := uint16(v) ^ 511", "return rt.NatOf(uint64(x * x * x))"]),
  -- (of these the model says nothing)
  (.nat, ["return rt.Nat{}"]), (.int, ["return rt.Int{}"]),
  (.u 8, ["x := uint8(3)", "y := uint8(200)", "return x - y"]),
  (.u 64, ["x := uint64(18446744073709551000)", "return x + x + x - w"]), (.u 8, ["x := uint8(200)", "return x + x + x"]),
  (.bool, ["x := c", "y := c", "return x < y || !(x <= y)"]),
  (.bool, ["x := u", "y := w", "return u < x || w > y || !(v <= v) || !(w >= y)"]),
  -- a value that nothing uses, and a mention of a variable that has none yet
  (.nat, ["_ = a.Add(b)", "var x rt.Nat", "_ = x", "if q {", "\tx = a", "} else {", "\tx = b", "}", "return x"]),
  (.bool, ["x := &rt.Map[rt.Nat, rt.Nat]{Size: rt.NatOf(1), Key: a, Val: b, Left: nil, Right: nil}",
    "y := &rt.Map[rt.Nat, rt.Nat]{Size: rt.NatOf(70), Key: b, Val: b, Left: x, Right: nil}", "return y.Asked(isFew) && x.Asked(isFew) && y.Asked(isFew)"])]
/-- One that `Asked` asks. -/
def isFew : String := "func isFew(v *rt.Map[rt.Nat, rt.Nat]) bool {\n\treturn v == nil || v.Key.Lt(rt.NatOf(1000)) && v.Left.Asked(isFew) && v.Right.Asked(isFew)\n}"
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
    ("make: t = \"rt.List\" ∨ t = \"rt.Pair\", ∧", "gen writes no `rt.List{}`: its `nil` is the empty list")]
/-- The branches of the model that nothing can take, and why. -/
def never : List (String × String) := [("set: []", "`stmt` gives a value only to a variable, or a field, that there is")]

def main (args : List String) : IO UInt32 := do
  let n := (args.head?.bind String.toNat?).getD Small.Cover.programs
  let mut g := mkStdGen ((args[1]?.bind String.toNat?).getD 1)
  let mut known := 0
  let mut taken : Std.HashSet Nat := {}
  let mut calls : Array String := #[]
  let mut asked : Array (Small.Cover.Call Val) := #[]
  let mut texts : Array String := #[]
  IO.println start
  IO.println isFew
  let few ← match Read.readFn isFew with | .ok f => pure f | .error e => throw (.userError s!"not read: {e}\n{isFew}")
  let head (i : Nat) (t : T) := s!"func f{i}({", ".intercalate (params.map fun (x, t) => s!"{x} {t.go}")}, {callbacks}) {t.go} \{"
  for i in List.range (n + chosen.length) do
    let make : G (List String × List (List (Val × String) × List Nat)) := do
      if let some (t, b) := chosen[i - n]? then if n ≤ i then
        return (["\n".intercalate (head i t :: inner b ++ ["}"])], ← (List.range 12).mapM fun _ => return (← params.mapM (value ·.2), [0, 2]))
      let t ← pick types; let s ← pick types
      let loops ← [t, s].zipIdx.mapM fun (t, k) => return (s!"l{i}_{k}", ← loopFn s!"l{i}_{k}" t, t)
      let b ← body { vars := params, loops := loops.map fun (n, _, t) => (n, t) } 4 t
      return (loops.map (·.2.1) ++ ["\n".intercalate (head i t :: inner b ++ ["}"])], ← (List.range 5).mapM fun _ => return (← params.mapM (value ·.2), [← upto 2, 2 + (← upto 2)]))
    let ((fnTexts, argss), g') := make.run g
    g := g'
    let mut fns := [few]
    for t in fnTexts do
      match Read.readFn t with
      | .ok f => fns := fns ++ [f]
      | .error e => IO.eprintln s!"not read: {e}\n{t}"; return 1
      IO.println t
    for (vs, ks) in argss do
      let all := fns
      let again := fun _ => Covered.call (R := Leanto.Backend.Go.Covered.model) 400 ⟨all, host⟩ s!"f{i}" (vs.map (·.1) ++ ks.map .fn)
      asked := asked.push ⟨s!"f{i}", call (R := Leanto.Backend.Go.Model.model) 400 ⟨fns, host⟩ s!"f{i}" (vs.map (·.1) ++ ks.map .fn), again⟩
      texts := texts.push s!"f{i}({", ".intercalate (vs.map (·.2) ++ ks.map (hostText[·]!))})"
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
    let fates ← Small.Cover.fates Covered.faults asked
    let wrong := Small.Cover.unnoticed "Leanto/Backend/Go/GoModel.lean" fates blind
    for w in wrong do IO.eprintln w
    unless wrong.isEmpty do return 1
    told := s!"; {Small.Cover.count fates}"
    asks := fates.filterMap fun (f, x) => match x with
      | .more k v => (shown v).map fun v => s!"\tisnt({quote f.name}, {quote v}, func() any \{ return {texts[k]!} })"
      | _ => none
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
