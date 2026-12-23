import Leanto.Backend.Go.GoReal
/-!
# The model of the files in rt/, against Go

Programs made at random call the functions that leanto reads from rt/*.go, each on what earlier calls returned, so that lists share memory
as they would. At the end the program that this writes compares every value that it has with what the model says of it, the old ones too:
it fails if Go gives anything else, or if a call changed a list that it was given.
-/
open Leanto.Backend.Go Leanto.Backend.Go.Rt
open Model (Val)

abbrev Rand := StateM StdGen
def upto (n : Nat) : Rand Nat := do let (k, g) := randNat (← get) 0 (n - 1); set g; return k
def pick {α} [Inhabited α] (xs : List α) : Rand α := return xs[← upto xs.length]!

instance : Inhabited T := ⟨.nat⟩
/-- The type, as Go writes it. -/
def goType : T → String
  | .nat => "rt.Nat" | .int => "rt.Int" | .u64 | .num64 => "uint64" | .int64 => "int64" | .str => "string" | .bool => "bool" | .index => "int" | .rune => "rune"
  | .chars => "rt.Chars" | .any => "string" | .list => "*rt.List[string]" | .slice => "[]string" | .runes => "[]rune" | .ptr => "*string" | .pair => "rt.Pair[string, string]"
def quote (s : String) : String := "\"" ++ String.join (s.toList.map fun c =>
  if c == '"' || c == '\\' then s!"\\{c}" else if 32 ≤ c.toNat && c.toNat < 127 then toString c else "\\U" ++ String.ofList (List.leftpad 8 '0' (Nat.toDigits 16 c.toNat))) ++ "\""

def host (_ : Nat) (_ : List V) : Option V := none
/-- One answer of what isn't told: how much more room Go makes, and whether another goroutine was first. -/
def mod (more : Nat) (alone : Bool) : Mod := rtMod host (fun _ => more) alone
/-- What `show` of the Go program writes of `w`. -/
partial def shown (H : Heap) : T → V → Option String
  | .nat, .o _ [(_, .i _ s), (_, .s [])] | .int, .o _ [(_, .i _ s), (_, .s [])] => some s!"{s}"
  | .nat, .o _ [_, (_, .w m)] => some s!"{m}"
  | .int, .o _ [(_, .i _ s), (_, .w m)] => some (if s < 0 then s!"-{m}" else s!"{m}")
  | .str, .s cs => some (quote (String.ofList cs))
  | .any, .any (.str s) => some (quote s)
  | .bool, .b b => some s!"{b}"
  | .chars, w => match call 5000 (mod 0 true) H "StrOfChars" [w] with | some ([.s cs], _) => some (quote (String.ofList cs)) | _ => none
  | .list, .nil => some "."
  | .list, .p a => match H[a]? with | some (.o _ [(_, x), (_, t)]) => return s!"{← shown H .any x} {← shown H .list t}" | _ => none
  | .slice, .sl a n _ => return " ".intercalate (← ((H.drop a).take n).mapM (shown H .any))
  | .runes, .sl a n _ => return " ".intercalate (← ((H.drop a).take n).mapM (shown H .rune))
  | .ptr, .p a => do shown H .any (← H[a]?)
  | .pair, .o _ [(_, a), (_, b)] => return s!"{← shown H .any a} {← shown H .any b}"
  | _, .i _ n => some s!"{n}"
  | _, _ => none

structure Var where
  ty : T
  val : V
  /-- as Go writes it -/
  code : String
instance : Inhabited Var := ⟨⟨.nat, .nil, ""⟩⟩
def nats : List Nat := [0, 1, 2, 3, 7, 97, 0xd7ff, 0xd800, 0xe000, 0x10ffff, 0x110000, 2 ^ 32 + 1, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64 - 1, 2 ^ 64, 10 ^ 40 + 7]
def codes : List Nat := [97, 98, 0x7f, 0x80, 0xe9, 0x7ff, 0x800, 0xffff, 0x10000, 0x1f600]
def texts : List String := ["", "a", "b", "é", "a😀b", "xyz", "0", "18446744073709551616", "-9223372036854775809", "\"\\\n", String.ofList (.replicate 63 'q'), String.ofList (.replicate 40 'é')]
/-- What a program starts with. -/
def first : Rand (Heap × List Var) := do
  let mut H : Heap := [xcell .ext (-1) 0 .nil .nil true]
  let mut vars : List Var := []
  for _ in List.range 3 do
    let n ← pick nats; let i ← pick nats; let sg ← upto 2; let u ← pick nats; let i' ← pick nats
    let z : Int := if sg == 0 then i else -i
    let j : Int := ((i' : Int) + 2 ^ 63) % 2 ^ 64 - 2 ^ 63
    let c ← pick codes; let s ← pick texts; let x ← pick texts
    let xs ← (List.range (← upto 5)).mapM fun _ => pick texts
    let cs ← (List.range (← upto 5)).mapM fun _ => pick codes
    -- (what the runtime makes of a number's digits, for they are the same both ways)
    let some ([a], H1) := call 5000 (mod 0 true) H "NatFromString" [.s (toString n).toList] | continue
    let some ([b], H2) := call 5000 (mod 0 true) H1 "IntFromString" [.s (toString z).toList] | continue
    H := H2
    let xa := H.length; H := H ++ xs.map fun s => .any (.str s)
    let ca := H.length; H := H ++ cs.map fun c => .i "rune" c
    vars := [⟨.nat, a, s!"rt.NatFromString(\"{n}\")"⟩, ⟨.int, b, s!"rt.IntFromString(\"{z}\")"⟩, ⟨.u64, .i "uint64" (u % 2 ^ 64 : Nat), s!"uint64({u % 2 ^ 64})"⟩, ⟨.int64, .i "int64" j, s!"int64({j})"⟩,
      ⟨.rune, .i "rune" c, s!"rune({c})"⟩, ⟨.str, .s s.toList, quote s⟩, ⟨.any, .any (.str x), quote x⟩, ⟨.chars, .o "Chars" [("s", .s []), ("x", .nil)], "rt.Chars{}"⟩, ⟨.list, .nil, "(*rt.List[string])(nil)"⟩,
      ⟨.slice, .sl xa xs.length xs.length, s!"[]string\{{", ".intercalate (xs.map quote)}}"⟩, ⟨.runes, .sl ca cs.length cs.length, s!"[]rune\{{", ".intercalate (cs.map toString)}}"⟩] ++ vars
  return (H, vars.reverse)

/-- The functions that generated code calls, and those that lists of characters are made with, more often. -/
def toCall : List (String × List T × T) := ("NatOf", [.u64], .nat) :: Real.table ++
  (Real.table.filter fun f => ["ConsChar", "Chars.Tail", "ReverseChars", "ReverseCharsOnto", "StrChars"].contains f.1).flatMap fun f => List.replicate 8 f
/-- `f(v1, …)`, of the variables. -/
def callOf (f : String) (xs : List Nat) : String :=
  let vs := xs.map fun i => s!"v{i}"
  match f.splitOn "." with
  | [_, m] => s!"{vs.headD ""}.{m}({", ".intercalate (vs.drop 1)})"
  | _ => s!"rt.{f}({", ".intercalate vs}{if f == "CharsOf" then "..." else ""})"
/-- A program of `n` calls: the variables, and how often each function was called. -/
def program (n : Nat) : Rand (Heap × List Var × List String) := do
  let (H0, vars0) ← first
  let mut H := H0
  let mut vars := vars0.toArray
  let mut called : List String := []
  for _ in List.range n do
    let (f, ts, t) ← pick toCall
    let mut xs : List Nat := []
    for t in ts do
      -- (a late one is as likely as all that were there at first)
      let is := (List.range vars.size).filter fun i => goType vars[i]!.ty == goType t && (vars[i]!.ty matches .any) == (t matches .any)
      let late := is.drop (is.length - 3)
      xs := xs ++ [← pick (if (← upto 2) == 0 then late else is)]
    let M := mod (← upto 4) ((← upto 8) != 0)
    if let some ([w], H') := call 5000 M H f (xs.map fun i => vars[i]!.val) then
      H := H'; vars := vars.push ⟨t, w, callOf f xs⟩; called := f :: called
  return (H, vars.toList, called)

def start := "package main

import (
	\"fmt\"
	\"os\"
	\"strings\"

	\"leanto/rt\"
)

var wrong = 0

func quote(s string) string {
	var b strings.Builder
	b.WriteByte('\"')
	for _, c := range s {
		if c == '\"' || c == '\\\\' {
			b.WriteByte('\\\\')
			b.WriteRune(c)
		} else if 32 <= c && c < 127 {
			b.WriteRune(c)
		} else {
			fmt.Fprintf(&b, \"\\\\U%08x\", c)
		}
	}
	b.WriteByte('\"')
	return b.String()
}

func show(v any) string {
	switch v := v.(type) {
	case rt.Nat:
		return v.String()
	case rt.Int:
		return v.String()
	case string:
		return quote(v)
	case rt.Chars:
		return quote(rt.StrOfChars(v))
	case *rt.List[string]:
		s := \"\"
		for ; v != nil; v = v.Tail {
			s += quote(v.Head) + \" \"
		}
		return s + \".\"
	case []string:
		s := []string{}
		for _, x := range v {
			s = append(s, quote(x))
		}
		return strings.Join(s, \" \")
	case []rune:
		s := []string{}
		for _, x := range v {
			s = append(s, fmt.Sprint(x))
		}
		return strings.Join(s, \" \")
	case *string:
		return quote(*v)
	case rt.Pair[string, string]:
		return quote(v.A) + \" \" + quote(v.B)
	}
	return fmt.Sprint(v)
}

func is(program, i int, v any, want string) {
	if got := show(v); got != want {
		wrong++
		if wrong < 20 {
			fmt.Fprintf(os.Stderr, \"program %d, v%d: %s, not %s\\n\", program, i, got, want)
		}
	}
}
"
def main (as : List String) : IO UInt32 := do
  let programs := (as[0]?.bind String.toNat?).getD 60
  let steps := (as[1]?.bind String.toNat?).getD 80
  let mut g := mkStdGen 1
  let mut out := start
  let mut all : List String := []
  for p in List.range programs do
    let ((H, vars, called), g') := (program steps).run g
    g := g'
    all := called ++ all
    out := out ++ s!"\nfunc p{p}() \{\n"
    for (v, i) in vars.zipIdx do out := out ++ s!"\tvar v{i} {goType v.ty} = {v.code}\n"
    for (v, i) in vars.zipIdx do
      let some s := shown H v.ty v.val | IO.eprintln s!"program {p}: v{i} isn't of its type, {v.code}"; return 1
      out := out ++ s!"\tis({p}, {i}, v{i}, {quote s})\n"
    out := out ++ "}\n"
  for (f, _, _) in toCall do if all.count f < 5 then IO.eprintln s!"{f} is called too seldom: {all.count f}"; return 1
  let calls := String.join ((List.range programs).map fun p => s!"\tp{p}()\n")
  IO.println (out ++ s!"\nfunc main() \{\n{calls}\tif wrong > 0 \{\n\t\tfmt.Fprintln(os.Stderr, wrong, \"wrong\")\n\t\tos.Exit(1)\n\t}\n\tfmt.Println(\"rt/*.go give what the model says of their text: {all.length} calls of {Real.table.length + 1} functions\")\n}")
  return 0
