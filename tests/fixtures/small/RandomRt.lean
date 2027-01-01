import Leanto.Backend.Python.PyRt
/-!
# The model of rt.py, against Python

`lean --run RandomRt.lean <n>` calls each function that leanto reads from rt.py on values made at random, and writes a program that fails
if Python gives anything but what the model says. It fails itself if a function of rt.py isn't read, but for those named here, or has no answer.
-/
open Leanto.Backend.Python Leanto.Backend.Python.Rt Leanto.Backend.Dyn
open Leanto.Backend.Dyn.Rt (startsOf)

abbrev G := StateM StdGen
def upto (n : Nat) : G Nat := do let (k, g) := randNat (← get) 0 (n - 1); set g; return k
def pick {α} [Inhabited α] (xs : List α) : G α := return xs[← upto xs.length]!
def few {α} (n : Nat) (g : G α) : G (List α) := do (List.range (← upto n)).mapM fun _ => g

inductive T where | nat | int | code | chr | str | list | chrs | tup | any | cls | fn deriving BEq, Inhabited
def nats : List Nat := [0, 1, 2, 3, 7, 10, 255, 0xd7ff, 0xd800, 0xdfff, 0xe000, 0x10ffff, 0x110000, 2 ^ 64, 10 ^ 4299, 10 ^ 4300 - 1, 10 ^ 4300, 10 ^ 9001 + 7]
partial def value : T → G Val
  | .nat => do return .int (← pick nats)
  | .int => do let n ← pick nats; return .int (if (← upto 2) == 0 then n else -n)
  | .code => do return .int (← pick [0, 97, 0xd7ff, 0xe000, 0x10ffff])
  | .chr => do return .str (← pick ["a", "é", "😀"])
  | .str => do return .str (← pick ["", "a", "é", "a😀b", "\x7f", "\n\"\\", "0"])
  | .list => do return Model.ofItems (← few 5 (value .any))
  | .chrs => do return Model.ofItems (← few 5 (value .code))
  | .tup => do match ← upto 3 with | 0 => return .tup (← few 5 (value .nat)) | 1 => return .tup (← few 5 (value .int)) | _ => return .tup (← few 5 (value .any))
  | .any => do match ← upto 7 with | 0 => return .bool ((← upto 2) == 0) | 1 => return .nil | 2 => value .str | 3 => value .tup | 4 => value .list | _ => value .int
  | .cls => do return .str (← pick ["int", "bool", "str", "tuple"])
  | .fn => do return .fn (← upto 2)

def host (k : Nat) (vs : List Val) : Option Val := match k, vs with
  | 0, [v] => some (.bool (v matches .int _)) | 1, [v] => some (.bool (v matches .nil)) | _, _ => none
def args : List (String × List T) := [("nat_sub", [.nat, .nat]), ("nat_div", [.nat, .nat]), ("nat_mod", [.nat, .nat]), ("int_div", [.int, .int]), ("int_mod", [.int, .int]),
  ("int_to_nat", [.int]), ("nat_repr", [.nat]), ("chars", [.str]), ("string", [.chrs]), ("char_of_nat", [.nat]), ("arr_set", [.tup, .code, .any]), ("push", [.tup, .any]),
  ("array", [.list]), ("list_of", [.tup]), ("reverse", [.list]), ("reverse_onto", [.list, .list]), ("untyped", [.any]), ("bad_str", [.any]), ("bad_char", [.int]), ("bad_char", [.any]),
  ("bad_nats", [.tup]), ("bad_nats", [.any]), ("bad_types", [.any, .cls]), ("bad_types", [.tup, .cls]), ("bad_array", [.any, .fn]), ("bad_array", [.tup, .fn]), ("bad_list", [.any, .fn]), ("bad_list", [.list, .fn]),
  ("list_of_map", [.tup, .fn]), ("tuple_of_list_map", [.list, .fn]), ("host_result", [.any, .fn, .str])]
/-- What raises, changes a class, or remembers something (tests/genout/held-maps.sh), and is said nothing of. -/
def notRead : List String := ["record", "refused", "from_host", "bad_map"]

def quote (s : String) := "\"" ++ String.join (s.toList.map fun c => if c == '"' || c == '\\' then s!"\\{c}" else if c.toNat < 32 then s!"\\{String.ofList ((Nat.toDigits 8 (512 + c.toNat)).drop 1)}" else c.toString) ++ "\""
/-- Python that gives a value; `cls`: a string is a class's name. -/
partial def shown (cls : Bool := false) : Val → Option String
  -- (Python doesn't read a number of so many digits, but in hexadecimal)
  | .int i => some (if i < 0 then s!"-0x{String.ofList (Nat.toDigits 16 i.natAbs)}" else s!"0x{String.ofList (Nat.toDigits 16 i.natAbs)}")
  | .bool b => some (if b then "True" else "False") | .str s => some (if cls then s else quote s) | .nil => some "None" | .fn k => some s!"hosts[{k}]"
  | .tup vs => return s!"({String.join ((← vs.mapM (shown false)).map (· ++ ", "))})"
  | _ => none

def start := "import sys
import rt
hosts = [lambda v: type(v) is int, lambda v: v is None]
wrong = 0
def same(a, b):
    return type(a) is type(b) and (len(a) == len(b) and all(map(same, a, b)) if type(a) is tuple else a == b)
def brief(v):
    try:
        return ascii(v)[:200]
    except ValueError:
        return 'a long number'
def is_(name, want, call):
    global wrong
    try:
        got = call()
    except Exception as e:
        got = e
    if not same(got, want):
        wrong += 1
        print(name, 'differs', brief(got), brief(want), file=sys.stderr)
"
def main (as : List String) : IO UInt32 := do
  let n := (as.head?.bind String.toNat?).getD 60
  let names := (startsOf "def " rtText).map fun t => String.ofList (((t.drop 4).toString.toList).takeWhile fun c => c.isAlphanum || c == '_')
  for f in names do
    unless (rt.any (·.name == f) && args.any (·.1 == f)) || notRead.contains f do IO.eprintln s!"rt.py's {f} isn't read, or isn't called here: {(functions rtText).2}"; return 1
  let mut g := mkStdGen 1
  let mut known := 0
  IO.println start
  for (f, ts) in args do
    let mut some_ := 0
    for _ in List.range n do
      let (vs, g') := (ts.mapM value).run g
      g := g'
      if let some (.ok v) := Leanto.Backend.Dyn.Rt.call 3000 (rtMod host) f vs then
        let some want := shown false v | IO.eprintln s!"{f} gives {repr v}"; return 1
        let some us := (vs.zip ts).mapM fun (v, t) => shown (t == .cls) v | IO.eprintln "no value"; return 1
        IO.println s!"is_(\"{f}\", {want}, lambda: rt.{f}({", ".intercalate us}))"
        some_ := some_ + 1
    if some_ * 10 < n then IO.eprintln s!"the model says too little of {f}: {some_} of {n}"; return 1
    known := known + some_
  IO.println s!"if wrong:\n    sys.exit(f\"\{wrong} wrong\")\nprint(\"rt.py gives what the model says of its text: {known} calls of {rt.length} functions\")"
  return 0
