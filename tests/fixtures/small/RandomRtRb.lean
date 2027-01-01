import Leanto.Backend.Ruby.RbRt
/-!
# The model of rt.rb, against Ruby

As RandomRt.lean: each function that leanto reads from rt.rb is called on values made at random, and the program that this writes fails
if Ruby gives anything but what the model says.
-/
open Leanto.Backend.Ruby Leanto.Backend.Ruby.Rt Leanto.Backend.Dyn

abbrev G := StateM StdGen
def upto (n : Nat) : G Nat := do let (k, g) := randNat (← get) 0 (n - 1); set g; return k
def pick {α} [Inhabited α] (xs : List α) : G α := return xs[← upto xs.length]!
def few {α} (n : Nat) (g : G α) : G (List α) := do (List.range (← upto n)).mapM fun _ => g

inductive T where | nat | int | code | sym | str | list | codes | tup | two | syms | any | cls | width | fn deriving BEq, Inhabited
def nats : List Nat := [0, 1, 2, 3, 7, 10, 255, 256, 0xd7ff, 0xd800, 0xdfff, 0xe000, 0x10ffff, 0x110000, 2 ^ 64 - 1, 2 ^ 64, 10 ^ 40 + 7]
def symbols : G Val := do return .sym (← pick ["a", "b", "c"])
partial def value : T → G Val
  | .nat => do return .int (← pick nats)
  | .int => do let n ← pick nats; return .int (if (← upto 2) == 0 then n else -n)
  | .code => do return .int (← pick [0, 1, 2, 97, 0xd7ff, 0xe000, 0x10ffff])
  | .sym => symbols
  | .str => do return .str (← pick ["", "a", "é", "a😀b", "\x7f", "\n\"\\", "0"])
  | .list => do return Model.ofItems (← few 5 (value .any))
  | .codes => do return Model.ofItems (← few 5 (value .code))
  | .tup => do match ← upto 3 with | 0 => return .tup (← few 5 (value .nat)) | 1 => return .tup (← few 5 (value .int)) | _ => return .tup (← few 5 (value .any))
  | .two => do return .tup [← value .any, ← value .any]
  | .syms => do return .tup (← few 5 symbols)
  | .any => do match ← upto 8 with | 0 => return .bool ((← upto 2) == 0) | 1 => return .nil | 2 => value .str | 3 => value .tup | 4 => value .list | 5 => symbols | _ => value .int
  | .cls => do return clsVal (← pick ["::Integer", "::String", "::Array", "Rt::Cons", "Rt::Some"])
  | .width => do return .int (← pick [8, 16, 32, 64])
  | .fn => do return .fn (← upto 2)

def is (v : Val) (c : String) : Bool := match v with | .data u _ => u == c | v => Model.isKind v c
def host (_ : Nat) (vs : List Val) : Option Val := match vs with | [v] => some v | _ => none
def args : List (String × List T) := [("nat_sub", [.nat, .nat]), ("nat_div", [.nat, .nat]), ("nat_mod", [.nat, .nat]), ("int_div", [.int, .int]), ("int_mod", [.int, .int]), ("int_to_nat", [.int]),
  ("chars", [.str]), ("str", [.codes]), ("char_of_nat", [.nat]), ("arr_set", [.tup, .code, .any]), ("arr_slice", [.tup, .code, .code]), ("array", [.list]), ("list", [.tup]), ("reverse", [.list]),
  ("reverse_onto", [.list, .list]), ("nat", [.int, .str]), ("int", [.any, .str]), ("bool", [.any, .str]), ("string", [.any, .str]), ("char", [.code, .str]), ("unsigned", [.nat, .width, .str]),
  ("is", [.tup, .cls, .str]), ("is", [.int, .cls, .str]), ("is", [.list, .cls, .str]), ("optional", [.any, .cls, .str]), ("one_of", [.sym, .syms, .str]), ("nats", [.tup, .str]), ("all", [.tup, .cls, .str]),
  ("pair", [.two, .str, .fn]), ("array_of", [.tup, .str, .fn]), ("list_of", [.list, .str, .fn])]
/-- What raises, or is for tests of the host's, and is said nothing of. -/
def notRead : List String := ["map_of", "refuse", "from_host", "list_map", "array_map"]

def quote (s : String) := "\"" ++ String.join (s.toList.map fun c => if c == '"' || c == '\\' || c == '#' then s!"\\{c}" else if c.toNat < 32 then s!"\\u\{{String.ofList (Nat.toDigits 16 c.toNat)}}" else c.toString) ++ "\""
/-- Ruby that gives a value. -/
partial def shown : Val → Option String
  | .int i => some (toString i) | .bool b => some (toString b) | .str s => some (quote s) | .sym s => some s!":{s}" | .nil => some "nil" | .fn k => some s!"&HOSTS[{k}]"
  | .tup vs => return s!"[{", ".intercalate (← vs.mapM shown)}]"
  | .data "class" [(c, _)] => some (if c.startsWith "::" then c else s!"Leanto::{c}")
  | .data "Rt::Cons" [(_, a), (_, b)] => return s!"Leanto::Rt::Cons.new({← shown a}, {← shown b})"
  | _ => none

def start := "require_relative \"rt\"
HOSTS = [->(v) { v }, ->(v) { v }].freeze
$wrong = 0
def same(a, b)
  return false unless a.instance_of?(b.class)
  return a.length == b.length && a.zip(b).all? { |x, y| same(x, y) } if a.is_a?(Array)
  return same(a.to_a, b.to_a) if a.is_a?(Leanto::Rt::Cons)

  a == b
end

def is(name, want)
  got = begin
    yield
  rescue StandardError => e
    e
  end
  return if same(got, want)

  $wrong += 1
  warn \"#{name} differs: #{got.inspect[0, 200]}, not #{want.inspect[0, 200]}\"
end
"
def main (as : List String) : IO UInt32 := do
  let n := (as.head?.bind String.toNat?).getD 60
  let names := (methods (linesIn "    class << self" "    end" 6 rtText)).filterMap fun t => if t.startsWith "def " then some (String.ofList (((t.drop 4).toString.toList).takeWhile fun c => c.isAlphanum || c == '_')) else none
  if names.length < 30 then IO.eprintln s!"only {names.length} functions in rt.rb"; return 1
  for f in names do
    unless (rt.any (·.name == f) && args.any (·.1 == f)) || notRead.contains f do IO.eprintln s!"rt.rb's {f} isn't read, or isn't called here: {(functions rtText).2}"; return 1
  let mut g := mkStdGen 1
  let mut known := 0
  IO.println start
  for (f, ts) in args do
    let mut some_ := 0
    for _ in List.range n do
      let (vs, g') := (ts.mapM value).run g
      g := g'
      if let some (.ok v) := Rt.call 3000 (rtMod is host) f vs then
        let some want := shown v | IO.eprintln s!"{f} gives {repr v}"; return 1
        let some us := vs.mapM shown | IO.eprintln "no value"; return 1
        IO.println s!"is(\"{f}\", {want}) \{ Leanto::Rt.{f}({", ".intercalate us}) }"
        some_ := some_ + 1
    if some_ * 12 < n then IO.eprintln s!"the model says too little of {f}: {some_} of {n}"; return 1
    known := known + some_
  IO.println s!"abort(\"#\{$wrong} wrong\") if $wrong.positive?\nputs(\"rt.rb gives what the model says of its text: {known} calls of {rt.length} functions\")"
  return 0
