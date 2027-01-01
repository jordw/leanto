import Leanto.Backend.Ruby.RbFile
import tests.fixtures.small.Cover
/-!
# The model of Ruby, against Ruby

Methods made at random, of what gen writes, that call rt.rb, each other and functions that the host passes in.
`lean --run RandomRb.lean [<n> [<seed>]]` writes them as a program that fails if a call of one gives anything but what the model says of the
method that `File.parse` reads its text as.
-/
open Leanto.Backend.Ruby Leanto.Backend.Ruby.Model Leanto.Backend.Dyn Leanto.Backend.Check.Read
attribute [local instance] rbDy rbHold

cover_model "../../../Leanto/Backend/Dyn/Model.lean" as CoveredRun broken
cover_model "../../../Leanto/Backend/Ruby/RbModel.lean" as Covered broken

abbrev G := StateM StdGen
def upto (n : Nat) : G Nat := do let (k, g) := randNat (← get) 0 (n - 1); set g; return k
def pick {α} [Inhabited α] (xs : List α) : G α := return xs[← upto xs.length]!
def few {α} (n : Nat) (g : G α) : G (List α) := do (List.range (← upto n)).mapM fun _ => g

/-- `list`, `arr` and `opt`: of natural numbers; `some`: an optional value that can be `nil`; the last three are declared in `classes`. -/
inductive T where | nat | int | u (w : Nat) | bool | chr | str | list | arr | opt | some | pair | record | plain | shape deriving BEq, Inhabited
def types : List T := [.nat, .nat, .nat, .int, .int, .u 8, .u 64, .bool, .chr, .str, .list, .list, .arr, .arr, .opt, .some, .pair, .record, .record, .plain, .shape]
def nats : List Nat := [0, 1, 2, 3, 7, 10, 97, 255, 256, 0xd800, 0x1f600, 2 ^ 32 - 1, 2 ^ 53, 2 ^ 63, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 70]
def small : List Nat := [0, 1, 1, 2, 3]
def chrs : List Nat := [97, 98, 122, 48, 39, 92, 10, 233, 0xfffd, 0x1f600]
def strs : List String := ["", "a", "b", "ab", "\"", "\\n", "é", "a😀", "\ufffd", "\ue000", "\n", "#", "#a"]
def plains : List String := ["red", "green", "blue"]

/-- What a value is shown as, here and in `start`: Ruby that gives it. -/
partial def shown : Val → Option String
  | .int i => some s!"{i}" | .bool b => some s!"{b}" | .str s => some (quote s) | .sym s => some s!":{s}" | .nil => some "nil"
  | .tup vs => return s!"[{", ".intercalate (← vs.mapM shown)}]"
  | .data k fs => return s!"{k}.new({", ".intercalate (← fs.mapM fun (_, v) => shown v)})"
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
  | .some => do if (← upto 3) == 0 then return .nil else return .data "Rt::Some" [("val", ← value .opt)]
  | .pair => do return .tup [← value .nat, ← value .str]
  | .record => do return .data "Rec" [("a", ← value .nat), ("s", ← value .str)]
  | .plain => do return .sym (← pick plains)
  | .shape => do match ← upto 3 with
    | 0 => return .data "Shape::Dot" []
    | 1 => return .data "Shape::Circle" [("r", ← value (.u 64))]
    | _ => return .data "Shape::Box" [("w", ← value .nat), ("h", ← value .nat)]

structure Ctx where
  vars : List (String × T)
  loops : List (String × T) := []
def Ctx.add (c : Ctx) (x : String) (t : T) : Ctx := { c with vars := (x, t) :: c.vars.filter (·.1 != x) }
def var (c : Ctx) (t : T) : G String := do
  let xs := (c.vars.filter (·.2 == t)).map (·.1)
  if xs.isEmpty then return "nil" else pick xs

/-- `x`, if it is a `t`. -/
partial def check (x : String) (t : T) (place : String := "\"x\"") : String := match t with
  | .nat => s!"Rt.nat({x}, {place})" | .int => s!"Rt.int({x}, {place})" | .u w => s!"Rt.unsigned({x}, {w}, {place})" | .bool => s!"Rt.bool({x}, {place})"
  | .chr => s!"Rt.char({x}, {place})" | .str => s!"Rt.string({x}, {place})" | .list => s!"Rt.list_of({x}, {place}) \{ |v| {check "v" .nat place} }" | .arr => s!"Rt.nats({x}, {place})"
  | .opt => s!"({check x .nat place} unless {x}.nil?)" | .some => s!"Rt.optional({x}, Rt::Some, {place})"
  | .pair => s!"Rt.pair({x}, {place}) \{ |v| [{check "v[0]" .nat place}, {check "v[1]" .str place}] }"
  | .record => s!"Rt.is({x}, Rec, {place}).tap \{ |v| [{check "v.a" .nat place}, {check "v.s" .str place}] }" | .plain => s!"Rt.one_of({x}, Plain::VALUES, {place})"
  | .shape => s!"Rt.is({x}, Shape, {place}).tap \{ |v| ({check "v.w" .nat place} if v.is_a?(Shape::Box)) }"
def back := "\"a callback's result\""

/-- An expression of type `t`. `bare`: with nothing around it that keeps an operator out. -/
partial def expr (c : Ctx) (d : Nat) (t : T) (bare : Bool := false) : G String := do
  let e (t : T) := expr c (d - 1) t
  let a (t : T) := expr c (d - 1) t true
  let here := (c.vars.filter (·.2 == t)).map (·.1)
  let par (s : String) := if bare then s else s!"({s})"
  if d == 0 || (← upto 6) == 0 then
    if (← upto 4) != 0 && !here.isEmpty then return ← pick here
    return ← match t with
      | .some => pure "nil"
      | t => do match shown (← value t) with | some s => pure (if s.startsWith "-" then par s else s) | none => pure "nil"
  if (← upto 10) == 0 then if let some (f, _) := c.loops.find? (·.2 == t) then return s!"{f}({← a .list}, {← a t}, f, g)"
  if (← upto 12) == 0 then return par s!"{← e .bool} ? {← a t} : {← a t}"
  if (← upto 25) == 0 then return check (← a t) t
  -- operators group as they do where nothing says otherwise
  let op (t : T) (os : List String) : G String := return par s!"{← expr c (d - 1) t (← upto 2 <&> (· == 0))} {← pick os} {← e t}"
  match t with
  | .nat => match ← upto 22 with
    | 0 => return s!"Rt.nat_sub({← a t}, {← a t})"
    | 1 => return s!"Rt.nat_div({← a t}, {← a t})"
    | 2 => return s!"Rt.nat_mod({← a t}, {← a t})"
    | 3 => return s!"Rt.int_to_nat({← a .int})"
    | 4 => return s!"{← e .arr}.length"
    | 5 => return s!"{← e .arr}[{← a .nat}]"
    | 6 => return s!"{← e .arr}[{← upto 3}]"
    | 7 => return s!"{← e .list}.head"
    | 8 => return s!"{← var c .list}.tail.head"
    | 9 => return s!"{← e .record}.a"
    | 10 | 11 => return s!"Rt.nat(f.call({← a .nat}), {back})"
    | 12 => return s!"{← var c .shape}.{← pick ["r", "w", "h"]}"
    | 13 => return s!"{← e .pair}[0]"
    | 14 => return ← var c .opt
    | 15 => return s!"{← var c .some}.val"
    | 16 => return ← e (← pick [T.u 8, .u 64, .chr])
    | _ => op t ["+", "+", "*"]
  | .int => match ← upto 9 with
    | 0 => return s!"Rt.int_div({← a t}, {← a t})"
    | 1 => return s!"Rt.int_mod({← a t}, {← a t})"
    | 2 => return par s!"-({← a t})"
    | 3 => return ← e .nat
    | _ => op t ["+", "+", "-", "*", "/", "%"]
  | .u w => match ← upto 9 with
    | 0 => return par s!"{← e .nat} & {mask w}"
    | 1 => return par s!"{← e .nat} % {2 ^ w}"
    | 2 | 3 => return par s!"{← e t} >> {← upto 70}"
    | 4 => return par s!"{← e t} & {← pick [0, 1, 7, 255]}"
    | 5 => op t ["/", "%"]
    | _ => op t ["^", "^"]
  | .bool => match ← upto 18 with
    | 0 => return par s!"!{← e t}"
    | 1 | 2 | 3 => op t ["&&", "||"]
    | 4 => return par s!"{← e .str} < {← e .str}"
    | 5 => return s!"{← var c (← pick [T.list, .opt, .some])}.nil?"
    | 6 => return par s!"!{← var c (← pick [T.list, .opt, .some])}.nil?"
    | 7 | 11 => return s!"{← e .shape}.is_a?({← pick ["Shape::Dot", "Shape::Circle", "Shape::Box", "Shape", "Rec"]})"
    | 8 | 12 => return s!"Rt.bool(g.call({← a .nat}, {← a .nat}), {back})"
    | 9 | 10 => let s ← pick [T.str, .plain, .nat, .int]; return par s!"{← e s} {← pick ["==", "!="]} {← e s}"
    | _ => let s ← pick [T.nat, .int, .chr]; return par s!"{← e s} {← pick ["<", "<=", ">", ">=", "==", "!="]} {← e s}"
  | .chr => match ← upto 3 with
    | 0 => return s!"Rt.char_of_nat({← a .nat})"
    | 1 => return s!"Rt.chars({← a .str}).head"
    | _ => return s!"{← pick chrs}"
  | .str => match ← upto 6 with
    | 0 | 1 => return s!"{← e .nat}.to_s"
    | 2 => return s!"Rt.str({← pick ["Rt.reverse(", "("]}Rt.chars({← a t})))"
    | 3 => return s!"{← e .record}.s"
    | 4 => return s!"{← e .pair}[1]"
    | _ => op t ["+"]
  | .list => match ← upto 8 with
    | 0 => return s!"Rt.reverse({← a t})"
    | 1 => return s!"Rt.reverse_onto({← a t}, {← a t})"
    | 2 => return s!"Rt.list({← a .arr})"
    | 3 => return s!"{← e t}.tail"
    | 4 => return s!"Rt.chars({← a .str})"
    | _ => return s!"Rt::Cons.new({← a .nat}, {← a t})"
  | .arr => match ← upto 8 with
    | 0 => return s!"Rt.arr_set({← a t}, {← a .nat}, {← a .nat})"
    | 1 => op t ["+"]
    | 2 | 3 => return s!"Rt.arr_slice({← a t}, {← a .nat}, {← a .nat})"
    | 4 => return s!"Rt.array({← a .list})"
    | _ => return s!"[*{← e t}, {← a .nat}]"
  | .opt => match ← upto 3 with | 0 => return s!"{← var c .some}.val" | 1 => pure "nil" | _ => e .nat
  | .some => return s!"Rt::Some.new({← a .opt})"
  | .pair => return s!"[{← a .nat}, {← a .str}]"
  | .record => match ← upto 6 with
    | 0 => return s!"{← e t}.with(a: {← a .nat})" | 1 => return s!"{← e t}.with(s: {← a .str}, a: {← a .nat})" | 2 => return s!"{← e t}.with(s:, a:)"
    -- (one of these is refused)
    | 3 => return s!"{← e t}.with(a: {← a .int})"
    | _ => return s!"Rec.new({← a .nat}, {← a .str})"
  | .plain => return s!":{← pick plains}"
  | .shape => match ← upto 3 with
    | 0 => pure "Shape::Dot.new" | 1 => return s!"Shape::Circle.new({← a .nat})" | _ => return s!"Shape::Box.new({← a .nat}, {← a .nat})"

def within_ (ls : List String) : List String := ls.map ("  " ++ ·)
/-- Something new for a variable. -/
def change (c : Ctx) : G String := do let (y, s) ← pick (c.vars.filter (·.1 != "l")); return s!"{y} = {← expr c 2 s true}"
/-- Lines that return a `t`. `tail`: what they end with is what the method gives. -/
partial def body (c : Ctx) (d : Nat) (t : T) (tail : Bool) : G (List String) := do
  let more (c : Ctx) := body c (d - 1) t
  if d == 0 then return [s!"{if tail && (← upto 2) == 0 then "" else "return "}{← expr c 2 t true}"]
  let x := s!"x{d}"
  match ← upto 14 with
  | 0 | 1 | 2 => do
    let s ← pick types
    return s!"{x} = {← expr c 2 s true}" :: (← more (c.add x s) tail)
  | 3 => return (← change c) :: (← more c tail)
  | 4 | 5 => return s!"if {← expr c 2 .bool true}" :: within_ [← change c, ← change c] ++ "else" :: within_ [← change c] ++ "end" :: (← more c tail)
  | 6 => return s!"return {← expr c 2 t true} {← pick ["if", "unless"]} {← expr c 2 .bool true}" :: (← more c tail)
  | 7 => return s!"if !{← var c .opt}.nil?" :: within_ (← more c false) ++ "end" :: (← more c tail)
  | 8 => return s!"if {← expr c 2 .bool true}" :: within_ (← more c tail) ++ s!"elsif {← expr c 2 .bool true}" :: within_ (← more c tail) ++ "else" :: within_ (← more c tail) ++ ["end"]
  | 9 => return s!"if {← expr c 2 .bool true}" :: within_ (← more c false) ++ "end" :: (← more c tail)
  | 10 => return s!"case {← expr c 2 .shape true}" :: "when Shape::Circle" :: within_ (← more c tail) ++ "when Shape::Dot, Shape::Box" :: within_ (← more c tail) ++ ["end"]
  | 11 => return s!"case {← expr c 2 .plain true}" :: "when :red, :blue" :: within_ (← more c tail) ++ "else" :: within_ (← more c tail) ++ ["end"]
  | 12 => return s!"case {← expr c 2 .str true}" :: "when \"a\"" :: within_ [← change c] ++ "when \"\", \"b\"" :: within_ [← change c] ++ "end" :: (← more c tail)
  -- a check that lets some through
  | _ => let s ← pick types; let y ← var c (← pick [s, s, ← pick types]); return check y s :: (← more c tail)

def params : List (String × T) := [("a", .nat), ("b", .nat), ("i", .int), ("u", .u 8), ("w", .u 64), ("q", .bool), ("c", .chr), ("s", .str), ("l0", .list),
  ("xs", .arr), ("o", .opt), ("so", .some), ("pr", .pair), ("r", .record), ("k", .plain), ("h", .shape)]
/-- Functions of the host: of one number, and of two. The last two give what they shouldn't. -/
def host : Nat → List Val → Option Val
  | 0, [.int n] => some (.int (n * n + 1)) | 1, [.int n] => some (.int (n / 2)) | 4, [.int n] => some (.int (3 - n))
  | 2, [.int n, .int m] => some (.bool (n < m)) | 3, [.int n, .int m] => some (.bool ((n + m) % 2 == 0)) | 5, [.int n, .int _] => some (.int n) | _, _ => none

/-- A loop over a list, that gathers a `t`. -/
def loopFn (name : String) (t : T) : G (List String) := do
  let c : Ctx := { vars := ("l", .list) :: ("acc", t) :: params }
  let lets ← params.mapM fun (x, t) => return s!"{x} = {(shown (← value t)).getD "nil"}"
  let skip ← if (← upto 2) == 0 then pure (s!"if {← expr c 2 .bool true}" :: within_ ["l = l.tail", "next"] ++ ["end"]) else pure []
  let b := "return acc if l.nil?" :: lets ++ "a = l.head" :: skip ++ [s!"acc = {← expr c 2 t true}", "l = l.tail"]
  return s!"def {name}(l, acc, f, g)" :: within_ ("while true" :: within_ b ++ ["end"]) ++ ["end"]

def classes : List String := ["class Rec < Rt::Record", "  attr_reader :a, :s", "", "  def initialize(a, s)", "    @a = Rt.nat(a, \"Rec#a\")", "    @s = Rt.string(s, \"Rec#s\")", "  end", "",
  "  def with(a: @a, s: @s)", "    Rec.new(a, s)", "  end", "end", "", "module Plain", "  VALUES = %i[red green blue].freeze", "end", "",
  "module Shape", "  class Dot < Rt::Record", "    include Shape", "  end", "", "  class Circle < Rt::Record", "    include Shape", "", "    attr_reader :r", "", "    def initialize(r)", "      @r = Rt.unsigned(r, 64, \"Circle#r\")", "    end", "  end", "",
  "  class Box < Rt::Record", "    include Shape", "", "    attr_reader :w, :h", "", "    def initialize(w, h)", "      @w = Rt.nat(w, \"Box#w\")", "      @h = h", "    end", "  end", "end", ""]
def check_ := r##"
def shown(v)
  case v
  when nil then "nil"
  when Symbol then ":#{v}"
  when String then v.dump_
  when Array then "[#{v.map { |x| shown(x) }.join(", ")}]"
  when Leanto::Rt::Cons then "Rt::Cons.new(#{shown(v.head)}, #{shown(v.tail)})"
  when Leanto::Rt::Record then "#{v.class.name.delete_prefix("M::").delete_prefix("Leanto::")}.new(#{v.to_h.values.map { |x| shown(x) }.join(", ")})"
  else v.inspect
  end
end

class String
  def dump_
    plain = !match?(/\#[{$@]/)
    "\"#{chars.map { |c| c == "#" ? (plain ? "#" : "\\#") : { "\"" => "\\\"", "\\" => "\\\\", "\n" => "\\n", "\t" => "\\t" }[c] || (c.ord.between?(32, 126) ? c : "\\u{#{c.ord.to_s(16)}}") }.join}\""
  end
end

$wrong = 0
def is(name, want)
  got = begin
    shown(yield)
  rescue StandardError => e
    "raises #{e.class}: #{e.message[0, 200]}"
  end
  return if got == want

  $wrong += 1
  warn "#{name}: #{got}, and the model gives #{want}" if $wrong < 6
end
def isnt(fault, *calls)
  calls.each do |want, f|
    return unless shown(f.call) == want
  rescue StandardError
    return
  end

  $wrong += 1
  warn "the model can have this wrong, and no program shows it: #{fault}"
end
HOSTS = [->(n) { n * n + 1 }, ->(n) { n / 2 }, ->(n, m) { n < m }, ->(n, m) { (n + m).even? }, ->(n) { 3 - n }, ->(n, _) { n }].freeze
Rt = Leanto::Rt
Rec = M::Rec
Shape = M::Shape
"##

/-- The bodies of methods that take the branches of the models that the random ones don't. -/
def chosen : List (List String) := [
  ["[a.is_a?(::Integer), s.is_a?(::String), xs.is_a?(::Array), f.is_a?(::Proc), q.is_a?(::Integer)]"],
  ["case s", "when :a", "  a", "when \"a\"", "  b", "else", "  0", "end"],
  ["Rt.all([r, r], Rec, \"x\")"],
  ["Rt.array_of(xs, \"x\") { |v| Rt.nat(v, \"x\") }"],
  ["m = Rt::Node.new(2, a, s, Rt::Node.new(1, b, s, nil, nil), nil)",
    "n = Rt.map_of(m, \"m\", \"x\") { |v| [Rt.nat(v.size, \"x\"), Rt.nat(v.key, \"x\"), Rt.string(v.val, \"x\")] }", "n.key"],
  ["Rt.map_of(nil, \"m\", \"x\") { |v| Rt.nat(v.size, \"x\") }"],
  -- (and some that would show what is wrong with a model: `blind`)
  ["r.with(b: 1)"],
  ["Rt.str(Rt::Cons.new(-1, nil)) < \"a\""],
  ["Rt.str(Rt::Cons.new(0, nil)) < \"a\""],
  ["-5 ^ 3"],
  ["-5 >> 1"],
  ["a >> 0"],
  ["i = -5", "i.to_s"],
  ["Rt.char(0, \"x\")"],
  ["Rt.char(-1, \"x\")"],
  ["Rt.char(\"a\", \"x\")"],
  ["Rt.arr_slice([1, 2, 3], -1, 2)"],
  ["Rt.unsigned(0, 0, \"x\")"]]
/-- The faults that no program can show, and why: of the model that three languages share, and of this one's own. -/
def blindRun : List (String × String) := [
  ("isLabel: (a = b), turned around", "a `when` is of classes, symbols and strings (RbRead.lean)"),
  ("isCase: isLabel v u, arguments 1 and 2 changed for each other", "it is the same question"),
  ("isCase: false, true", "a `when` is of classes, symbols and strings (RbRead.lean)"),
  ("eval: held v, its argument alone", "a variable is there when it has a value"),
  ("eval: Dy.slice v i, arguments 1 and 2 changed for each other", "Ruby's is rt.rb's `arr_slice`"),
  ("stmt: .next ((x, .unset) :: ρ), .cont", "a variable is there when it has a value"),
  ("stmt: ts.any (isOf M v), turned around", "`is_a?` gives no name")]
def blind : List (String × String) := [
  ("fn: a < 0, ≤", "0 is given for 0 in both ways"),
  ("fn: 0, 1", "0 is given for 0 in both ways")]
/-- The branches of the shared evaluator that nothing here can take, and why. -/
def neverRun : List (String × String) := [
  ("isLabel: decide (a = b)", "a `when` is of classes, symbols and strings (RbRead.lean)"),
  ("isCase: false", "a `when` is of classes, symbols and strings (RbRead.lean)"),
  ("named: (y, v) :: ρ", "`when` gives no name"),
  ("eval: (eval n M ρ a).bind fun v => (eval n M ρ i).bind fun i => (eval n M ρ j)…", "Ruby's is rt.rb's `arr_slice`"),
  ("eval: (eval n M ρ e).bind (Dy.cast t)", "Ruby has no casts"),
  ("eval: Dy.method v m vs", "nothing is said of a method that has arguments"),
  ("eval: M.host k vs (2)", "`f(a)` calls a method, and RbFile.lean refuses it where there is none"),
  ("eval: make n M f vs", "an object is made with `new`"),
  ("stmt: some (.next ((x, .unset) :: ρ))", "a variable is there when it has a value"),
  ("stmt: stmts n M ρ b", "Ruby has no blocks of statements"),
  ("stmt: stmts n M ((y, v) :: ρ) a", "`is_a?` gives no name"),
  ("stmt: stmts n M ρ b (2)", "`is_a?` gives no name"),
  ("stmt: (eval n M ρ e).bind fun v => if ts.any …", "`is_a?` gives no name")]
/-- The same, of the language's own model. -/
def never : List (String × String) := [
  ("isNat: false", "the check raises, and nothing is said of what raises"),
  ("isChar: false", "the check raises, and nothing is said of what raises"),
  ("fn: false", "the check raises, and nothing is said of what raises"),
  ("fn: false (2)", "the check raises, and nothing is said of what raises"),
  ("fn: false (3)", "the check raises, and nothing is said of what raises"),
  ("fn: false (4)", "the check raises, and nothing is said of what raises")]

/-- Bodies that Ruby takes for something else than the model would, so that no meaning may be given to them: Ruby looks for a method
`f`, and asks whether `a` is equal to 1. -/
def refused : List (List String) := [["f(a)"], ["case a", "when 1", "  10", "else", "  20", "end"]]
/-- The file that has these in its module. -/
def fileOf (ls : List String) : String := "\n".intercalate (["require_relative \"rt\"", "", "module M", "  Rt = Leanto::Rt", ""] ++ within_ ls ++ ["end", ""])

def main (args : List String) : IO UInt32 := do
  let n := (args.head?.bind String.toNat?).getD Small.Cover.programs
  let mut g := mkStdGen ((args[1]?.bind String.toNat?).getD 1)
  let mut methods : List (List String) := []
  let mut tries : Array (Nat × List (List Val × List Nat)) := #[]
  let head (i : Nat) := s!"def f{i}({", ".intercalate (params.map (·.1))}, f, g)"
  for i in List.range n do
    let make : G (List (List String) × List (List Val × List Nat)) := do
      let t ← pick types; let s ← pick types
      let loops ← [t, s].zipIdx.mapM fun (t, k) => return (s!"l{i}_{k}", ← loopFn s!"l{i}_{k}" t, t)
      let b ← body { vars := params, loops := loops.map fun (n, _, t) => (n, t) } 4 t true
      return (loops.map (·.2.1) ++ [head i :: within_ b ++ ["end"]], ← (List.range 8).mapM fun _ => return (← params.mapM (value ·.2), [← pick [0, 1, 0, 1, 4], ← pick [2, 3, 2, 3, 5]]))
    let ((texts, argss), g') := make.run g
    g := g'
    methods := methods ++ texts
    tries := tries.push (i, argss)
  for (b, i) in chosen.zipIdx n do
    let (argss, g') := ((List.range 12).mapM fun _ => return (← params.mapM (value ·.2), [0, 2]) : G (List (List Val × List Nat))).run g
    g := g'
    methods := methods ++ [head i :: within_ b ++ ["end"]]
    tries := tries.push (i, argss)
  for b in refused do
    if let .ok p := File.parse (fileOf ("class << self" :: within_ ("def m(a, f)" :: within_ b ++ ["end"]) ++ ["end"])) then
      let f := File.read ⟨"", p⟩ "rt" []
      if let some v := call 400 ⟨f.fns, Tree.rtClasses ++ f.classes, host⟩ "m" [.int 1, .fn 0] then IO.eprintln s!"the model gives {repr v} for {b}"; return 1
  let text := fileOf (classes ++ "class << self" :: within_ ([""].intercalate methods) ++ ["end"])
  let p ← match File.parse text with
    | .ok p => pure p
    | .error e => IO.eprintln s!"not read: {e}"; return 1
  let f := File.read ⟨"", p⟩ "rt" []
  unless f.not.isEmpty do IO.eprintln s!"{f.not}"; return 1
  IO.println (text ++ check_)
  let fns := f.fns.toArray
  let mut known := 0
  let mut asked : Array (Small.Cover.Call String) := #[]
  let mut taken : Std.HashSet Nat := {}
  for (i, argss) in tries do
    let own := if i < n then [fns[3 * i]!, fns[3 * i + 1]!, fns[3 * i + 2]!] else [fns[2 * n + i]!]
    for (vs, ks) in argss do
      if let some us := vs.mapM shown then
        let text := s!"M.f{i}({", ".intercalate (us ++ ks.map fun k => s!"HOSTS[{k}]")})"
        asked := asked.push ⟨s!"f{i}", text, (call 400 ⟨own, Tree.rtClasses ++ f.classes, host⟩ s!"f{i}" (vs ++ ks.map .fn)).bind shown,
          fun _ => (@Leanto.Backend.CoveredRun.call Covered.rbDy 400 ⟨own, Tree.rtClasses ++ f.classes, host⟩ s!"f{i}" (vs ++ ks.map .fn)).bind shown⟩
      if let some v := call 400 ⟨own, Tree.rtClasses ++ f.classes, host⟩ s!"f{i}" (vs ++ ks.map .fn) then
        let some w := shown v | IO.eprintln s!"f{i} gives {repr v}"; return 1
        let some us := vs.mapM shown | IO.eprintln s!"no value"; return 1
        let (again, hits) ← Small.Cover.taking fun _ => @Leanto.Backend.CoveredRun.call Covered.rbDy 400 ⟨own, Tree.rtClasses ++ f.classes, host⟩ s!"f{i}" (vs ++ ks.map .fn)
        unless again == some v do IO.eprintln s!"f{i}: the model with its branches noted gives something else"; return 1
        taken := taken.insertMany hits
        known := known + 1
        IO.println s!"is(\"f{i}\", {quote w}) \{ M.f{i}({", ".intercalate (us ++ ks.map fun k => s!"HOSTS[{k}]")}) }"
  -- (fewer programs, or others, may miss a branch that is rare)
  let mut told := ""
  let mut asks : List (String × List (String × String)) := []
  let rules := Leanto.Backend.CoveredRun.rules ++ Covered.rules
  let took := (rules.filter (taken.contains ·.at_)).length
  if args.isEmpty then
    let wrong := Small.Cover.wrong "Leanto/Backend/Dyn/Model.lean" Leanto.Backend.CoveredRun.rules taken neverRun ++ Small.Cover.wrong "Leanto/Backend/Ruby/RbModel.lean" Covered.rules taken never
    for w in wrong do IO.eprintln w
    unless wrong.isEmpty do return 1
    let some (what, more) ← Small.Cover.judge [("Leanto/Backend/Dyn/Model.lean", Leanto.Backend.CoveredRun.faults, blindRun), ("Leanto/Backend/Ruby/RbModel.lean", Covered.faults, blind)] asked | return 1
    told := s!"; {what}"
    asks := more
  -- a model that says nothing is not one that agrees
  if known < 2 * n then IO.eprintln s!"the model gives only {known} of {8 * n}"; return 1
  for (fault, cs) in asks do IO.println s!"isnt({quote fault}, {", ".intercalate (cs.map fun (v, text) => s!"[{quote v}, -> \{ {text} }]")})"
  IO.println s!"abort \"#\{$wrong} wrong\" if $wrong.positive?\nputs \"the model gives what Ruby's program gives: {known} calls of {n + chosen.length} methods, on {took} of the {rules.length} branches{told}\""
  return 0
