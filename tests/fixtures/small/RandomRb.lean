import Leanto.Backend.Ruby.RbText
import tests.fixtures.small.Cover
/-!
# The model of Ruby, against Ruby

Methods made at random, of what gen writes, that call rt.rb, each other and functions that the host passes in.
`lean --run RandomRb.lean [<n> [<seed>]]` writes them as a program that fails if a call of one gives anything but what the model says of the
method that `File.read` makes of its tree.
-/
open Leanto.Backend.Ruby Leanto.Backend.Ruby.Model Leanto.Backend.Dyn Leanto.Backend.Check.Code
attribute [local instance] rbDy rbHold

cover_model "../../../Leanto/Backend/Dyn/Model.lean" as CoveredRun broken
cover_model "../../../Leanto/Backend/Ruby/RbModel.lean" as Covered broken

abbrev G := StateM StdGen
def upto (n : Nat) : G Nat := do let (k, g) := randNat (← get) 0 (n - 1); set g; return k
def pick {α} [Inhabited α] (xs : List α) : G α := return xs[← upto xs.length]!
def few {α} (n : Nat) (g : G α) : G (List α) := do (List.range (← upto n)).mapM fun _ => g

/-- `list`, `arr` and `opt`: of natural numbers; `some`: an optional value that can be `nil`; the last three are declared in `types_`. -/
inductive T where | nat | int | u (w : Nat) | bool | chr | str | list | arr | opt | some | pair | record | plain | shape deriving BEq, Inhabited
def types : List T := [.nat, .nat, .nat, .int, .int, .u 8, .u 64, .bool, .chr, .str, .list, .list, .arr, .arr, .opt, .some, .pair, .record, .record, .plain, .shape]
def nats : List Nat := [0, 1, 2, 3, 7, 10, 97, 255, 256, 0xd800, 0x1f600, 2 ^ 32 - 1, 2 ^ 53, 2 ^ 63, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 70]
def small : List Nat := [0, 1, 1, 2, 3]
def chrs : List Nat := [97, 98, 122, 48, 39, 92, 10, 233, 0xfffd, 0x1f600]
def strs : List String := ["", "a", "b", "ab", "\"", "\\n", "é", "a😀", "\ufffd", "\ue000", "\n", "#", "#a"]
def plains : List String := ["red", "green", "blue"]

/-! Trees, shortly -/

def v (x : String) : X := .id x
def n (k : Nat) : X := .int k
def num (i : Int) : X := if i < 0 then .un "-" (.int i.natAbs) else .int i.natAbs
def call_ (f : String) (es : List X) : X := .call (.id f) es
def no (e : X) : X := .un "!" e
def nil_ : X := v "nil"
/-- `f(e, …es) { |v| q }` -/
def block (f : String) (e q : X) (es : List X) : X := .call (.id f) (e :: .obj "lambda" [("v", q)] :: es)
/-- `f.call(…)` -/
def ask (f : String) (es : List X) : X := .call (.mem (v f) "call") es
def field (e : X) (f : String) : X := .mem e f

/-- What a value is shown as, here and in `start`: Ruby that gives it. -/
partial def shown : Val → Option String
  | .int i => some s!"{i}" | .bool b => some s!"{b}" | .str s => some (quote s) | .sym s => some s!":{s}" | .nil => some "nil"
  | .tup vs => return s!"[{", ".intercalate (← vs.mapM shown)}]"
  | .data k fs => return s!"{k}.new({", ".intercalate (← fs.mapM fun (_, v) => shown v)})"
  | _ => none
/-- The tree of it. -/
partial def tree : Val → X
  | .int i => num i | .bool b => v (toString b) | .str s => .str s | .sym s => .sym s | .tup vs => .arr (vs.map tree) | .data k fs => .new k (fs.map (tree ·.2)) | _ => nil_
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
def var (c : Ctx) (t : T) : G X := do
  let xs := (c.vars.filter (·.2 == t)).map (·.1)
  if xs.isEmpty then return nil_ else return v (← pick xs)

/-- `x`, if it is a `t`. -/
partial def check (x : X) (t : T) (place : X := .str "x") : X :=
  let is_ (c : String) (q : X) : X := block ".tap" (call_ "Rt.is" [x, .cls c, place]) q []
  match t with
  | .nat => call_ "Rt.nat" [x, place] | .int => call_ "Rt.int" [x, place] | .u w => call_ "Rt.unsigned" [x, n w, place] | .bool => call_ "Rt.bool" [x, place]
  | .chr => call_ "Rt.char" [x, place] | .str => call_ "Rt.string" [x, place] | .list => block "Rt.list_of" x (check (v "v") .nat place) [place] | .arr => call_ "Rt.nats" [x, place]
  | .opt => .cond (.isNull x) nil_ (check x .nat place) | .some => call_ "Rt.optional" [x, .cls "Rt::Some", place]
  | .pair => block "Rt.pair" x (.arr [check (.idx (v "v") (n 0)) .nat place, check (.idx (v "v") (n 1)) .str place]) [place]
  | .record => is_ "Rec" (.arr [check (field (v "v") "a") .nat place, check (field (v "v") "s") .str place])
  | .plain => call_ "Rt.one_of" [x, .arr (plains.map .sym), place]
  | .shape => is_ "Shape" (.cond (.isA (v "v") ["Shape::Box"] none) (check (field (v "v") "w") .nat place) nil_)
def back : X := .str "a callback's result"

/-- An expression of type `t`. -/
partial def expr (c : Ctx) (d : Nat) (t : T) : G X := do
  let e (t : T) := expr c (d - 1) t
  let here := (c.vars.filter (·.2 == t)).map (·.1)
  if d == 0 || (← upto 6) == 0 then
    if (← upto 4) != 0 && !here.isEmpty then return v (← pick here)
    return ← if t == .some then pure nil_ else tree <$> value t
  if (← upto 10) == 0 then if let some (f, _) := c.loops.find? (·.2 == t) then return call_ f [← e .list, ← e t, v "f", v "g"]
  if (← upto 12) == 0 then return .cond (← e .bool) (← e t) (← e t)
  if (← upto 25) == 0 then return check (← e t) t
  let op (t : T) (os : List String) : G X := return .bin (← pick os) (← e t) (← e t)
  match t with
  | .nat => match ← upto 22 with
    | 0 => return call_ "Rt.nat_sub" [← e t, ← e t]
    | 1 => return call_ "Rt.nat_div" [← e t, ← e t]
    | 2 => return call_ "Rt.nat_mod" [← e t, ← e t]
    | 3 => return call_ "Rt.int_to_nat" [← e .int]
    | 4 => return field (← e .arr) "length"
    | 5 => return .idx (← e .arr) (← e .nat)
    | 6 => return .idx (← e .arr) (n (← upto 3))
    | 7 => return field (← e .list) "head"
    | 8 => return field (field (← var c .list) "tail") "head"
    | 9 => return field (← e .record) "a"
    | 10 | 11 => return call_ "Rt.nat" [ask "f" [← e .nat], back]
    | 12 => return field (← var c .shape) (← pick ["r", "w", "h"])
    | 13 => return .idx (← e .pair) (n 0)
    | 14 => return ← var c .opt
    | 15 => return field (← var c .some) "val"
    | 16 => return ← e (← pick [T.u 8, .u 64, .chr])
    | _ => op t ["+", "+", "*"]
  | .int => match ← upto 9 with
    | 0 => return call_ "Rt.int_div" [← e t, ← e t]
    | 1 => return call_ "Rt.int_mod" [← e t, ← e t]
    | 2 => return .un "-" (← e t)
    | 3 => return ← e .nat
    | _ => op t ["+", "+", "-", "*", "/", "%"]
  | .u w => match ← upto 9 with
    | 0 => return .bin "&" (← e .nat) (n (2 ^ w - 1))
    | 1 => return .bin "%" (← e .nat) (n (2 ^ w))
    | 2 | 3 => return .bin ">>" (← e t) (n (← upto 70))
    | 4 => return .bin "&" (← e t) (n (← pick [0, 1, 7, 255]))
    | 5 => op t ["/", "%"]
    | _ => op t ["^", "^"]
  | .bool => match ← upto 18 with
    | 0 => return no (← e t)
    | 1 | 2 | 3 => op t ["&&", "||"]
    | 4 => return .bin "<" (← e .str) (← e .str)
    | 5 => return .isNull (← var c (← pick [T.list, .opt, .some]))
    | 6 => return no (.isNull (← var c (← pick [T.list, .opt, .some])))
    | 7 | 11 => return .isA (← e .shape) [← pick ["Shape::Dot", "Shape::Circle", "Shape::Box", "Shape", "Rec"]] none
    | 8 | 12 => return call_ "Rt.bool" [ask "g" [← e .nat, ← e .nat], back]
    | 9 | 10 => let s ← pick [T.str, .plain, .nat, .int]; return .bin (← pick ["==", "!="]) (← e s) (← e s)
    | _ => let s ← pick [T.nat, .int, .chr]; return .bin (← pick ["<", "<=", ">", ">=", "==", "!="]) (← e s) (← e s)
  | .chr => match ← upto 3 with
    | 0 => return call_ "Rt.char_of_nat" [← e .nat]
    | 1 => return field (call_ "Rt.chars" [← e .str]) "head"
    | _ => return n (← pick chrs)
  | .str => match ← upto 6 with
    | 0 | 1 => return field (← e .nat) "to_s"
    | 2 => let cs := call_ "Rt.chars" [← e t]; return call_ "Rt.str" [← pick [cs, call_ "Rt.reverse" [cs]]]
    | 3 => return field (← e .record) "s"
    | 4 => return .idx (← e .pair) (n 1)
    | _ => op t ["+"]
  | .list => match ← upto 8 with
    | 0 => return call_ "Rt.reverse" [← e t]
    | 1 => return call_ "Rt.reverse_onto" [← e t, ← e t]
    | 2 => return call_ "Rt.list" [← e .arr]
    | 3 => return field (← e t) "tail"
    | 4 => return call_ "Rt.chars" [← e .str]
    | _ => return .new "Rt::Cons" [← e .nat, ← e t]
  | .arr => match ← upto 8 with
    -- (past the end, where the model says nothing, Ruby makes the array as long as that: no further than fits in memory)
    | 0 => return call_ "Rt.arr_set" [← e t, .bin "%" (← e .nat) (n 6), ← e .nat]
    | 1 => op t ["+"]
    | 2 | 3 => return call_ "Rt.arr_slice" [← e t, ← e .nat, ← e .nat]
    | 4 => return call_ "Rt.array" [← e .list]
    | _ => return .arr [.dots (← e t), ← e .nat]
  | .opt => match ← upto 3 with | 0 => return field (← var c .some) "val" | 1 => return nil_ | _ => e .nat
  | .some => return .new "Rt::Some" [← e .opt]
  | .pair => return .arr [← e .nat, ← e .str]
  | .record =>
    let with_ (r : X) (es : List X) : X := .call (.mem r "with") es
    match ← upto 6 with
    | 0 => return with_ (← e t) [.kw "a" (← e .nat)] | 1 => return with_ (← e t) [.kw "s" (← e .str), .kw "a" (← e .nat)] | 2 => return with_ (← e t) [.kw "s" (v "s"), .kw "a" (v "a")]
    -- (one of these is refused)
    | 3 => return with_ (← e t) [.kw "a" (← e .int)]
    | _ => return .new "Rec" [← e .nat, ← e .str]
  | .plain => return .sym (← pick plains)
  | .shape => match ← upto 3 with
    | 0 => return .new "Shape::Dot" [] | 1 => return .new "Shape::Circle" [← e .nat] | _ => return .new "Shape::Box" [← e .nat, ← e .nat]

/-- Something new for a variable. -/
def change (c : Ctx) : G S := do let (y, s) ← pick (c.vars.filter (·.1 != "l")); return .set y (← expr c 2 s)
/-- Statements that return a `t`. -/
partial def body (c : Ctx) (d : Nat) (t : T) : G (List S) := do
  let more (c : Ctx) := body c (d - 1) t
  if d == 0 then return [.ret (← expr c 2 t)]
  let x := s!"x{d}"
  match ← upto 14 with
  | 0 | 1 | 2 => do
    let s ← pick types
    return .set x (← expr c 2 s) :: (← more (c.add x s))
  | 3 => return (← change c) :: (← more c)
  | 4 | 5 => return .ifS (← expr c 2 .bool) [← change c, ← change c] [← change c] :: (← more c)
  | 6 => return .ifS (← expr c 2 .bool) [.ret (← expr c 2 t)] [] :: (← more c)
  | 7 => return .ifS (no (.isNull (← var c .opt))) (← more c) [] :: (← more c)
  | 8 => return [.ifS (← expr c 2 .bool) (← more c) [.ifS (← expr c 2 .bool) (← more c) (← more c)]]
  | 9 => return .ifS (← expr c 2 .bool) (← more c) [] :: (← more c)
  | 10 => return [.switch (← expr c 2 .shape) [([.cls "Shape::Circle"], none, ← more c), ([.cls "Shape::Dot", .cls "Shape::Box"], none, ← more c)] (some [])]
  | 11 => return [.switch (← expr c 2 .plain) [([.sym "red", .sym "blue"], none, ← more c)] (some (← more c))]
  | 12 => return .switch (← expr c 2 .str) [([.str "a"], none, [← change c]), ([.str "", .str "b"], none, [← change c])] (some []) :: (← more c)
  -- a check that lets some through
  | _ => let s ← pick types; let y ← var c (← pick [s, s, ← pick types]); return .run (check y s) :: (← more c)

def params : List (String × T) := [("a", .nat), ("b", .nat), ("i", .int), ("u", .u 8), ("w", .u 64), ("q", .bool), ("c", .chr), ("s", .str), ("l0", .list),
  ("xs", .arr), ("o", .opt), ("so", .some), ("pr", .pair), ("r", .record), ("k", .plain), ("h", .shape)]
/-- Functions of the host: of one number, and of two. The last two give what they shouldn't. -/
def host : Nat → List Val → Option Val
  | 0, [.int n] => some (.int (n * n + 1)) | 1, [.int n] => some (.int (n / 2)) | 4, [.int n] => some (.int (3 - n))
  | 2, [.int n, .int m] => some (.bool (n < m)) | 3, [.int n, .int m] => some (.bool ((n + m) % 2 == 0)) | 5, [.int n, .int _] => some (.int n) | _, _ => none

/-- A method with the parameters `ps`, and two of the host's. -/
def method (name : String) (ps : List String) (body : List S) : Fun := ⟨name, (ps ++ ["f", "g"]).map (·, ""), body⟩
/-- A loop over a list, that gathers a `t`. One with a condition that Ruby knows the answer of isn't written (`spins`): another is made. -/
partial def loopFn (name : String) (t : T) : G Fun := do
  let c : Ctx := { vars := ("l", .list) :: ("acc", t) :: params }
  let lets ← params.mapM fun (x, t) => return .set x (tree (← value t))
  let l := v "l"; let on : S := .set "l" (field l "tail")
  let skip ← if (← upto 2) == 0 then pure [S.ifS (← expr c 2 .bool) [on, .cont] []] else pure []
  let f := method name ["l", "acc"] [.loop (.ifS (.isNull l) [.ret (v "acc")] [] :: lets ++ .set "a" (field l "head") :: skip ++ [.set "acc" (← expr c 2 t), on])]
  if f.body.any (spins false) then loopFn name t else return f

def types_ : List RbItem :=
  let a := v "a"; let s := v "s"; let r := v "r"; let w := v "w"
  [.cls { name := "Rec", fields := ["a", "s"], inits := [check a .nat (.str "Rec#a"), check s .str (.str "Rec#s")], copies := true }, .enum [] "Plain" plains,
   .union [] "Shape" [{ name := "Dot", of := some "Shape" }, { name := "Circle", of := some "Shape", fields := ["r"], inits := [check r (.u 64) (.str "Circle#r")] },
     { name := "Box", of := some "Shape", fields := ["w", "h"], inits := [check w .nat (.str "Box#w"), v "h"] }]]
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
    "\"#{chars.map { |c| { "#" => "\\#", "\"" => "\\\"", "\\" => "\\\\", "\n" => "\\n", "\t" => "\\t" }[c] || (c.ord.between?(32, 126) ? c : "\\u{#{c.ord.to_s(16)}}") }.join}\""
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
def chosen : List (List S) :=
  let a := v "a"; let b := v "b"; let r := v "r"; let x := X.str "x"; let node (es : List X) : X := .new "Rt::Node" es
  let get (f : String) (t : T) : X := check (field (v "v") f) t
  [[.ret (.arr [.isA a ["::Integer"] none, .isA (v "s") ["::String"] none, .isA (v "xs") ["::Array"] none, .isA (v "f") ["::Proc"] none, .isA (v "q") ["::Integer"] none])],
  [.switch (v "s") [([.sym "a"], none, [.ret a]), ([.str "a"], none, [.ret b])] (some [.ret (n 0)])],
  [.ret (call_ "Rt.all" [.arr [r, r], .cls "Rec", x])],
  [.ret (.bin "+" (.arr [a]) (.arr [n 1, n 2]))],
  [.ret (block "Rt.array_of" (v "xs") (check (v "v") .nat) [x])],
  [.set "m" (node [n 2, a, v "s", node [n 1, b, v "s", nil_, nil_], nil_]),
    .set "n" (block "Rt.map_of" (v "m") (.arr [get "size" .nat, get "key" .nat, get "val" .str]) [.str "m", x]), .ret (field (v "n") "key")],
  [.ret (block "Rt.map_of" nil_ (get "size" .nat) [.str "m", x])],
  -- (and some that would show what is wrong with a model: `blind`)
  [.ret (.call (.mem r "with") [.kw "b" (n 1)])],
  [.ret (.bin "<" (call_ "Rt.str" [.new "Rt::Cons" [num (-1), nil_]]) (.str "a"))],
  [.ret (.bin "<" (call_ "Rt.str" [.new "Rt::Cons" [n 0, nil_]]) (.str "a"))],
  [.ret (.bin "^" (num (-5)) (n 3))],
  [.ret (.bin ">>" (num (-5)) (n 1))],
  [.ret (.bin ">>" a (n 0))],
  [.set "i" (num (-5)), .ret (field (v "i") "to_s")],
  [.ret (call_ "Rt.char" [n 0, x])],
  [.ret (call_ "Rt.char" [num (-1), x])],
  [.ret (call_ "Rt.char" [.str "a", x])],
  [.ret (call_ "Rt.arr_slice" [.arr [n 1, n 2, n 3], num (-1), n 2])],
  [.ret (call_ "Rt.unsigned" [n 0, n 0, x])],
  [.ret (call_ "Rt.unsigned" [.str "a", n 8, x])]]
/-- The faults that no program can show, and why: of the model that three languages share, and of this one's own. -/
def blindRun : List (String × String) := [
  ("isLabel: (a = b), turned around", "a `when` is of classes, symbols and strings (RbSyntax.lean)"),
  ("isCase: isLabel v u, arguments 1 and 2 changed for each other", "it is the same question"),
  ("isCase: false, true", "a `when` is of classes, symbols and strings (RbSyntax.lean)"),
  ("eval: held v, its argument alone", "a variable is there when it has a value"),
  ("eval: Dy.slice v i, arguments 1 and 2 changed for each other", "Ruby's is rt.rb's `arr_slice`"),
  ("stmt: .next ((x, .unset) :: ρ), .cont", "a variable is there when it has a value"),
  ("stmt: ts.any (isOf M v), turned around", "`is_a?` gives no name")]
def blind : List (String × String) := [
  ("fn: a < 0, ≤", "0 is given for 0 in both ways"),
  ("fn: 0, 1", "0 is given for 0 in both ways")]
/-- The branches of the shared evaluator that nothing here can take, and why. -/
def neverRun : List (String × String) := [
  ("isLabel: decide (a = b)", "a `when` is of classes, symbols and strings (RbSyntax.lean)"),
  ("isCase: false", "a `when` is of classes, symbols and strings (RbSyntax.lean)"),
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
def refused : List (List S) := [[.ret (call_ "f" [v "a"])], [.switch (v "a") [([n 1], none, [.ret (n 10)])] (some [.ret (n 20)])]]
/-- The file that has these in its module. -/
def fileOf (items : List RbItem) (fns : List Fun) : RbFile := { modules := ["M"], items, fns := fns.map ([], ·) }

def main (args : List String) : IO UInt32 := do
  let n := (args.head?.bind String.toNat?).getD Small.Cover.programs
  let mut g := mkStdGen ((args[1]?.bind String.toNat?).getD 1)
  let mut methods : List Fun := []
  let mut tries : Array (Nat × List (List Val × List Nat)) := #[]
  let named (i : Nat) := method s!"f{i}" (params.map (·.1))
  for i in List.range n do
    let make : G (List Fun × List (List Val × List Nat)) := do
      let t ← pick types; let s ← pick types
      let loops ← [t, s].zipIdx.mapM fun (t, k) => return (s!"l{i}_{k}", ← loopFn s!"l{i}_{k}" t, t)
      let b ← body { vars := params, loops := loops.map fun (n, _, t) => (n, t) } 4 t
      return (loops.map (·.2.1) ++ [named i b], ← (List.range 8).mapM fun _ => return (← params.mapM (value ·.2), [← pick [0, 1, 0, 1, 4], ← pick [2, 3, 2, 3, 5]]))
    let ((fns, argss), g') := make.run g
    g := g'
    methods := methods ++ fns
    tries := tries.push (i, argss)
  for (b, i) in chosen.zipIdx n do
    let (argss, g') := ((List.range 12).mapM fun _ => return (← params.mapM (value ·.2), [0, 2]) : G (List (List Val × List Nat))).run g
    g := g'
    methods := methods ++ [named i b]
    tries := tries.push (i, argss)
  for b in refused do
    let file := fileOf [] [⟨"m", [("a", ""), ("f", "")], b⟩]
    if file.odd.isEmpty then
      let f := File.read ⟨"", file.parts⟩ "rt" []
      if let some v := call 400 ⟨f.fns, Tree.rtClasses ++ f.classes, host⟩ "m" [.int 1, .fn 0] then IO.eprintln s!"the model gives {repr v} for {b.flatMap S.lines}"; return 1
  let file := fileOf types_ methods
  unless file.odd.isEmpty do IO.eprintln s!"not written, for {file.odd}"; return 1
  let f := File.read ⟨"", file.parts⟩ "rt" []
  unless f.not.isEmpty do IO.eprintln s!"{f.not}"; return 1
  IO.println (file.text ++ check_)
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
