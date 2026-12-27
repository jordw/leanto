import LeantoFiles.Ruby
import Leanto.Backend.Dyn.Rt
import Leanto.Backend.Ruby.RbRuntime
import Leanto.Backend.Ruby.RbRead
/-!
# rt.rb, read, and what it does

`rtText` is the runtime that gen writes beside generated code, and `rt` its functions, as `functions` reads them from that text when
this file is built. The theorems (RbRtProof.lean) are about `rt`. What those functions do is Dyn/Rt.lean's to say, with what is
Ruby's own (`rbLib`). Trusted: that Ruby does this.

* An array has a tuple's values. A string is one of UTF-8 that is valid.
* What `refuse` is given, the text of an error, isn't read; that it raises is all that is said.
* A block is a function that is given last, as `&`; `yield` calls it, and `xs.each(&)` calls it on each.
* `(i -= 1) >= 0`, after `while`, is that `i` is made less before each time that the test is asked.
-/
namespace Leanto.Backend.Ruby.Rt
open Lean Check.Read
open Leanto.Backend.Dyn (Val Env clsVal)
open Leanto.Backend.Dyn.Rt

/-- The runtime, as gen writes it. -/
def rtText : String := LeantoFiles.Ruby.rt

/-! ## Reading -/

def lang : Lang := { Read.lang with
  unused := Read.lang.unused.filter fun s => !["<<", "-="].contains s
  asks := ["nil", "is_a", "zero", "negative", "empty", "include", "all", "valid_encoding"] }
/-- `Cons` is `Rt::Cons` elsewhere. -/
def ownCls (c : String) : String := if c.startsWith "::" then c else "Rt::" ++ c
def grammar : Grammar := { Read.grammar with
  primary self := do
    -- the block, given on
    if (← isSym "&") && (← isSym ")" 1) then skip1; return .id "&"
    match ← Read.grammar.primary self with | .cls c => return .cls (ownCls c) | e => return e
  suffix self a := do
    if (← isSym ".") && (← isWord "is_a?" 1) then
      skip1; skip1
      match ← parts (self 0) ")" with
      | [.cls c] => return some (.isA a [c] none)
      | [.id t] => return some (.call (.mem a "is_a?") [.id t])
      | _ => fail "expected one class"
    -- (a method whose name ends so)
    if (← isSym "[") && !(← tok).space then
      match ← parts (self 0) "]" with | [i] => return some (.idx a i) | [i, n] => return some (.slice a i n) | _ => fail "expected an index, or a start and a length"
    Read.grammar.suffix self a }

/-- A statement, or two where one has `if`, `unless` or `while` after it. -/
def after (s : St) : R (List St) := do
  if ← isWord "if" then skip1; return [.ifS (← expr grammar) [s] []]
  if ← isWord "unless" then skip1; return [.ifS (.un "!" (← expr grammar)) [s] []]
  if ← isWord "while" then
    skip1
    unless ← isSym "(" do fail "expected (i -= 1)"
    let less ← inside do
      skip1
      let i ← ident grammar
      eat "-="
      let .int 1 _ ← peek | fail "expected 1"
      skip1; eat ")"
      return i
    eat ">="
    let first := St.set less (.bin "-" (.id less) (.int 1))
    return [first, .whileS (.bin ">=" (.id less) (← expr grammar 5)) [s, first]]
  return [s]
mutual
partial def block (acc : List St := []) : R (List St) := do
  if (← tok).w == .word "end" || (← tok).w == .eof then return acc
  line
  block (acc ++ (← stmt))
partial def stmt : R (List St) := do
  match ← peek with
  | .word "return" => skip1; after (.ret (← expr grammar))
  | .word "yield" => skip1; return [.run (.call (.id "&") [← expr grammar])]
  | .word "until" => skip1; let q ← expr grammar; let b ← block; line; eatWord "end"; return [.whileS (.un "!" q) b]
  | .word x =>
    if ← isSym "=" 1 then discard <| ident grammar; skip1; return ← after (.set x (← expr grammar))
    if ← isSym "<<" 1 then discard <| ident grammar; skip1; return ← after (.push x (← expr grammar))
    match ← expr grammar with
    | .idx (.id y) i => if ← isSym "=" then skip1; return [.setAt y i (← expr grammar)] else fail "expected ="
    | .call (.mem e "each") [.id "&"] => return [.forS "each" e [.run (.call (.id "&") [.id "each"])]]
    | e => after (.run e)
  | _ => after (.run (← expr grammar))
end
/-- What a function ends with is what it returns. -/
def result (b : List St) : List St := match b.reverse with | .run e :: r => (St.ret e :: r).reverse | _ => b
def func : R Func := do
  line
  eatWord "def"
  let name ← ident grammar
  let ps ← if ← isSym "(" then parts (do if ← isSym "&" then skip1; return "&" else ident grammar) ")" else pure []
  -- a method that yields is given a block, whether it says so or not
  let ps := if (← get).toks.any (·.w == .word "yield") && !ps.contains "&" then ps ++ ["&"] else ps
  unless ps.eraseDups.length == ps.length do fail "expected other names"
  if ← isSym "=" then
    skip1
    let e ← expr grammar
    unless (← tok).w == .eof do fail "expected the end"
    return ⟨name, ps, none, [.ret e]⟩
  let b ← block
  line; eatWord "end"
  unless (← tok).w == .eof do fail "expected the end"
  return ⟨name, ps, none, result b⟩

/-- `refuse(…)` without what it is given: up to the bracket that closes it. (The texts have as many of one as of the other.) -/
partial def noTexts (cs : List Char) : List Char :=
  let word := "refuse(".toList
  let rec skip : Nat → List Char → List Char
    | _, [] => [] | n, '(' :: r => skip (n + 1) r | n, ')' :: r => if n == 0 then r else skip (n - 1) r | n, _ :: r => skip n r
  match cs with
  | [] => []
  | c :: r => if word.isPrefixOf cs then "refuse()".toList ++ noTexts (skip 0 (cs.drop word.length)) else c :: noTexts r
/-- The lines between `from_` and `to`, `deep` further left, without comments. -/
def linesIn (from_ to : String) (deep : Nat) (text : String) : List String :=
  let ls := ((text.splitOn "\n").dropWhile (· != from_)).drop 1 |>.takeWhile (· != to)
  (ls.map fun l => ((l.drop deep).toString.splitOn " # ").headD "").filter fun l => !l.isEmpty && !l.trimAsciiStart.toString.startsWith "#"
/-- Each method, on its own: `def f = …` is one line, another goes on to its `end`. -/
partial def methods : List String → List String
  | [] => []
  | l :: ls =>
    let more := ls.takeWhile (·.startsWith " ")
    let rest := ls.drop more.length
    if !more.isEmpty && rest.head? == some "end" then "\n".intercalate (l :: more ++ ["end"]) :: methods (rest.drop 1) else l :: methods ls
/-- The functions of rt.rb that can be read, and why the others can't. -/
def functions (text : String) : List Func × List String :=
  (methods (linesIn "    class << self" "    end" 6 (String.ofList (noTexts text.toList)))).foldr (fun t (fs, no) => match Check.Read.run lang func t with
    | .ok f => (f :: fs, no) | .error e => (fs, s!"{(t.splitOn "\n").headD ""}: {e}" :: no)) ([], [])
/-- A class, by its name in generated code: what it is made with are its fields, and it says each of them. -/
def classIn (text name : String) : Except String Dyn.Cls := do
  let some first := (text.splitOn "\n").find? fun l => l == s!"    class {name}" || l == s!"    class {name} < Record" | throw s!"no class {name}"
  let ms := methods (linesIn first "    end" 6 text)
  let some new := ms.find? (·.startsWith "def initialize(") | throw s!"{name} is made with nothing"
  let ls := new.splitOn "\n"
  let ps := (((ls.headD "").drop "def initialize(".length).dropEnd 1).toString.splitOn ", "
  unless (ls.drop 1).dropLast == ps.map fun p => s!"  @{p} = {p}" do throw s!"{name} makes something of what it is given"
  unless ms.contains ("attr_reader " ++ ", ".intercalate (ps.map (":" ++ ·))) do throw s!"{name} doesn't say its fields"
  let copy := s!"def with({", ".intercalate (ps.map fun p => s!"{p}: @{p}")})\n  {name}.new({", ".intercalate ps})\nend"
  if ms.any (·.startsWith "def with") && !ms.contains copy then throw s!"{name}'s copy is another"
  return { name := "Rt::" ++ name, params := ps, inits := ps.map fun p => (p, .id p), copies := ms.contains copy }

/-! ## As a term -/

deriving instance ToExpr for Dyn.Cls

elab "rb_rt_classes" : term => do
  match ["Cons", "Some", "Node", "Set"].mapM (classIn rtText) with | .ok cs => return toExpr cs | .error e => throwError "rt.rb: {e}"
elab "rb_rt_functions" : term => do
  -- (that it raises is said of `refuse`)
  unless (methods (linesIn "    class << self" "    end" 6 rtText)).any (·.startsWith "def refuse(x, want, place)\n  raise ::ArgumentError, ") do throwError "rt.rb's refuse does something else"
  return toExpr (functions rtText).1
/-- `rb_rt_function "f"`: the function `f` of rt.rb, written out. -/
elab "rb_rt_function " n:str : term => do
  let some f := (functions rtText).1.find? (·.name == n.getString) | throwError "rt.rb has no function {n.getString} that can be read: {(functions rtText).2}"
  return toExpr f

/-- The functions of rt.rb. -/
def rt : List Func := rb_rt_functions
/-- Its classes. -/
@[reducible] def classes : List Dyn.Cls := rb_rt_classes

/-! ## What Ruby has -/

def ints? : List Val → Option (List Int) | [] => some [] | .int i :: vs => (ints? vs).map (i :: ·) | _ => none
/-- `==`; an object of another kind is no `true` or `false`, and of two classes it is asked whether they are one. -/
def binop (o : String) (a b : Val) : Option Val :=
  if o = "==" then match a, b with
    | .bool a, .bool b => some (.bool (a == b))
    | _, .bool _ => some (.bool false)
    | .data "class" [(a, .nil)], .data "class" [(b, .nil)] => some (.bool (a == b))
    | a, b => Model.binop o a b
  else Model.binop o a b
/-- A method that takes nothing. -/
def field (v : Val) (f : String) : Option Val := match v with
  | .int i =>
    if f = "zero?" then some (.bool (decide (i = 0))) else if f = "negative?" then some (.bool (decide (i < 0))) else if f = "abs" then some (.int (Correctness.Runtime.Ruby.HostRbAbs i))
    else if f = "bit_length" then (if 0 ≤ i then some (.int (Model.Runtime.HostRbBitLength i.toNat)) else none) else none
  | .str s =>
    if f = "codepoints" then some (.tup (s.toList.map fun c => .int c.toNat)) else if f = "encoding" then some (clsVal "::Encoding::UTF_8")
    else if f = "valid_encoding?" then some (.bool true) else none
  | .tup vs =>
    if f = "length" then some (.int vs.length) else if f = "empty?" then some (.bool vs.isEmpty) else if f = "dup" then some (.tup vs)
    else if f = "min" then (ints? vs).bind fun is => is.min?.map .int else none
  | .data _ fs => fs.lookup f
  | _ => none
/-- A method that takes something. `is`: whether a value is of a class. -/
def method (is : Val → String → Bool) (v : Val) (m : String) (vs : List Val) : Option (Out Val) := match m, v, vs with
  | "div", .int a, [.int b] => if b = 0 then none else some (.ok (.int (Correctness.Runtime.Ruby.HostRbFloorDiv a b)))
  | "is_a?", v, [c] => (Model.cls? c).map fun c => .ok (.bool (is v c))
  | "all?", .tup vs, [c] => (Model.cls? c).map fun c => .ok (.bool (vs.all (is · c)))
  | "include?", .tup vs, [.sym s] => (Model.syms? vs).map fun ss => .ok (.bool (ss.contains s))
  | "pack", .tup vs, [.str f] => if f = "U*" then (Model.chars? vs).map fun ns => .ok (.str (String.ofList (ns.map Char.ofNat))) else none
  | _, _, _ => none
/-- An index isn't negative, and is that of an element. -/
def setIn (l i v : Val) : Option Val := match l, i with | .tup vs, .int i => if 0 ≤ i ∧ i.toNat < vs.length then some (.tup (vs.set i.toNat v)) else none | _, _ => none
def pushIn (l v : Val) : Option Val := match l with | .tup vs => some (.tup (vs ++ [v])) | _ => none
/-- `xs[i, n]`: `n` elements from the one at `i`. -/
def slice : Val → Val → Val → Option Val
  | .tup vs, .int i, .int n => if 0 ≤ i ∧ i.toNat ≤ vs.length ∧ 0 ≤ n then some (.tup ((vs.drop i.toNat).take n.toNat)) else none | _, _, _ => none
def new (t : String) (vs : List Val) : Option Val := (classes.find? (·.name == t)).bind fun c => if c.params.length = vs.length then some (.data t (c.params.zip vs)) else none
/-- Ruby. -/
@[reducible] def rbLib (is : Val → String → Bool) : Lib where
  global := Model.global
  int k s := if s = "" then some (.int k) else none
  unop := Model.unop
  binop := binop
  field := field
  index := Model.index
  slice := slice
  isA := is
  builtin f _ := if f = "refuse" then some (.raised "ArgumentError") else none
  method := method is
  new := new
  arr := .tup
  mapped := .tup
  iter | .tup vs => some vs | _ => none
  setIn := setIn
  pushIn := pushIn

/-- rt.rb, given what class a value is of, and what the blocks that are passed to it answer. -/
def rtMod (is : Val → String → Bool) (h : Nat → List Val → Option Val) : Mod := ⟨rt, rbLib is, h⟩
end Leanto.Backend.Ruby.Rt
