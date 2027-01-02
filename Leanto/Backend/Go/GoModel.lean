import Leanto.Backend.Check.Read
import Leanto.Verification.Digits
/-!
# What Go means: the part of it that leanto writes

Trusted: that what Go's compiler makes does what `eval` says. A tree (Check/Read.lean; GoSyntax.lean says of which Go) runs here on values. What has no meaning
here (`none`) is a panic, or code that leanto doesn't write; nothing can be proved of it.

An expression changes nothing, so it is a value alone. Memory isn't here, for no memory changes that two values share:
* a structure is copied where it is given to a variable, and `x.f = e` changes the variable's own; of a pointer it means nothing
  here (Go would change what others see);
* `&` is written of a new structure alone, and nothing is ever written through a pointer;
* a slice's elements are never set, and rt.go's functions set those of a slice that they made. (chars.go does write where other
  lists look; GoRtChars.lean proves that they don't see it.)
What a host does to a slice that it gave, or got, is its own matter.

rt.go's `Nat`, `Int` and `Chars` are what they hold: numbers (Go.lean) and characters (GoRtChars.lean). Goroutines aren't written.

`n`, the fuel, bounds how deep a run goes.
-/
namespace Leanto.Backend.Go.Model
open Check.Read Leanto.Verification

inductive Val where
  | nat (n : Nat) | int (i : Int)
  /-- `uint8` to `uint64` -/
  | u (w n : Nat)
  /-- Go's `int`: an index -/
  | index (n : Nat)
  /-- a constant without a type; an operator gives it the type of its other side -/
  | lit (i : Int)
  | bool (b : Bool)
  /-- a `rune` -/
  | chr (n : Nat)
  | str (s : String)
  /-- `rt.Chars`: its runes -/
  | chars (cs : List Nat)
  /-- of a pointer: an empty list, option or map -/
  | nil
  /-- a pointer to a value that nobody changes -/
  | ptr (v : Val)
  /-- a slice -/
  | arr (vs : List Val)
  /-- a structure, whatever type it is held as; or a constant of an enumeration, by its name -/
  | data (t : String) (fs : List (String × Val))
  /-- a function that the host passed in -/
  | fn (k : Nat)
  /-- a variable that has no value yet -/
  | unset
  deriving Repr, Inhabited, BEq

abbrev Env := List (String × Val)
/-- How code ends. -/
inductive Ctl where
  | next (ρ : Env)
  | ret (v : Val)
  | cont (ρ : Env)
  deriving Repr, Inhabited

def set : Env → String → Val → Env
  | [], _, _ => []
  | (y, w) :: ρ, x, v => if y = x then (x, v) :: ρ else (y, w) :: set ρ x v
/-- What is left of `ρ'` where a block ends that began in `ρ`. -/
def pop (ρ ρ' : Env) : Env := ρ'.drop (ρ'.length - ρ.length)
def Ctl.leave (ρ : Env) : Ctl → Ctl | .next ρ' => .next (pop ρ ρ') | .cont ρ' => .cont (pop ρ ρ') | r => r
/-- Whether `x := e` is `_ = y`, of a variable `y`. -/
def mentions (ρ : Env) (x : String) : X → Bool | .id y => x == "_" && (ρ.lookup y).isSome | _ => false
theorem mentions_no {ρ : Env} {x : String} {e : X} (h : x ≠ "_") : mentions ρ x e = false := by cases e <;> simp [mentions, h]

/-! ## Operators and functions -/

/-- `v` as what a variable, a field or a function holds: a constant's type would be told by where it goes, which isn't here. -/
def held : Val → Option Val | .lit _ | .unset => none | v => some v
/-- `v`, if it is a constant, as `w`'s type has it. (The compiler refuses one that the type doesn't hold.) -/
def like (w v : Val) : Option Val := match v, w with
  | .lit i, .u w _ => if 0 ≤ i ∧ i < 2 ^ w then some (.u w i.toNat) else none
  | .lit i, .chr _ => if 0 ≤ i ∧ i < 2 ^ 31 then some (.chr i.toNat) else none
  | .lit _, _ => none
  | v, _ => some v
def plainEq (o : String) (eq : Bool) : Option Val :=
  if o = "==" then some (.bool eq) else if o = "!=" then some (.bool !eq) else none
def compare (o : String) (lt eq : Bool) : Option Val :=
  if o = "<" then some (.bool lt) else if o = "<=" then some (.bool (lt || eq))
  else if o = ">" then some (.bool !(lt || eq)) else if o = ">=" then some (.bool !lt) else plainEq o eq
def binop (o : String) (a b : Val) : Option Val := do
  match ← like b a, ← like a b with
  | .u v a, .u w b =>
    -- (a count may be of another type, and as large as it likes)
    if o = ">>" then some (.u v (a >>> b))
    else if v ≠ w then none
    else if o = "+" then some (.u w ((a + b) % 2 ^ w)) else if o = "-" then some (.u w (((a : Int) - b) % 2 ^ w).toNat)
    else if o = "*" then some (.u w (a * b % 2 ^ w))
    else if o = "^" then some (.u w (a ^^^ b)) else if o = "&" then some (.u w (a &&& b))
    else compare o (decide (a < b)) (decide (a = b))
  | .chr a, .chr b => compare o (decide (a < b)) (decide (a = b))
  | .str a, .str b => if o = "+" then some (.str (a ++ b)) else plainEq o (decide (a = b))
  -- `==` compares the parts of the two structures, which the same numbers share (Go.lean)
  | .nat a, .nat b => plainEq o (decide (a = b))
  | .int a, .int b => plainEq o (decide (a = b))
  | .bool a, .bool b => plainEq o (a == b)
  | .data p [], .data q [] => plainEq o (decide (p = q))
  | .nil, .nil => plainEq o true
  | .ptr _, .nil => plainEq o false
  | _, _ => none
def unop (o : String) (v : Val) : Option Val := match v with
  | .bool b => if o = "!" then some (.bool !b) else none
  | .lit i => if o = "-" then some (.lit (-i)) else none
  | .ptr v => if o = "*" then some v else none
  | _ => none

def width (t : String) : Option Nat :=
  if t = "uint8" then some 8 else if t = "uint16" then some 16 else if t = "uint32" then some 32 else if t = "uint64" then some 64 else none
/-- `uint8(v)` …, `rune(v)`. -/
def convert (t : String) (v : Val) : Option Val := match width t, v with
  | some w, .u _ n | some w, .chr n => some (.u w (n % 2 ^ w))
  | some w, .lit _ => like (.u w 0) v
  | none, .lit _ => if t = "rune" then like (.chr 0) v else none
  | _, _ => none
/-- A field, of a structure or of what a pointer points to. -/
def field (v : Val) (f : String) : Option Val := match v with
  | .data _ fs | .ptr (.data _ fs) => fs.lookup f
  | _ => none

/-- `rt.Cons` -/
def cons (x l : Val) : Val := .ptr (.data "rt.List" [("Head", x), ("Tail", l)])
/-- A list's elements. -/
def items : Val → Option (List Val)
  | .nil => some []
  | .ptr (.data "rt.List" [("Head", x), ("Tail", l)]) => (items l).map (x :: ·)
  | _ => none
def ofItems (xs : List Val) (rest : Val := .nil) : Val := xs.foldr cons rest
def runes : List Val → Option (List Nat)
  | [] => some []
  | .chr n :: vs => (runes vs).map (n :: ·)
  | _ => none
/-- The string of some runes, if they are characters: Go writes another character for one that isn't. -/
def text (cs : List Nat) : Option Val := if cs.all fun n => decide n.isValidChar then some (.str (String.ofList (cs.map Char.ofNat))) else none

/-- `v.m(…)`, of rt.go's types. -/
def method (v : Val) (m : String) (vs : List Val) : Option Val := match v, vs with
  | .nat a, [.nat b] =>
    if m = "Add" then some (.nat (a + b)) else if m = "Sub" then some (.nat (a - b)) else if m = "Mul" then some (.nat (a * b))
    else if m = "Div" then some (.nat (a / b)) else if m = "Mod" then some (.nat (a % b))
    else if m = "Lt" then some (.bool (decide (a < b))) else if m = "Le" then some (.bool (decide (a ≤ b))) else none
  | .int a, [.int b] =>
    if m = "Add" then some (.int (a + b)) else if m = "Sub" then some (.int (a - b)) else if m = "Mul" then some (.int (a * b))
    else if m = "Div" then some (.int (a / b)) else if m = "Mod" then some (.int (a % b))
    else if m = "Lt" then some (.bool (decide (a < b))) else if m = "Le" then some (.bool (decide (a ≤ b))) else none
  | .nat a, [] =>
    if m = "ToInt" then some (.int a) else if m = "String" then some (.str (Nat.repr a)) else if m = "Low64" then some (.u 64 (a % 2 ^ 64))
    -- (an index: it panics where the number is no `int`, and so would the slice, which can't have so many elements)
    else if m = "Int" then some (.index a) else none
  | .int a, [] => if m = "ToNat" then some (.nat a.toNat) else none
  | .chars cs, [] => if m = "IsEmpty" then some (.bool cs.isEmpty) else match cs with
    | [] => none
    | c :: cs => if m = "Head" then some (.chr c) else if m = "Tail" then some (.chars cs) else none
  | _, _ => none

/-- A function of rt.go, by its name after `rt.`. -/
def rt (f : String) (vs : List Val) : Option Val := match vs with
  | [.lit i] =>
    if f = "NatOf" then if 0 ≤ i ∧ i < 2 ^ 64 then some (.nat i.toNat) else none
    else if f = "IntOf" then if -(2 ^ 63) ≤ i ∧ i < 2 ^ 63 then some (.int i) else none else none
  | [.str s] =>
    if f = "NatFromString" then (decimal s.toList).map .nat else if f = "IntFromString" then (signed s.toList).map .int
    else if f = "StrChars" then some (.chars (s.toList.map (·.toNat))) else if f = "HostStr" then some (.str s) else if f = "IsStr" then some (.bool true) else one f (.str s)
  | [.nat n] => if f = "CharOfNat" then some (.chr (Char.ofNat n).toNat) else one f (.nat n)
  | [.u w n] => if f = "NatOf" then if w = 64 then some (.nat n) else none else one f (.u w n)
  | [.chr n] => if f = "HostChar" then if n.isValidChar then some (.chr n) else none else if f = "IsChar" ∧ n.isValidChar then some (.bool true) else one f (.chr n)
  | [.chars cs] =>
    if f = "StrOfChars" then text cs else if f = "ReverseChars" then some (.chars cs.reverse)
    else if f = "SliceOfChars" then some (.arr (cs.map .chr)) else one f (.chars cs)
  | [.arr xs] =>
    if f = "Len" then some (.nat xs.length) else if f = "ToList" then some (ofItems xs) else one f (.arr xs)
  | [v] =>
    if f = "OfList" then (items v).map .arr else if f = "Reverse" then (items v).map fun xs => ofItems xs.reverse else one f v
  | [a, b] =>
    if f = "Cons" then some (cons a b) else if f = "PairOf" then some (.data "rt.Pair" [("A", a), ("B", b)])
    else if f = "ReverseOnto" then (items a).map fun xs => ofItems xs.reverse b
    else match a, b with
    | .str a, .str b => if f = "StrLt" then some (.bool (decide (a < b))) else none
    | .chr c, .chars cs => if f = "ConsChar" then some (.chars (c :: cs)) else none
    | .chars a, .chars b => if f = "ReverseCharsOnto" then some (.chars (a.reverse ++ b)) else none
    | .arr xs, .arr ys => if f = "Append" then some (.arr (xs ++ ys)) else if f = "Push" then some (.arr (xs ++ [.arr ys])) else none
    | .arr xs, y => if f = "Push" then some (.arr (xs ++ [y])) else none
    | _, _ => none
  | [.arr xs, .nat i, x] =>
    if f = "Slice" then match x with | .nat j => some (.arr ((xs.drop i).take (j - i))) | _ => none
    else if f = "SetAt" ∧ i < xs.length then some (.arr (xs.set i x)) else none
  | _ => none
where
  /-- those of a value of any type -/
  one (f : String) (v : Val) : Option Val := if f = "Some" then some (.ptr v) else if f = "Same" then some v else none

/-- `T{f: v}` -/
def make (t : String) (fs : List (String × Val)) : Option Val :=
  if t = "rt.Chars" then if fs.isEmpty then some (.chars []) else none
  else if t = "[]" ∨ t.startsWith "[]" then if fs.isEmpty then some (.arr []) else none
  -- (a field that isn't written is its type's zero)
  else if t = "rt.Nat" ∨ t = "rt.Int" ∨ t = "rt.List" ∨ t = "rt.Pair" then none
  else some (.data t fs)
/-- A name that is no variable. -/
def global (x : String) : Option Val :=
  if x = "true" then some (.bool true) else if x = "false" then some (.bool false) else if x = "nil" then some .nil else some (.data x [])
/-- Whether `v` is of one of the types. -/
def isOf (v : Val) (ts : List String) : Option Bool := match v with | .data t _ => some (ts.contains t) | _ => none
/-- The type that a case is for. -/
def labelOf : X → Option String | .id t => some t | _ => none
/-- The case that a `switch` takes. -/
def caseOf (v : Val) : List (List X × Option String × List S) → Option (List S) → Option (List S)
  | [], d => d
  | (ls, _, b) :: cs, d => (isOf v (ls.filterMap labelOf)).bind fun is => if is then some b else caseOf v cs d

/-! ## Running -/

/-- What rt.go's functions give: a method of `v`, a function, and `rt.CharsOf` of some runes. -/
class RtGo where
  method : Val → String → List Val → Option Val
  rt : String → List Val → Option Val
  charsOf : List Val → Option Val
/-- As they are written above. (GoReal.lean has what the functions of the files in rt/ return.) -/
@[reducible] instance model : RtGo := ⟨method, rt, fun vs => (runes vs).map .chars⟩

/-- The functions of a file, and what those of the host give. -/
structure Module where
  fns : List Fun
  host : Nat → List Val → Option Val := fun _ _ => none

/-- What `Asked` is given: a function of the file. -/
def askedBy : List X → Option String | [.id g] => some g | _ => none

variable [R : RtGo]
mutual
def eval : Nat → Module → Env → X → Option Val
  | 0, _, _, _ => none
  | n + 1, M, ρ, e => match e with
    | .id x => match ρ.lookup x with | some v => held v | none => global x
    | .int k s => if s = "" then some (.lit k) else none
    | .chr c => some (.chr c)
    | .str s => some (.str s)
    | .un o e =>
      -- `&T{…}`: a new structure
      if o = "&" then match e with | .obj .. => (eval n M ρ e).map .ptr | _ => none
      else (eval n M ρ e).bind (unop o)
    | .bin o a b => (eval n M ρ a).bind fun v =>
      if o = "&&" then match v with | .bool true => eval n M ρ b | .bool false => some v | _ => none
      else if o = "||" then match v with | .bool false => eval n M ρ b | .bool true => some v | _ => none
      else (eval n M ρ b).bind (binop o v)
    | .mem e f => (eval n M ρ e).bind (field · f)
    | .idx a i => (eval n M ρ a).bind fun v => (eval n M ρ i).bind fun i => match v, i with
      | .arr xs, .index i => xs[i]?
      | .arr xs, .lit i => if 0 ≤ i then xs[i.toNat]? else none
      | _, _ => none
    | .obj t fs => (evals n M ρ (fs.map (·.2))).bind fun vs => (vs.mapM held).bind fun vs => make t ((fs.map (·.1)).zip vs)
    | .isA e ts none => (eval n M ρ e).bind fun v => (isOf v ts).map .bool
    -- `e.(T)`, which panics if it isn't
    | .cast t e => (eval n M ρ e).bind fun v => (isOf v [t]).bind fun is => if is then some v else none
    | .call (.mem e m) es =>
      -- `v.Asked(is)`: `is(v)`, or `true` with no question. So it is `true` where `is(v)` is, and what else it gives isn't said
      if m = "Asked" then (eval n M ρ e).bind fun v => match askedBy es with
        | some g => if (ρ.lookup g).isSome then none else (held v).bind fun v => (call n M g [v]).bind fun | .bool true => some (.bool true) | _ => none
        | none => none
      else (eval n M ρ e).bind fun v => (evals n M ρ es).bind fun vs => R.method v m vs
    | .call (.id f) es => match es with
      -- `rt.CharsOf(xs...)`
      | [.dots e] => (eval n M ρ e).bind fun v => match v with
        | .arr xs => if f = "rt.CharsOf" then R.charsOf xs else none
        | _ => none
      | es => (evals n M ρ es).bind fun vs => match ρ.lookup f with
        | some (.fn k) => (vs.mapM held).bind (M.host k)
        | some _ => none
        | none =>
          if (M.fns.find? (·.name == f)).isSome then (vs.mapM held).bind (call n M f)
          else if f = "rt.CharsOf" then R.charsOf vs
          else if f.startsWith "rt." then R.rt (f.drop 3).toString vs
          else match vs with | [v] => convert f v | _ => none
    | _ => none
def evals : Nat → Module → Env → List X → Option (List Val)
  | 0, _, _, _ => none
  | n + 1, M, ρ, es => match es with
    | [] => some []
    | e :: es => (eval n M ρ e).bind fun v => (evals n M ρ es).map (v :: ·)
def stmts : Nat → Module → Env → List S → Option Ctl
  | 0, _, _, _ => none
  | n + 1, M, ρ, ss => match ss with
    | [] => some (.next ρ)
    | s :: ss => match stmt n M ρ s with | some (.next ρ) => stmts n M ρ ss | r => r
def stmt : Nat → Module → Env → S → Option Ctl
  | 0, _, _, _ => none
  | n + 1, M, ρ, s => match s with
    -- `_ = y` does nothing, whatever `y` holds
    | .decl x _ (some e) => if mentions ρ x e then some (.next ρ) else (eval n M ρ e).bind held |>.map fun v => .next (if x = "_" then ρ else (x, v) :: ρ)
    -- (gen gives a variable a value before it is read; Go has its type's zero there)
    | .decl x _ none => some (.next ((x, .unset) :: ρ))
    | .set x e => (eval n M ρ e).bind held |>.bind fun v => if (ρ.lookup x).isSome then some (.next (set ρ x v)) else none
    | .setF x f e => (eval n M ρ e).bind held |>.bind fun v => match ρ.lookup x with
      | some (.data t fs) => if (fs.lookup f).isSome then some (.next (set ρ x (.data t (set fs f v)))) else none
      | _ => none
    | .ret e => (eval n M ρ e).bind held |>.map .ret
    | .cont => some (.cont ρ)
    | .block b => (stmts n M ρ b).map (Ctl.leave ρ)
    -- `if y, ok := e.(T); ok`
    | .ifS (.isA e ts (some y)) a b => (eval n M ρ e).bind fun v => (isOf v ts).bind fun is =>
      if is then (stmts n M ((y, v) :: ρ) a).map (Ctl.leave ρ) else (stmts n M ((y, .unset) :: ρ) b).map (Ctl.leave ρ)
    | .ifS q a b => (eval n M ρ q).bind fun v => match v with
      | .bool true => (stmts n M ρ a).map (Ctl.leave ρ) | .bool false => (stmts n M ρ b).map (Ctl.leave ρ) | _ => none
    | .switch e cs d => (eval n M ρ e).bind fun v => (caseOf v cs d).bind fun b => (stmts n M ρ b).map (Ctl.leave ρ)
    | .loop b => (loop n M ρ b).map .ret
    | .run _ | .brk | .whileS .. | .setAt .. => none
/-- `for { … }`, which only a `return` ends. -/
def loop : Nat → Module → Env → List S → Option Val
  | 0, _, _, _ => none
  | n + 1, M, ρ, b => match (stmts n M ρ b).map (Ctl.leave ρ) with
    | some (.ret v) => some v
    | some (.next ρ) | some (.cont ρ) => loop n M ρ b
    | none => none
def call : Nat → Module → String → List Val → Option Val
  | 0, _, _, _ => none
  | n + 1, M, f, vs => match M.fns.find? (·.name == f) with
    | none => none
    | some g =>
      if g.params.length ≠ vs.length then none
      else match stmts n M ((g.params.map (·.1)).zip vs).reverse g.body with
        | some (.ret v) => some v
        | _ => none
end

end Leanto.Backend.Go.Model
