import Leanto.Backend.Rust.RustRead
import Leanto.Verification.Digits
/-!
# What Rust means: the part of it that leanto writes

Trusted: that what rustc compiles does what `eval` says. A tree of RustRead.lean runs here on values. What has no meaning
here (`none`) is a panic, or code that leanto doesn't write; nothing can be proved of it.

A reference, a copy and the value are one: rustc sees to it that nobody changes what somebody else can see, and refuses
what is used after it was given away. rt.rs's types are what they hold: a `List` its elements (RustList.lean), an `Array`
its elements, `Nat` and `Int` their numbers (Rust.lean).

`n`, the fuel, bounds how deep a run goes.
-/
namespace Leanto.Backend.Rust.Model
open Read Leanto.Verification

inductive Val where
  | nat (n : Nat) | int (i : Int)
  /-- `u8` to `u64`; `usize` is `u 0` -/
  | u (w n : Nat)
  /-- a number whose type rustc finds; an operator gives it the type of its other side -/
  | lit (i : Int)
  | bool (b : Bool) | chr (n : Nat) | str (s : String) | unit
  | none | some (v : Val) | tuple (vs : List Val)
  | list (vs : List Val) | arr (vs : List Val)
  /-- an empty `rt::Map`; one that isn't is its `Node` -/
  | leaf
  /-- a structure, or a constructor of an enum, by its path -/
  | data (p : List String) (fs : List (String × Val))
  /-- a function that the host passed in -/
  | fn (k : Nat)
  deriving Repr, Inhabited, BEq

abbrev Env := List (String × Val)
/-- How code ends. -/
inductive Ctl where
  /-- with a value, and what the variables are then -/
  | val (v : Val) (ρ : Env)
  | ret (v : Val)
  | cont (ρ : Env)
  deriving Repr, Inhabited

def set : Env → String → Val → Env
  | [], _, _ => []
  | (y, w) :: ρ, x, v => if y = x then (x, v) :: ρ else (y, w) :: set ρ x v
/-- What is left of `ρ'` where a block ends that began in `ρ`. -/
def pop (ρ ρ' : Env) : Env := ρ'.drop (ρ'.length - ρ.length)
def Ctl.leave (ρ : Env) : Ctl → Ctl
  | .val v ρ' => .val v (pop ρ ρ') | .cont ρ' => .cont (pop ρ ρ') | r => r
/-- What comes after a value. -/
def next (r : Option Ctl) (k : Val → Env → Option Ctl) : Option Ctl := match r with
  | .some (.val v ρ) => k v ρ | r => r

/-! ## Operators and functions -/

/-- `v`, if it is a literal, as `w`'s type has it. (`Nat` and `Int` have operators for a `u64` and an `i64`; rustc refuses a
literal that its type doesn't hold.) -/
def like (w v : Val) : Option Val := match v, w with
  | .lit i, .nat _ => if 0 ≤ i ∧ i < 2 ^ 64 then .some (.nat i.toNat) else Option.none
  | .lit i, .int _ => if -(2 ^ 63) ≤ i ∧ i < 2 ^ 63 then .some (.int i) else Option.none
  | .lit i, .u w _ => if 0 ≤ i ∧ i < 2 ^ (if w = 0 then 64 else w) then .some (.u w i.toNat) else Option.none
  | .lit _, _ => Option.none
  | v, _ => .some v
def compare (o : String) (lt eq : Bool) : Option Val :=
  if o = "==" then .some (.bool eq) else if o = "!=" then .some (.bool !eq)
  else if o = "<" then .some (.bool lt) else if o = "<=" then .some (.bool (lt || eq))
  else if o = ">" then .some (.bool !(lt || eq)) else if o = ">=" then .some (.bool !lt) else Option.none
/-- `==` and `!=` of an enum's constructors without fields. -/
def plainEq (o : String) (eq : Bool) : Option Val :=
  if o = "==" then .some (.bool eq) else if o = "!=" then .some (.bool !eq) else Option.none
def binop (o : String) (a b : Val) : Option Val := do
  match ← like b a, ← like a b with
  | .nat a, .nat b =>
    if o = "+" then .some (.nat (a + b)) else if o = "-" then .some (.nat (a - b)) else if o = "*" then .some (.nat (a * b))
    else if o = "/" then .some (.nat (a / b)) else if o = "%" then .some (.nat (a % b)) else compare o (decide (a < b)) (decide (a = b))
  | .int a, .int b =>
    if o = "+" then .some (.int (a + b)) else if o = "-" then .some (.int (a - b)) else if o = "*" then .some (.int (a * b))
    else if o = "/" then .some (.int (a / b)) else if o = "%" then .some (.int (a % b)) else compare o (decide (a < b)) (decide (a = b))
  | .u v a, .u w b =>
    if v ≠ w then Option.none
    else if o = "^" then .some (.u w (a ^^^ b)) else if o = "&" then .some (.u w (a &&& b))
    -- (one that is too far panics, or wraps, as it was compiled)
    else if o = ">>" then if b < w then .some (.u w (a >>> b)) else Option.none
    else compare o (decide (a < b)) (decide (a = b))
  | .chr a, .chr b => compare o (decide (a < b)) (decide (a = b))
  | .str a, .str b => if o = "+" then .some (.str (a ++ b)) else plainEq o (decide (a = b))
  | .bool a, .bool b => plainEq o (a == b)
  | .data p [], .data q [] => plainEq o (decide (p = q))
  | _, _ => Option.none

def unop (o : String) (v : Val) : Option Val :=
  if o = "&" ∨ o = "*" ∨ o = arcNew then .some v
  else match v with
  | .bool b => if o = "!" then .some (.bool !b) else Option.none
  | .lit i => if o = "-" then .some (.lit (-i)) else Option.none
  | _ => Option.none
def width (t : String) : Option Nat :=
  if t = "u8" then .some 8 else if t = "u16" then .some 16 else if t = "u32" then .some 32 else if t = "u64" then .some 64 else Option.none
def cast (v : Val) (t : String) : Option Val := do
  let w ← width t
  match v with
  | .u _ n | .chr n => .some (.u w (n % 2 ^ w))
  | _ => Option.none
/-- `to_u8_wrapping` … -/
def wrapping (m : String) : Option Nat :=
  if m = "to_u8_wrapping" then .some 8 else if m = "to_u16_wrapping" then .some 16 else if m = "to_u32_wrapping" then .some 32
  else if m = "to_u64_wrapping" then .some 64 else Option.none

def method (v : Val) (m : String) (vs : List Val) : Option Val :=
  if vs.isEmpty ∧ (m = "clone" ∨ m = "as_ref" ∨ m = "to_owned") then .some v else
  match v, vs with
  | .str s, [] => if m = "to_string" then .some v else if m = "is_empty" then .some (.bool s.isEmpty) else Option.none
  | .nat n, [] => if m = "to_string" then .some (.str (Nat.repr n)) else (wrapping m).map fun w => .u w (n % 2 ^ w)
  | .int i, [] => if m = "to_nat" then .some (.nat i.toNat) else Option.none
  | .u w a, [b] => match like v b with
    | .some (.u w' b) =>
      if w ≠ w' then Option.none
      else if m = "wrapping_add" then .some (.u w ((a + b) % 2 ^ w)) else if m = "wrapping_sub" then .some (.u w (((a : Int) - b) % 2 ^ w).toNat)
      else if m = "wrapping_mul" then .some (.u w (a * b % 2 ^ w)) else Option.none
    | _ => Option.none
  | .list xs, [] => if m = "is_empty" then .some (.bool xs.isEmpty) else match xs with
    | [] => Option.none
    | x :: t => if m = "head" then .some x else if m = "tail" then .some (.list t) else Option.none
  | .list xs, [.lit i] =>
    if m = "nth" then if 0 ≤ i then xs[i.toNat]? else Option.none
    else if m = "ends_at" then if 0 ≤ i then .some (.bool xs[i.toNat]?.isNone) else Option.none else Option.none
  | .arr xs, [] => if m = "size" then .some (.nat xs.length) else if m = "to_vec" then .some v else Option.none
  | .none, [] => if m = "is_none" then .some (.bool true) else if m = "is_some" then .some (.bool false) else Option.none
  | .some v, [] => if m = "is_none" then .some (.bool false) else if m = "is_some" then .some (.bool true) else if m = "unwrap" then .some v else Option.none
  | .leaf, [] => if m = "is_empty" then .some (.bool true) else Option.none
  | .data p _, [] => if p = ["rt", "Node"] then if m = "is_empty" then .some (.bool false) else if m = "node" then .some v else Option.none else Option.none
  | _, _ => Option.none

/-- `a.f`; `a.0` of a tuple. -/
def field (v : Val) (f : String) : Option Val := match v with
  | .data _ fs => fs.lookup f
  | .tuple vs => f.toNat?.bind (vs[·]?)
  | _ => Option.none
/-- `T { f: v, ..e }`: the fields of `e`, some with other values. -/
def update (fs : List (String × Val)) (new : List (String × Val)) : List (String × Val) := fs.map fun (f, v) => (f, (new.lookup f).getD v)

/-- The characters of a list. -/
def chars : List Val → Option (List Char)
  | [] => .some []
  | .chr n :: vs => if n.isValidChar then (chars vs).map (Char.ofNat n :: ·) else Option.none
  | _ => Option.none
/-- A function of rt.rs. -/
def rt (f : String) (vs : List Val) : Option Val := match vs with
  | [.str a, .str b] => if f = "str_lt" then .some (.bool (decide (a < b))) else Option.none
  | [.str s] => if f = "chars" then .some (.list (s.toList.map (.chr ·.toNat))) else Option.none
  | [.nat n] =>
    if f = "char_of_nat" then .some (.chr (Char.ofNat n).toNat)
    -- (one that is too large for a `usize` is beyond every array, for none has so many elements)
    else if f = "index" then .some (.u 0 n) else Option.none
  | [.list xs] =>
    if f = "string" then (chars xs).map fun cs => .str (String.ofList cs)
    else if f = "array" then .some (.arr xs) else if f = "reverse" then .some (.list xs.reverse) else Option.none
  | [.arr xs] => if f = "list_of" then .some (.list xs) else if f = "into_vec" then .some (.arr xs) else Option.none
  | [.list xs, .list ys] => if f = "reverse_onto" then .some (.list (xs.reverse ++ ys)) else if f = "cons" then .some (.list (.list xs :: ys)) else Option.none
  | [x, .list xs] => if f = "cons" then .some (.list (x :: xs)) else Option.none
  | [.arr xs, .arr ys] => if f = "append" then .some (.arr (xs ++ ys)) else if f = "push" then .some (.arr (ys ++ [.arr xs])) else Option.none
  | [x, .arr xs] => if f = "push" then .some (.arr (xs ++ [x])) else Option.none
  | [.nat i, x, .arr xs] => if f = "set" ∧ i < xs.length then .some (.arr (xs.set i x)) else Option.none
  | [.arr xs, .nat i, .nat j] => if f = "slice" then .some (.arr ((xs.drop i).take (j - i))) else Option.none
  | [s, k, v, l, r] => if f = "node" then .some (.data ["rt", "Node"] [("size", s), ("key", k), ("val", v), ("left", l), ("right", r)]) else Option.none
  | _ => Option.none
/-- `T::f(…)`, but for functions of the file. -/
def static (p : List String) (vs : List Val) : Option Val := match p, vs with
  | [f], [v] => if f = "Some" then .some (.some v) else Option.none
  | [t, f], [v] =>
    if f = "from" then match v with
      | .nat n => if t = "Int" then .some (.int n) else Option.none
      | .u _ n => if t = "Nat" then .some (.nat n) else Option.none
      | .lit i => if t = "Nat" then like (.nat 0) v else if t = "Int" then .some (.int i) else Option.none
      | _ => Option.none
    else if f = "lit" then match v with
      | .str s => if t = "Nat" then (decimal s.toList).map .nat else if t = "Int" then (signed s.toList).map .int else Option.none
      | _ => Option.none
    else if t = "rt" then rt f vs else Option.none
  | [t, f], vs => if t = "rt" then rt f vs else Option.none
  -- (the host's vector is an array here: its elements)
  | [r, t, f], [.arr xs] => if r = "rt" ∧ t = "Array" ∧ f = "from" then .some (.arr xs) else Option.none
  | [r, t, f], [] => if r = "rt" ∧ f = "new" then
      if t = "List" then .some (.list []) else if t = "Map" then .some .leaf else if t = "Array" then .some (.arr []) else Option.none
    else Option.none
  | _, _ => Option.none
/-- A name that is no variable. -/
def global (p : List String) : Option Val := match p with
  | [x] => if x = "true" then .some (.bool true) else if x = "false" then .some (.bool false) else if x = "None" then .some .none else .some (.data p [])
  | [t, k] => if k = "ZERO" ∧ t = "Nat" then .some (.nat 0) else if k = "ZERO" ∧ t = "Int" then .some (.int 0) else .some (.data p [])
  | _ => Option.none

/-- Whether `v` is as `p` says, and the names that this gives. -/
def Pat.run (v : Val) : Pat → Option (Option Env)
  | .wild => .some (.some [])
  | .path p => match v with
    | .none => if p = ["None"] then .some (.some []) else Option.none
    | .some _ => if p = ["None"] then .some Option.none else Option.none
    | .data q _ => .some (if p = q then .some [] else Option.none)
    | _ => Option.none
  | .struct p fs _ => match v with
    | .data q vs => if p = q then (fs.mapM (m := Option) fun (f, x) => (vs.lookup f).map fun v => (x, v)).map Option.some else .some Option.none
    | _ => Option.none
  | .tuple p x => if p ≠ ["Some"] then Option.none else match v with
    | .some v => .some (.some (match (x : Option String) with | .some x => [(x, v)] | Option.none => []))
    | .none => .some Option.none
    | _ => Option.none
/-- The first of some patterns that `v` is as. -/
def anyPat (v : Val) : List Pat → Option (Option Env)
  | [] => .some Option.none
  | p :: ps => match Pat.run v p with
    | .some Option.none => anyPat v ps
    | r => r
/-- The arm that a `match` takes, and its names. -/
def armOf (v : Val) : List (List Pat × RE) → Option (Env × RE)
  | [] => Option.none
  | (ps, e) :: arms => match anyPat v ps with
    | .some (.some new) => .some (new, e)
    | .some Option.none => armOf v arms
    | Option.none => Option.none

/-! ## Running -/

/-- What rt.rs and num.rs give: an operator, a method, a function, a constant, and the elements that `xs[i]` looks in. (And what
Rust's own operators, methods and functions give, of its own types.) -/
class RtRust where
  binop : String → Val → Val → Option Val
  method : Val → String → List Val → Option Val
  static : List String → List Val → Option Val
  global : List String → Option Val
  items : List Val → Option (List Val)
/-- As they are written above. (RustReal.lean has what the functions of the files return.) -/
@[reducible] instance model : RtRust := ⟨binop, method, static, global, .some⟩

/-- The functions of a file, and what those of the host give. -/
structure Module where
  fns : List Fn
  host : Nat → List Val → Option Val := fun _ _ => Option.none

/-- The type of numbers that `let` says, if it says one. -/
def number : Option Ast.Ty → String
  | .some (.app [t] []) => if ["u8", "u16", "u32", "u64", "Nat", "Int"].contains t then t else ""
  | _ => ""
/-- `let x: T = e;` gives a literal its type. -/
def typed (ty : Option Ast.Ty) (v : Val) : Option Val := match v with
  | .lit _ => match width (number ty) with
    | .some w => like (.u w 0) v
    | Option.none => if number ty = "Nat" ∨ number ty = "Int" then Option.none else .some v
  | v => .some v
theorem typed_none (v : Val) : typed Option.none v = .some v := by cases v <;> simp [typed, number, width]

variable [R : RtRust]
mutual
def eval : Nat → Module → Env → RE → Option Ctl
  | 0, _, _, _ => Option.none
  | n + 1, M, ρ, e =>
    let one (r : Option Val) (ρ : Env) : Option Ctl := r.map (Ctl.val · ρ)
    match e with
    | .path p => match p with
      | [x] => match ρ.lookup x with | .some v => .some (.val v ρ) | Option.none => one (R.global p) ρ
      | _ => one (R.global p) ρ
    | .int k w => match w with
      | Option.none => .some (.val (.lit k) ρ)
      | .some w => if k < 2 ^ w then .some (.val (.u w k) ρ) else Option.none
    | .chr c => .some (.val (.chr c) ρ)
    | .str s => .some (.val (.str s) ρ)
    | .un o e => next (eval n M ρ e) fun v ρ => one (unop o v) ρ
    | .bin o a b => next (eval n M ρ a) fun v ρ =>
      if o = "&&" then match v with | .bool true => eval n M ρ b | .bool false => .some (.val v ρ) | _ => Option.none
      else if o = "||" then match v with | .bool false => eval n M ρ b | .bool true => .some (.val v ρ) | _ => Option.none
      else next (eval n M ρ b) fun w ρ => one (R.binop o v w) ρ
    | .cast e t => next (eval n M ρ e) fun v ρ => one (cast v t) ρ
    | .method e m es => next (eval n M ρ e) fun v ρ => (evals n M ρ es).bind fun (vs, ρ) => one (R.method v m vs) ρ
    | .field e f => next (eval n M ρ e) fun v ρ => one (field v f) ρ
    | .index a i => next (eval n M ρ a) fun v ρ => next (eval n M ρ i) fun i ρ => match v, like (.u 0 0) i with
      | .arr xs, .some (.u 0 i) => (R.items xs).bind fun xs => one xs[i]? ρ
      | _, _ => Option.none
    | .tuple es => (evals n M ρ es).bind fun (vs, ρ) => .some (.val (.tuple vs) ρ)
    | .struct p fs base => (evals n M ρ (fs.map (·.2))).bind fun (vs, ρ) =>
      let new := (fs.map (·.1)).zip vs
      match base with
      | Option.none => .some (.val (.data p new) ρ)
      | .some b => next (eval n M ρ b) fun v ρ => match v with
        | .data q old => if p = q then .some (.val (.data p (update old new)) ρ) else Option.none
        | _ => Option.none
    | .call f es => (evals n M ρ es).bind fun (vs, ρ') => match f with
      | .path [f] => match ρ.lookup f with
        | .some (.fn k) => one (M.host k vs) ρ'
        | .some _ => Option.none
        | Option.none => if (M.fns.find? (·.name == f)).isSome then one (call n M f vs) ρ' else one (R.static [f] vs) ρ'
      | .path p => one (R.static p vs) ρ'
      | _ => Option.none
    | .isMatch e ps => next (eval n M ρ e) fun v ρ => (anyPat v ps).bind fun r => .some (.val (.bool r.isSome) ρ)
    | .unreachable => Option.none
    | .ifE q a b => next (eval n M ρ q) fun v ρ => match v with
      | .bool true => block n M ρ a
      | .bool false => match b with | .some b => block n M ρ b | Option.none => .some (.val .unit ρ)
      | _ => Option.none
    | .ifLet p e a b => next (eval n M ρ e) fun v ρ => (Pat.run v p).bind fun
      | .some new => (block n M (new ++ ρ) a).map (Ctl.leave ρ ·)
      | Option.none => match b with | .some b => block n M ρ b | Option.none => .some (.val .unit ρ)
    | .matchE e arms => next (eval n M ρ e) fun v ρ => (armOf v arms).bind fun (new, e) => (eval n M (new ++ ρ) e).map (Ctl.leave ρ ·)
    | .block b => block n M ρ b
    | .ret e => next (eval n M ρ e) fun v _ => .some (.ret v)
    | .cont => .some (.cont ρ)
/-- Arguments, in order. (One that doesn't end with a value isn't written.) -/
def evals : Nat → Module → Env → List RE → Option (List Val × Env)
  | 0, _, _, _ => Option.none
  | n + 1, M, ρ, es => match es with
    | [] => .some ([], ρ)
    | e :: es => match eval n M ρ e with
      | .some (.val v ρ) => (evals n M ρ es).map fun (vs, ρ) => (v :: vs, ρ)
      | _ => Option.none
def block : Nat → Module → Env → B → Option Ctl
  | 0, _, _, _ => Option.none
  | n + 1, M, ρ, .mk ss last => (stmts n M ρ ss last).map (Ctl.leave ρ ·)
def stmts : Nat → Module → Env → List St → Option RE → Option Ctl
  | 0, _, _, _, _ => Option.none
  | n + 1, M, ρ, ss, last => match ss with
    | [] => match last with | .some e => eval n M ρ e | Option.none => .some (.val .unit ρ)
    | s :: ss => match s with
      | .letS x ty (.some e) => next (eval n M ρ e) fun v ρ => (typed ty v).bind fun v => stmts n M ((x, v) :: ρ) ss last
      -- (rustc sees to it that a variable has a value before it is read)
      | .letS x _ Option.none => stmts n M ((x, .unit) :: ρ) ss last
      | .letElse p e b => next (eval n M ρ e) fun v ρ => (Pat.run v p).bind fun
        | .some new => stmts n M (new ++ ρ) ss last
        | Option.none => match block n M ρ b with | .some (.val _ _) => Option.none | r => r
      | .assign x e => next (eval n M ρ e) fun v ρ => if (ρ.lookup x).isSome then stmts n M (set ρ x v) ss last else Option.none
      | .run e => next (eval n M ρ e) fun _ ρ => stmts n M ρ ss last
/-- `loop { … }`, which only a `return` ends. -/
def loop : Nat → Module → Env → B → Option Val
  | 0, _, _, _ => Option.none
  | n + 1, M, ρ, b => match block n M ρ b with
    | .some (.ret v) => .some v
    | .some (.val _ ρ) | .some (.cont ρ) => loop n M ρ b
    | Option.none => Option.none
def call : Nat → Module → String → List Val → Option Val
  | 0, _, _, _ => Option.none
  | n + 1, M, f, vs => match M.fns.find? (·.name == f) with
    | Option.none => Option.none
    | .some g =>
      if g.params.length ≠ vs.length then Option.none
      else if g.loop then loop n M (g.params.zip vs).reverse g.body
      else match block n M (g.params.zip vs).reverse g.body with
        | .some (.val v _) | .some (.ret v) => .some v
        | _ => Option.none
end

end Leanto.Backend.Rust.Model
