import Leanto.Backend.Check.Code
/-!
# What generated code means, in the languages whose variables have one scope

One model for the languages that read alike and whose expressions change nothing (Python, Ruby, Java): `eval` runs a tree of
Check/Code.lean on values. What differs, the operators and the functions of each runtime library, is a `Dy`, which each
language's own model gives.

Trusted: that a language's implementation does with the code what this says. What has no meaning here (`none`) is an exception, or
code that leanto doesn't write; nothing can be proved of it.

* No value ever changes: generated code sets no field and no element. So a value has no identity here.
* The variables of a function are one list, the last value of each first. No two variables of a function have one name, so where
  a name can be used isn't here (a compiler refuses it elsewhere, or it has no value there).
* To make an object runs what its class says of the fields: the checks that refuse a bad value.

`n`, the fuel, bounds how deep a run goes.
-/
namespace Leanto.Backend.Dyn
open Check.Code

inductive Val where
  /-- a whole number of any size -/
  | int (i : Int)
  /-- a number of `w` bits, by its bits -/
  | fix (w n : Nat)
  | bool (b : Bool)
  | str (s : String)
  | sym (s : String)
  /-- `None`, `nil`, `null` -/
  | nil
  /-- a tuple, or an array -/
  | tup (vs : List Val)
  /-- an object of the class `t` -/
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

def held : Val → Option Val | .unset => none | v => some v
/-- (Of anything else, nothing is said.) -/
def truth : Val → Option Val | .bool b => some (.bool b) | _ => none
def isNil : Val → Bool | .nil => true | _ => false

/-- What differs between the languages. -/
class Dy where
  /-- a name that is no variable -/
  global : String → Option Val
  /-- a number, and what is written after its digits -/
  int : Nat → String → Option Val
  unop : String → Val → Option Val
  binop : String → Val → Val → Option Val
  field : Val → String → Option Val
  index : Val → Val → Option Val
  slice : Val → Val → Val → Option Val
  /-- a function, of the runtime library or the language's own; it can ask whether a value is of a class -/
  fn : (Val → String → Bool) → String → List Val → Option Val
  method : Val → String → List Val → Option Val
  /-- the methods that call a function that the host passed in -/
  applies : String → Bool
  /-- the values that a function calls the function on that it is given -/
  parts : String → Val → Option (List Val)
  /-- what it makes of the results -/
  whole : String → Val → List Val → Option Val
  /-- whether a value that is no object of a declared class is of this one -/
  isA : Val → String → Bool
  cast : String → Val → Option Val
  /-- the value that a case is for, where it isn't for a class -/
  label : X → Option Val

/-- A class: `inits` says what each field gets of the arguments `params`; `checks` run on the new object, `self`. -/
structure Cls where
  name : String
  /-- what it is a kind of -/
  kinds : List String := []
  params : List String
  inits : List (String × X)
  checks : List S := []
  /-- it has the method `with`, which makes an object with other values for some of the fields -/
  copies : Bool := false
/-- What the files have, and what the functions of the host give. -/
structure Module where
  fns : List Fun
  classes : List Cls := []
  host : Nat → List Val → Option Val := fun _ _ => none

variable [Dy]
def Module.cls (M : Module) (t : String) : Option Cls := M.classes.find? (·.name == t)
/-- Whether `v` is of the class `t`. -/
def isOf (M : Module) (v : Val) (t : String) : Bool := match v with
  | .data u _ => u == t || ((M.cls u).map (·.kinds.contains t)).getD (Dy.isA v t)
  | v => Dy.isA v t
/-- A function that is written out where another is called: its variable, and what it returns. -/
def lambda : X → Option (String × X) | .obj "lambda" [(y, q)] => some (y, q) | _ => none
/-- Of arguments: a value, and a function that is written out. (What follows is the text of an error.) -/
def withFn : List X → Option (X × String × X) | x :: f :: _ => (lambda f).map (x, ·) | _ => none
/-- Arguments that all have names. -/
def kwargs : List X → Option (List (String × X))
  | [] => some [] | .kw f e :: es => (kwargs es).map ((f, e) :: ·) | _ => none
/-- What an object that has `fs` is made with, where `new` are its new values. -/
def renewed (ps : List String) (fs new : List (String × Val)) : Option (List Val) := ps.mapM fun p => (new.lookup p).or (fs.lookup p)
/-- A class, as a value. -/
def clsVal (c : String) : Val := .data "class" [(c, .nil)]
/-- Whether a value is the one that a case is for: a number, a string or a symbol. -/
def isLabel : Val → Val → Bool
  | .int a, .int b => decide (a = b) | .str a, .str b => decide (a = b) | .sym a, .sym b => decide (a = b) | _, _ => false
/-- The case that a `switch` takes. -/
def isCase (M : Module) (v : Val) : X → Bool
  | l => match Dy.label l, l with | some u, _ => isLabel v u | none, .cls t => isOf M v t | _, _ => false
def caseOf (M : Module) (v : Val) : List (List X × Option String × List S) → Option (List S) → Option (Option String × List S)
  | [], d => d.map (none, ·)
  | (ls, y, b) :: cs, d => if ls.any (isCase M v) then some (y, b) else caseOf M v cs d
def named (y : Option String) (v : Val) (ρ : Env) : Env := match y with | some y => (y, v) :: ρ | none => ρ

mutual
def eval : Nat → Module → Env → X → Option Val
  | 0, _, _, _ => none
  | n + 1, M, ρ, e => match e with
    | .id x => match ρ.lookup x with | some v => held v | none => Dy.global x
    | .int k s => Dy.int k s
    | .str s => some (.str s)
    | .sym s => some (.sym s)
    | .un o e => (eval n M ρ e).bind (Dy.unop o)
    | .bin o a b => (eval n M ρ a).bind fun v =>
      if o = "&&" then match v with | .bool true => (eval n M ρ b).bind truth | .bool false => some v | _ => none
      else if o = "||" then match v with | .bool false => (eval n M ρ b).bind truth | .bool true => some v | _ => none
      else (eval n M ρ b).bind (Dy.binop o v)
    | .cond q a b => (eval n M ρ q).bind fun v => match v with | .bool true => eval n M ρ a | .bool false => eval n M ρ b | _ => none
    | .mem e f => (eval n M ρ e).bind (Dy.field · f)
    | .idx a i => (eval n M ρ a).bind fun v => (eval n M ρ i).bind (Dy.index v)
    | .slice a i j => (eval n M ρ a).bind fun v => (eval n M ρ i).bind fun i => (eval n M ρ j).bind (Dy.slice v i)
    | .tup es | .arr es => (evals n M ρ es).map .tup
    | .isNull e => (eval n M ρ e).map fun v => .bool (isNil v)
    | .isA e ts none => (eval n M ρ e).map fun v => .bool (ts.any (isOf M v))
    | .cast t e => (eval n M ρ e).bind (Dy.cast t)
    | .new t es => (evals n M ρ es).bind (make n M t)
    | .cls c => some (clsVal c)
    -- `e.with(f: …)`
    | .call (.mem e "with") (.kw f x :: es) => (eval n M ρ e).bind fun v => (kwargs (.kw f x :: es)).bind fun ks => (evals n M ρ (ks.map (·.2))).bind fun us => match v with
      | .data t fs => (M.cls t).bind fun c => if c.copies && (ks.map (·.1)).all c.params.contains then (renewed c.params fs ((ks.map (·.1)).zip us)).bind (make n M t) else none
      | _ => none
    | .call (.mem e m) es => (eval n M ρ e).bind fun v => (evals n M ρ es).bind fun vs => match v with
      | .fn k => if Dy.applies m then M.host k vs else none
      | v => Dy.method v m vs
    | .call (.id f) es => match withFn es with
      | some (x, y, q) => (eval n M ρ x).bind fun v => (Dy.parts f v).bind fun us => (maps n M ρ y q us).bind (Dy.whole f v)
      | none => (evals n M ρ es).bind fun vs => match ρ.lookup f with
        | some (.fn k) => M.host k vs
        | some _ => none
        | none =>
          if (M.fns.find? (·.name == f)).isSome then call n M f vs
          else if (M.cls f).isSome then make n M f vs
          else Dy.fn (isOf M) f vs
    | _ => none
def evals : Nat → Module → Env → List X → Option (List Val)
  | 0, _, _, _ => none
  | n + 1, M, ρ, es => match es with
    | [] => some []
    -- `*xs`
    | .dots e :: es => (eval n M ρ e).bind fun v => match v with | .tup us => (evals n M ρ es).map (us ++ ·) | _ => none
    | e :: es => (eval n M ρ e).bind fun v => (evals n M ρ es).map (v :: ·)
/-- `q` of each, as `y`. -/
def maps : Nat → Module → Env → String → X → List Val → Option (List Val)
  | 0, _, _, _, _, _ => none
  | n + 1, M, ρ, y, q, vs => match vs with
    | [] => some []
    | v :: vs => (eval n M ((y, v) :: ρ) q).bind fun u => (maps n M ρ y q vs).map (u :: ·)
/-- An object of the class `t`, made with `vs`. -/
def make : Nat → Module → String → List Val → Option Val
  | 0, _, _, _ => none
  | n + 1, M, t, vs => (M.cls t).bind fun c =>
    if c.params.length ≠ vs.length then none else
    (evals n M (c.params.zip vs) (c.inits.map (·.2))).bind fun us =>
      let v := Val.data t ((c.inits.map (·.1)).zip us)
      match stmts n M [("self", v)] c.checks with | some (.next _) => some v | _ => none
def stmts : Nat → Module → Env → List S → Option Ctl
  | 0, _, _, _ => none
  | n + 1, M, ρ, ss => match ss with
    | [] => some (.next ρ)
    | s :: ss => match stmt n M ρ s with | some (.next ρ) => stmts n M ρ ss | r => r
def stmt : Nat → Module → Env → S → Option Ctl
  | 0, _, _, _ => none
  | n + 1, M, ρ, s => match s with
    | .decl x _ (some e) | .set x e => (eval n M ρ e).map fun v => .next ((x, v) :: ρ)
    | .decl x _ none => some (.next ((x, .unset) :: ρ))
    | .ret e => (eval n M ρ e).map .ret
    | .cont => some (.cont ρ)
    | .block b => stmts n M ρ b
    -- `y`: a name for the value where it is one of these
    | .ifS (.isA e ts (some y)) a b => (eval n M ρ e).bind fun v => if ts.any (isOf M v) then stmts n M ((y, v) :: ρ) a else stmts n M ρ b
    | .ifS q a b => (eval n M ρ q).bind fun v => match v with
      | .bool true => stmts n M ρ a | .bool false => stmts n M ρ b | _ => none
    | .switch e cs d => (eval n M ρ e).bind fun v => (caseOf M v cs d).bind fun (y, b) => stmts n M (named y v ρ) b
    | .loop b => (loop n M ρ b).map .ret
    | .run e => (eval n M ρ e).map fun _ => .next ρ
    | .setF .. | .brk | .whileS .. | .setAt .. => none
/-- `while true`, which only a `return` ends. -/
def loop : Nat → Module → Env → List S → Option Val
  | 0, _, _, _ => none
  | n + 1, M, ρ, b => match stmts n M ρ b with
    | some (.ret v) => some v
    | some (.next ρ) | some (.cont ρ) => loop n M ρ b
    | none => none
def call : Nat → Module → String → List Val → Option Val
  | 0, _, _, _ => none
  | n + 1, M, f, vs => match M.fns.find? (·.name == f) with
    | none => none
    | some g =>
      if g.params.length ≠ vs.length then none
      else match stmts n M ((g.params.map (·.1)).zip vs) g.body with
        | some (.ret v) => some v
        | _ => none
end

end Leanto.Backend.Dyn
