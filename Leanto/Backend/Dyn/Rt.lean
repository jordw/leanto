import Leanto.Backend.Check.Quote
import Leanto.Backend.Dyn.Model
/-!
# What a runtime's own functions do

The runtimes that gen writes beside generated code are written in more of their languages than that is: `while` with a test, `for`,
`try`, lists that change. `St` is what their functions are read as, by a reader of each language, and `run` says what that does, on
the values of Dyn/Model.lean. What differs between the languages is a `Lib`. Trusted: that a language does this. What has no meaning
here (`none`) is code that no runtime has, or a call that nothing is proved of.

* A list is changed only by the function that made it, under its one name, so a variable holds what is in it.
* `map` calls its function on each value at once. Python does when it is asked for the next, so not on all of them where `any` has
  found one; what is said here is said of functions that answer on all.
* A name that is no variable, function of the file or one of the language's has no value.
-/
namespace Leanto.Backend.Dyn.Rt
open Lean Check.Read
open Leanto.Backend.Dyn (Val Env clsVal)

inductive St where
  | set (x : String) (e : X)
  /-- `a, b = e` -/
  | unpack (xs : List String) (e : X)
  /-- `x.append(e)` -/
  | push (x : String) (e : X)
  /-- a value that nothing keeps -/
  | run (e : X)
  /-- `x[i] = e` -/
  | setAt (x : String) (i e : X)
  | ret (e : X)
  | raise (e : X)
  | ifS (q : X) (a b : List St)
  | whileS (q : X) (b : List St)
  | forS (x : String) (e : X) (b : List St)
  /-- `try: b` `except c: h` -/
  | tryS (b : List St) (c : String) (h : List St)
  deriving Repr, Inhabited
structure Func where
  name : String
  params : List String
  /-- `*x`, which has the other arguments -/
  rest : Option String
  body : List St
  deriving Repr, Inhabited

/-- What starts at the start of a line with `word`, each with what is further in. -/
partial def startsOf (word text : String) : List String :=
  let rec go : List String → List String
    | [] => []
    | l :: ls =>
      let more := ls.takeWhile fun l => l.isEmpty || l.startsWith " " || l.startsWith ")"
      if l.startsWith word then "\n".intercalate (l :: more) :: go (ls.drop more.length) else go ls
  go (text.splitOn "\n")
/-! ## As a term -/

private def list (t : Expr) (es : List Expr) : Expr := es.foldr (mkApp3 (mkConst ``List.cons [0]) t) (mkApp (mkConst ``List.nil [0]) t)
partial def St.quote : St → Expr
  | .set x e => mkApp2 (mkConst ``St.set) (toExpr x) (toExpr e)
  | .unpack xs e => mkApp2 (mkConst ``St.unpack) (toExpr xs) (toExpr e)
  | .push x e => mkApp2 (mkConst ``St.push) (toExpr x) (toExpr e)
  | .run e => mkApp (mkConst ``St.run) (toExpr e)
  | .setAt x i e => mkApp3 (mkConst ``St.setAt) (toExpr x) (toExpr i) (toExpr e)
  | .ret e => mkApp (mkConst ``St.ret) (toExpr e)
  | .raise e => mkApp (mkConst ``St.raise) (toExpr e)
  | .ifS q a b => mkApp3 (mkConst ``St.ifS) (toExpr q) (body a) (body b)
  | .whileS q b => mkApp2 (mkConst ``St.whileS) (toExpr q) (body b)
  | .forS x e b => mkApp3 (mkConst ``St.forS) (toExpr x) (toExpr e) (body b)
  | .tryS b c h => mkApp3 (mkConst ``St.tryS) (body b) (toExpr c) (body h)
where body (b : List St) : Expr := list (mkConst ``St) (b.map St.quote)
instance : ToExpr St := ⟨St.quote, mkConst ``St⟩
deriving instance ToExpr for Func

/-! ## What it does -/

/-- How code ends that ends: with a value, or an exception of a class. -/
inductive Out (α : Type) where
  | ok (a : α)
  | raised (c : String)
  deriving Repr, Inhabited
/-- `f` of a value; an exception goes on. -/
def andThen {α β : Type} (a : Option (Out α)) (f : α → Option (Out β)) : Option (Out β) := match a with
  | some (.ok a) => f a | some (.raised c) => some (.raised c) | none => none
def ok {α : Type} (a : Option α) : Option (Out α) := a.map .ok

inductive Ctl where
  | next (ρ : Env)
  | ret (v : Val)
  deriving Repr, Inhabited

/-- What the language has: its operators, its own functions and its values' methods. -/
structure Lib where
  global : String → Option Val
  int : Nat → String → Option Val
  unop : String → Val → Option Val
  binop : String → Val → Val → Option Val
  /-- `v.f` -/
  field : Val → String → Option Val := fun _ _ => none
  index : Val → Val → Option Val
  /-- `v[i, n]`, or whatever has two -/
  slice : Val → Val → Val → Option Val := fun _ _ _ => none
  isA : Val → String → Bool
  /-- a function of the language's own -/
  builtin : String → List Val → Option (Out Val)
  method : Val → String → List Val → Option (Out Val)
  new : String → List Val → Option Val := fun _ _ => none
  /-- `[a, b]` -/
  arr : List Val → Val
  /-- what `map` gives -/
  mapped : List Val → Val
  /-- what a `for` goes through -/
  iter : Val → Option (List Val)
  /-- `l[i] = v`, and `v` put at the end of `l` -/
  setIn : Val → Val → Val → Option Val
  pushIn : Val → Val → Option Val

/-- The variables of a call. -/
def vars (f : Func) (vs : List Val) : Option Env := match f.rest with
  | none => if f.params.length = vs.length then some (f.params.zip vs) else none
  | some r => if f.params.length ≤ vs.length then some (f.params.zip vs ++ [(r, .tup (vs.drop f.params.length))]) else none

/-- What a file has, and what the functions that it is given answer. -/
structure Mod where
  fns : List Func
  lib : Lib
  host : Nat → List Val → Option Val

mutual
def eval : Nat → Mod → Env → X → Option (Out Val)
  | 0, _, _, _ => none
  | n + 1, M, ρ, e => match e with
    | .id x => match ρ.lookup x with | some v => some (.ok v) | none => ok (M.lib.global x)
    | .int k s => ok (M.lib.int k s)
    | .str s => some (.ok (.str s))
    | .un o e => andThen (eval n M ρ e) fun v => ok (M.lib.unop o v)
    | .bin o a b => andThen (eval n M ρ a) fun v =>
      if o = "&&" then match v with | .bool true => eval n M ρ b | .bool false => some (.ok v) | _ => none
      else if o = "||" then match v with | .bool false => eval n M ρ b | .bool true => some (.ok v) | _ => none
      else andThen (eval n M ρ b) fun u => ok (M.lib.binop o v u)
    | .cond q a b => andThen (eval n M ρ q) fun v => match v with | .bool true => eval n M ρ a | .bool false => eval n M ρ b | _ => none
    | .idx a i => andThen (eval n M ρ a) fun v => andThen (eval n M ρ i) fun i => ok (M.lib.index v i)
    | .slice a i j => andThen (eval n M ρ a) fun v => andThen (eval n M ρ i) fun i => andThen (eval n M ρ j) fun j => ok (M.lib.slice v i j)
    | .mem e f => andThen (eval n M ρ e) fun v => ok (M.lib.field v f)
    | .new t es => andThen (evals n M ρ es) fun vs => ok (M.lib.new t vs)
    | .cls c => some (.ok (clsVal c))
    | .tup es => andThen (evals n M ρ es) fun vs => some (.ok (.tup vs))
    | .arr es => andThen (evals n M ρ es) fun vs => some (.ok (M.lib.arr vs))
    | .isNull e => andThen (eval n M ρ e) fun v => some (.ok (.bool (Dyn.isNil v)))
    | .isA e [t] none => andThen (eval n M ρ e) fun v => some (.ok (.bool (M.lib.isA v t)))
    | .call (.id f) es => match f, es with
      | "map", [.id g, e] => andThen (eval n M ρ e) fun v => match M.lib.iter v with
        | some vs => andThen (maps n M ρ g vs) fun us => some (.ok (M.lib.mapped us))
        | none => none
      | f, es => andThen (evals n M ρ es) fun vs => apply n M ρ f vs
    | .call (.mem e m) es => andThen (eval n M ρ e) fun v => andThen (evals n M ρ es) fun vs => M.lib.method v m vs
    | _ => none
def evals : Nat → Mod → Env → List X → Option (Out (List Val))
  | 0, _, _, _ => none
  | n + 1, M, ρ, es => match es with
    | [] => some (.ok [])
    | .un "*" e :: es => andThen (eval n M ρ e) fun v => match M.lib.iter v with
      | some us => andThen (evals n M ρ es) fun vs => some (.ok (us ++ vs)) | none => none
    | e :: es => andThen (eval n M ρ e) fun v => andThen (evals n M ρ es) fun vs => some (.ok (v :: vs))
/-- The function `g` of each. -/
def maps : Nat → Mod → Env → String → List Val → Option (Out (List Val))
  | 0, _, _, _, _ => none
  | n + 1, M, ρ, g, vs => match vs with
    | [] => some (.ok [])
    | v :: vs => andThen (apply n M ρ g [v]) fun u => andThen (maps n M ρ g vs) fun us => some (.ok (u :: us))
/-- A call by a name: of what a variable holds, or a function of the file, or one of Python's. -/
def apply : Nat → Mod → Env → String → List Val → Option (Out Val)
  | 0, _, _, _, _ => none
  | n + 1, M, ρ, f, vs => match ρ.lookup f with
    | some (.fn k) => ok (M.host k vs)
    | some _ => none
    | none => if (M.fns.find? (·.name == f)).isSome then call n M f vs else M.lib.builtin f vs
def run : Nat → Mod → Env → List St → Option (Out Ctl)
  | 0, _, _, _ => none
  | n + 1, M, ρ, ss => match ss with
    | [] => some (.ok (.next ρ))
    | s :: ss => andThen (step n M ρ s) fun c => match c with | .next ρ => run n M ρ ss | .ret v => some (.ok (.ret v))
def step : Nat → Mod → Env → St → Option (Out Ctl)
  | 0, _, _, _ => none
  | n + 1, M, ρ, s => match s with
    | .set x e => andThen (eval n M ρ e) fun v => some (.ok (.next ((x, v) :: ρ)))
    | .unpack xs e => andThen (eval n M ρ e) fun v => match v with
      | .tup vs => if xs.length = vs.length then some (.ok (.next (xs.zip vs ++ ρ))) else none | _ => none
    | .push x e => andThen (eval n M ρ e) fun v => ((ρ.lookup x).bind (M.lib.pushIn · v)).map fun l => .ok (.next ((x, l) :: ρ))
    | .run e => andThen (eval n M ρ e) fun _ => some (.ok (.next ρ))
    | .setAt x i e => andThen (eval n M ρ e) fun v => andThen (eval n M ρ i) fun i => ((ρ.lookup x).bind (M.lib.setIn · i v)).map fun l => .ok (.next ((x, l) :: ρ))
    | .ret e => andThen (eval n M ρ e) fun v => some (.ok (.ret v))
    | .ifS q a b => andThen (eval n M ρ q) fun v => match v with | .bool true => run n M ρ a | .bool false => run n M ρ b | _ => none
    | .whileS q b => loop n M ρ q b
    | .forS x e b => andThen (eval n M ρ e) fun v => match M.lib.iter v with | some vs => each n M ρ x vs b | none => none
    -- (one statement, so that no variable has a new value when it raises)
    | .tryS [s] c h => match step n M ρ s with | some (.raised d) => if c = d then run n M ρ h else some (.raised d) | r => r
    -- of what a runtime raises itself nothing is said
    | .tryS .. | .raise _ => none
def loop : Nat → Mod → Env → X → List St → Option (Out Ctl)
  | 0, _, _, _, _ => none
  | n + 1, M, ρ, q, b => andThen (eval n M ρ q) fun v => match v with
    | .bool true => andThen (run n M ρ b) fun c => match c with | .next ρ => loop n M ρ q b | .ret v => some (.ok (.ret v))
    | .bool false => some (.ok (.next ρ))
    | _ => none
def each : Nat → Mod → Env → String → List Val → List St → Option (Out Ctl)
  | 0, _, _, _, _, _ => none
  | n + 1, M, ρ, x, vs, b => match vs with
    | [] => some (.ok (.next ρ))
    | v :: vs => andThen (run n M ((x, v) :: ρ) b) fun c => match c with | .next ρ => each n M ρ x vs b | .ret v => some (.ok (.ret v))
def call : Nat → Mod → String → List Val → Option (Out Val)
  | 0, _, _, _ => none
  | n + 1, M, f, vs => match M.fns.find? (·.name == f) with
    | none => none
    | some g => match vars g vs with
      | none => none
      | some ρ => andThen (run n M ρ g.body) fun c => match c with | .ret v => some (.ok v) | .next _ => some (.ok .nil)
end
/-- A call of `f` returns `v`: with all fuel from some on. -/
def Returns (M : Mod) (f : String) (vs : List Val) (v : Val) : Prop := ∃ N, ∀ n, N ≤ n → call n M f vs = some (.ok v)
theorem Returns.one {M f vs a b} (ha : Returns M f vs a) (hb : Returns M f vs b) : a = b := by
  obtain ⟨n, ha⟩ := ha; obtain ⟨m, hb⟩ := hb
  simpa using (ha (max n m) (Nat.le_max_left ..)).symm.trans (hb (max n m) (Nat.le_max_right ..))
/-- The value that has the property, if one has. -/
noncomputable def the (p : Val → Prop) : Option Val := open Classical in if h : ∃ v, p v then some h.choose else none
theorem the_eq {p : Val → Prop} {v} (h : p v) (one : ∀ a b, p a → p b → a = b) : the p = some v := by
  have h' : ∃ v, p v := ⟨v, h⟩
  unfold the; rw [dite_eq_left h']; exact congrArg some (one _ _ h'.choose_spec h)
end Leanto.Backend.Dyn.Rt
