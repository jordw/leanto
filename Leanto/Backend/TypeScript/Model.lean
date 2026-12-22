import Leanto.Backend.TypeScript.TSSyntax
/-!
# What TypeScript means: the part of it that leanto writes, and that rt.ts is written in

Trusted: that a JavaScript engine does what `eval` and `run` say. They know nothing of leanto: a call of a function of
rt.ts runs that function's own code. What isn't here has no meaning (`none`), so nothing can be proved of code that uses
it; so has an operation that throws, and a `number` that isn't a whole number that a double holds exactly.

`n`, the fuel, bounds how deep a run goes. A result is one that every larger `n` gives too (`Evals`, `Runs`, `Calls`).
-/
namespace Leanto.Backend.TypeScript

inductive Val where
  | big (i : Int) | num (i : Int) | bool (b : Bool) | null | undef
  deriving DecidableEq, Repr, Inhabited

/-- ECMAScript `Number.isSafeInteger`: whole numbers up to this one are exact. -/
def safe (i : Int) : Bool := decide (-9007199254740991 ≤ i ∧ i ≤ 9007199254740991)
def number (i : Int) : Option Val := if safe i then some (.num i) else none

/-- `===`, of values of one type. -/
def strictEq : Val → Val → Option Bool
  | .big a, .big b | .num a, .num b => some (decide (a = b))
  | .bool a, .bool b => some (a == b)
  | .null, .null => some true
  | _, _ => none

/-- An operator at its operands' values. BigInt's `/` truncates toward zero and `%` has the sign of the dividend; both
throw at zero. -/
def binop (o : String) (a b : Val) : Option Val :=
  match a, b with
  | .big a, .big b =>
    if o = "+" then some (.big (a + b)) else if o = "-" then some (.big (a - b)) else if o = "*" then some (.big (a * b))
    else if o = "/" then if b = 0 then none else some (.big (a.tdiv b))
    else if o = "%" then if b = 0 then none else some (.big (a.tmod b))
    else if o = "<" then some (.bool (decide (a < b))) else if o = "<=" then some (.bool (decide (a ≤ b)))
    else if o = ">" then some (.bool (decide (b < a))) else if o = ">=" then some (.bool (decide (b ≤ a)))
    else if o = "===" then some (.bool (decide (a = b))) else if o = "!==" then some (.bool (!decide (a = b))) else none
  | .num a, .num b =>
    if o = "+" then number (a + b) else if o = "-" then number (a - b) else if o = "*" then number (a * b)
    else if o = "<" then some (.bool (decide (a < b))) else if o = "<=" then some (.bool (decide (a ≤ b)))
    else if o = ">" then some (.bool (decide (b < a))) else if o = ">=" then some (.bool (decide (b ≤ a)))
    else if o = "===" then some (.bool (decide (a = b))) else if o = "!==" then some (.bool (!decide (a = b))) else none
  | a, b =>
    if o = "===" then (strictEq a b).map .bool else if o = "!==" then (strictEq a b).map (.bool !·) else none

abbrev Env := List (String × Val)
def Env.set (ρ : Env) (x : String) (w : Val) : Env :=
  match ρ with
  | [] => []
  | (y, v) :: ρ => if x = y then (y, w) :: ρ else (y, v) :: Env.set ρ x w
/-- The variables of a block end with it. -/
def Env.pop (ρ ρ' : Env) : Env := ρ'.drop (ρ'.length - ρ.length)

/-- A module: its functions, and those of the module that it imports as `rt`. -/
structure Module where
  own : List Func
  rt : List Func := []
def find (fs : List Func) (f : String) : Option Func := List.find? (fun g => decide (g.name = f)) fs

mutual
/-- That no name is declared where it is already in `seen`, and that only what is in `vars` is assigned. Elsewhere a name
can be in reach before its `const` has run, or be a `const`'s, and to use it so throws. -/
def inScope (seen vars : List String) (ss : List S) : Bool :=
  match ss with
  | [] => true
  | .const x _ :: ss => !seen.contains x && inScope (x :: seen) vars ss
  | .decl x :: ss => !seen.contains x && inScope (x :: seen) (x :: vars) ss
  | s :: ss => inScopeS seen vars s && inScope seen vars ss
def inScopeS (seen vars : List String) (s : S) : Bool :=
  match s with
  | .set x _ => vars.contains x
  | .block b | .loop b | .ifS _ b none => inScope seen vars b
  | .ifS _ a (some b) => inScope seen vars a && inScope seen vars b
  | .switch _ cs d => inScopeC seen vars cs && inScope seen vars d
  | _ => true
def inScopeC (seen vars : List String) (cs : List (List String × List S)) : Bool :=
  match cs with
  | [] => true
  | (_, b) :: cs => inScope seen vars b && inScopeC seen vars cs
end
def distinct : List String → Bool
  | [] => true
  | x :: xs => !xs.contains x && distinct xs
/-- The names of `g` are its own: none is declared twice, or is `rt` or a function's. -/
def Func.ok (M : Module) (g : Func) : Bool :=
  distinct g.params && inScope (g.params ++ "rt" :: M.own.map (·.name)) g.params g.body

/-- How some statements end. -/
inductive End where
  | ret (w : Val) | next (ρ : Env) | cont (ρ : Env) | brk (ρ : Env)
  deriving Repr, Inhabited

mutual
def eval (n : Nat) (M : Module) (ρ : Env) (e : X) : Option Val :=
  match n with
  | 0 => none
  | n + 1 => match e with
    | .id x => ρ.lookup x
    | .big k => some (.big k)
    | .num k _ => number k
    | .bool b => some (.bool b)
    | .null => some .null
    | .neg e => match eval n M ρ e with | some (.big i) => some (.big (-i)) | _ => none
    | .not e => match eval n M ρ e with | some (.bool b) => some (.bool !b) | _ => none
    | .bin o a b =>
      if o = "&&" then match eval n M ρ a with | some (.bool true) => eval n M ρ b | some (.bool false) => some (.bool false) | _ => none
      else if o = "||" then match eval n M ρ a with | some (.bool false) => eval n M ρ b | some (.bool true) => some (.bool true) | _ => none
      else match eval n M ρ a with
        | some v => match eval n M ρ b with | some w => binop o v w | none => none
        | none => none
    | .cond c a b => match eval n M ρ c with | some (.bool t) => eval n M ρ (if t then a else b) | _ => none
    | .as e _ | .bang e => eval n M ρ e
    | .call (.id f) es =>
      if (ρ.lookup f).isSome then none
      else match evals n M ρ es with | some vs => call n M f vs | none => none
    | .call (.mem (.id "rt") f) es =>
      if (ρ.lookup "rt").isSome then none
      else match evals n M ρ es with | some vs => call n ⟨M.rt, []⟩ f vs | none => none
    | _ => none
def evals (n : Nat) (M : Module) (ρ : Env) (es : List X) : Option (List Val) :=
  match n with
  | 0 => none
  | n + 1 => match es with
    | [] => some []
    | e :: es => match eval n M ρ e with
      | some v => match evals n M ρ es with | some vs => some (v :: vs) | none => none
      | none => none
/-- The module's function `f` at some arguments. -/
def call (n : Nat) (M : Module) (f : String) (vs : List Val) : Option Val :=
  match n with
  | 0 => none
  | n + 1 => match find M.own f with
    | some g =>
      if g.params.length = vs.length ∧ g.ok M = true then
        match run n M (g.params.zip vs) g.body with | some (.ret w) => some w | _ => none
      else none
    | none => none
def run (n : Nat) (M : Module) (ρ : Env) (ss : List S) : Option End :=
  match n with
  | 0 => none
  | n + 1 => match ss with
    | [] => some (.next ρ)
    | .const x e :: ss => match eval n M ρ e with | some v => run n M ((x, v) :: ρ) ss | none => none
    | .decl x :: ss => run n M ((x, .undef) :: ρ) ss
    | .set x e :: ss => match eval n M ρ e with | some v => run n M (ρ.set x v) ss | none => none
    | .ret e :: _ => match eval n M ρ e with | some v => some (.ret v) | none => none
    | .cont :: _ => some (.cont ρ)
    | .brk :: _ => some (.brk ρ)
    | .block b :: ss => andThen n M ρ b ss
    | .ifS c a b :: ss => match eval n M ρ c with
      | some (.bool t) => andThen n M ρ (if t then a else b.getD []) ss
      | _ => none
    | .switch _ _ _ :: _ => none
    | .loop b :: ss => match run n M ρ b with
      | some (.next ρ') | some (.cont ρ') => run n M (ρ.pop ρ') (.loop b :: ss)
      | some (.brk ρ') => run n M (ρ.pop ρ') ss
      | r => r
/-- The block `b`, and then `ss`. -/
def andThen (n : Nat) (M : Module) (ρ : Env) (b ss : List S) : Option End :=
  match n with
  | 0 => none
  | n + 1 => match run n M ρ b with
    | some (.next ρ') => run n M (ρ.pop ρ') ss
    | some (.cont ρ') => some (.cont (ρ.pop ρ'))
    | some (.brk ρ') => some (.brk (ρ.pop ρ'))
    | r => r
end

/-- `e` gives `w`. -/
def Evals (M : Module) (ρ : Env) (e : X) (w : Val) : Prop := ∃ n, ∀ m, eval (m + n) M ρ e = some w
def EvalsAll (M : Module) (ρ : Env) (es : List X) (ws : List Val) : Prop := ∃ n, ∀ m, evals (m + n) M ρ es = some ws
/-- `f(vs)` returns `w`. -/
def Calls (M : Module) (f : String) (vs : List Val) (w : Val) : Prop := ∃ n, ∀ m, call (m + n) M f vs = some w
def Runs (M : Module) (ρ : Env) (ss : List S) (r : End) : Prop := ∃ n, ∀ m, run (m + n) M ρ ss = some r

end Leanto.Backend.TypeScript
