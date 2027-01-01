import Lean
import Leanto.Core.Strings
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
/-! The translated program (`Program`), what printers are told beside it (`St`), what is kept while it is being translated (`Work`), and
the names in it. -/
namespace Leanto.Frontend
open Leanto.Core
open Lean Meta Elab Command

structure Fn where
  name : String
  /-- the Lean function applied to its static arguments, as a function of captures and the others -/
  lean : Expr
  /-- `rhs`: the unfolded body, of the same arguments; `eq : lean args = rhs args` -/
  eqn : Expr
  params : List String
  /-- the parameters' types and the result's -/
  sig : List Ty × Ty
  code : E
  recursive : Bool
  deriving Inhabited

/-- A type with constructors that the code mentions, for printers. -/
structure TyInfo where
  label : String
  lean : Expr
  ctors : List (String × List (String × Ty))
  deriving Inhabited

/-- The translated program: functions, callees first, and the types that they mention. It doesn't change once `translateAll` gave it. -/
structure Program where
  /-- the target has `c ? a : b` (`Leanto.Verification.ToJS.Cfg.forms`) -/
  forms : Bool := true
  fns : Array Fn := #[]
  /-- the translated function of a Lean function without static arguments -/
  plain : NameMap String := {}
  types : Array TyInfo := #[]

/-- What the printers go by: the program, and what `gen` decides about its file. Nothing here changes what the code computes. -/
structure St extends Program where
  /-- for the doc comments: what to say of a Lean function beside what its source does -/
  notes : List (Name × List String) := []
  /-- Cross-model generation (models item 7): core functions (by their plain
  names) and types (by their Lean names) owned by a dependency model, which
  the printers omit -- the dependency's own file carries them, exported as
  its core layer, and this model's file imports that file instead. -/
  omitFns : List String := []
  omitTypes : List Name := []
  /-- The variables' names, and those that functions others call must have. -/
  used : NameSet := {}
  /-- The module whose file declares each type: this file's, or another's for one of `omitTypes`. -/
  homes : List (Name × Name) := []
  /-- of `omitTypes`, those that the file which has them also has in the form for the host: here too the functions' form is `<Name>Core` -/
  coreTypes : List Name := []
  /-- The dependency models (model, module) this model's file imports. -/
  deps : List (Name × Name) := []
  /-- Host twins (gen's `hostTwins`): an exported function whose signature has lists, by
  its name, and the name of its twin over arrays, which its printed wrapper calls. -/
  twins : List (String × String) := []
  /-- Types of the user's with a host twin (which prints under their name): the printers
  print no mirror of their own for them. -/
  twinTypes : List Name := []

/-- A Lean function at some of its arguments: those that are known (a function, a type), which are no arguments of the code. -/
structure Copy where
  f : Name
  /-- By the place among `f`'s arguments: what is known, or `none` for an argument of the code. -/
  static : Array (Option Expr)
  /-- The translated function. -/
  name : String

/-- A copy that is being translated. -/
structure Pending extends Copy where
  /-- The variables around it that the known arguments mention. -/
  captures : Array Expr
  dyn : Array Expr

/-- The program while it is being translated: what is done of it, and what only the translator needs. -/
structure Work extends Program where
  /-- being translated, the innermost first -/
  stack : List Pending := []
  /-- those of the stack that were called again, and so are recursive -/
  recs : NameSet := {}
  /-- the function names taken, and the variable names taken in the function being translated -/
  taken : NameSet := {}
  vars : NameSet := {}
  /-- the variable names of all functions, and the names that functions others call must have -/
  used : NameSet := {}
  outside : NameSet := {}
  /-- the names that no variable can have in the language -/
  words : NameSet := {}
  roots : List Name := []
  /-- the translated functions without captures -/
  shared : List Copy := []

abbrev M := StateRefT Work MetaM
abbrev Ctx := List (Expr × String)

/-- `base`, or `base2`, … when it is taken. -/
partial def free (taken : Name → Bool) (base : String) (k : Nat := 1) : String :=
  let n := if k == 1 then base else s!"{base}{k}"
  if taken n.toName then free taken base (k + 1) else n

def clean (n : Name) : String :=
  let s := match n.eraseMacroScopes with | .str _ t => t | _ => "x"
  let s := String.ofList (s.toList.map fun c => if c.isAlphanum || c == '_' then c else '_')
  let s := if s == "" || s.front.isDigit then "x" ++ s else s
  -- words some target language reserves
  if s ∈ ["default", "new", "var", "let", "const", "class", "function", "return", "switch", "case", "in", "type",
      "range", "func", "map", "for", "if", "else", "while", "do", "this", "null", "true", "false", "enum"] then s ++ "_" else s

def fresh (n : Name) : M String := do
  let st ← get
  -- nor the name of a function, which the code could not call any more
  let x := free (fun x => st.vars.contains x || st.taken.contains x || st.outside.contains x || st.words.contains x) (clean n)
  modify fun s => { s with vars := s.vars.insert x.toName, used := s.used.insert x.toName }
  return x

/-- A function's own name: after its type's, when it belongs to one. (`Leanto.Core.Loop`
functions keep their `Loop_` names: as `Leanto.Core.Loop` they sat under the JS
`Loop` inductive's name, so this branch named them.) -/
def own (env : Environment) (lower : String → String) (f : Name) : String :=
  -- (`f'` is a name in Lean alone; `clean` does it for what isn't a type's)
  String.ofList <| (match f with
  | .str (.str (.str _ t) "small") "eq" | .str (.str (.str (.str _ t) "small") "eq") _ => s!"{t}_eq"
  | .str (.str _ t) "small_onto" => s!"{t}_onto"
  | .str p@(.str _ t) n =>
    if env.find? p matches some (.inductInfo _) || p == `Leanto.Core.Loop then s!"{t}_{clean (.str .anonymous n)}"
    else if t.startsWith "instBEq" then s!"{t.drop 7}_{clean (.str .anonymous n)}"
    else if t.startsWith "inst" then s!"{lower (t.drop 4).toString}_{clean (.str .anonymous n)}"
    else clean (.str .anonymous n)
  | _ => clean f).toList.map fun c => if "'!?".contains c then '_' else c

def freshFn (f : Name) (outer : List String) (hint : String := "") : M String := do
  let env ← getEnv
  let lower (t : String) : String := match t.toList with | c :: cs => String.ofList (c.toLower :: cs) | [] => t
  let base := match f, outer with
    -- library code is named after the function that uses it
    | .str _ "small_onto", o :: _ => s!"{o}_onto"
    | .str _ n, o :: _ => if f.getRoot ∈ [`List, `Array, `Option, `Nat] || f.getPrefix == `Leanto.Core.Loop then s!"{o}_{clean (.str .anonymous n)}" else own env lower f
    | _, _ => own env lower f
  -- a specialisation's copy is named for the known function it was specialised
  -- to (`applyTwice_inc`, `applyTwice_addK_5`): the `_` keeps one name from
  -- spelling another, and `free` below still
  -- bumps the name when it is taken, so copies never clash
  let base := if hint == "" then base else base ++ "_" ++ hint
  let st ← get
  -- a function of the public ones keeps its name, however a language writes it (`split_onto`): a helper gets another
  let plain (x : String) : String := ((x.replace "_" "").map Char.toLower)
  let roots := if st.roots.contains f then [] else st.roots.map fun r => plain (own env lower r)
  let x := free (fun x => st.taken.contains x || (!st.roots.contains f && (st.used.contains x || st.outside.contains x || roots.contains (plain x.toString)))) base
  modify fun s => { s with taken := s.taken.insert x.toName }
  return x

/-- An error that says what to do: nothing is put before it (`inLibrary`). -/
def throwPlain {α : Type} (m : MessageData) : MetaM α := throwError (.tagged `leanto.plain m)

/-- Whether `f` comes with Lean. -/
def ofLean (env : Environment) (f : Name) : Bool := match (env.getModuleIdxFor? f).bind fun i => env.header.moduleNames[i.toNat]? with
  | some m => [`Init, `Std, `Lean].contains m.getRoot
  | none => false

/-- What is said of `f`, which comes with Lean, where `e` is what went wrong in it: that is about code that its user never saw. -/
def inLibrary (f : Name) (e : Exception) : Exception := match e with
  | .error ref m => if m.hasTag (· == `leanto.plain) then e else
    .error ref (.tagged `leanto.plain m!"`{.ofConstName f}` comes with Lean, and leanto can't translate it: use another function for it, or write one of your own. (What stopped it, inside of Lean's code: {m})")
  | e => e

/-- Whether one of the arguments is a function. -/
def givenFunction (args : Array Expr) : MetaM Bool := args.anyM fun a => do
  let t ← whnf (← inferType a)
  return t.isForall && !(← isProp t)

end Leanto.Frontend
