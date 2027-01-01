import Lean
import Leanto.Machine

/-!
# Machine tags: tiers and mutants (`@[leanto_mutant]`)

`@[leanto_machine (tier := extended)]` (in `Leanto/Machine.lean`, routine
by default) says which tier a machine belongs to; `leanto machines check`
runs routine tiers by default and includes extended with
`--tier extended`.

`@[leanto_mutant (of := deployWait) (fails := "heldDeployRestarts")]` tags
a broken variant of the named machine. The check passes only if the
mutant FAILS with exactly that property; a mutant that passes, is
inconclusive at the bound, or fails differently, fails the run.
Elaborate-time errors name an unknown `of` machine or property.

The `fails` value names the expected failure: a bare property name (an
invariant or liveness property of that name, or `"stuck"` for no settled
state reachable), or a prefixed `"invariant:<name>"`, `"liveness:<name>"`
(a vacuous-trigger failure of that property also matches),
`"vacuous:<name>"`, or `"stuck"`.
-/

open Lean Elab Meta Term

namespace Leanto

/-- What `@[leanto_mutant]` records about a declaration. -/
structure MutantInfo where
  /-- The machine this mutant is a broken variant of (fully qualified). -/
  ofName : String
  /-- The expected failure (see the module doc). -/
  fails : String
  /-- The mutant's own tier when no `@[leanto_machine]` gives one. -/
  tier : String := "routine"
deriving Repr, Inhabited

/-- Tokens of an attribute syntax: atoms, identifiers and string
literals (unquoted), in order. -/
partial def attrTokens : Syntax → List String
  | Syntax.node _ _ args => args.toList.flatMap attrTokens
  | Syntax.atom _ s => [s]
  | Syntax.ident _ _ n _ => [n.toString]
  | Syntax.missing => []

def unquoteTok (s : String) : String :=
  if s.length ≥ 2 && s.startsWith "\"" && s.endsWith "\"" then
    ((s.drop 1).dropEnd 1).toString.replace "\\\"" "\"" |>.replace "\\\\" "\\"
  else s

/-- The value after `key :=` in attribute tokens, up to the next `,` or
`)` token or a following key token, unquoted if a string literal. -/
def tokValue (toks : List String) (key : String) : Option String := Id.run do
  let rec go : List String → Option String
    | [] => none
    | k :: ":=" :: v :: rest => if k == key then some (unquoteTok v) else go (v :: rest)
    | _ :: rest => go rest
  go toks

/-- The words of a `fails` value: its kind prefix (if any) and the
property name. -/
def failsKindProp (fails : String) : Option String × String :=
  match fails.splitOn ":" with
  | [p] => (none, p)
  | k :: rest => (some k, ":".intercalate rest)
  | _ => (none, fails)

/-- The invariant and liveness names of the machine `decl`, evaluated
from the declaration itself (elaborate time, for `@[leanto_mutant]`). -/
unsafe def propNamesM (decl : Name) : TermElabM (List String × List String) := do
  let listStr : Expr := (Lean.mkConst ``List [0]).app (Lean.mkConst ``String)
  let ty : Expr := Lean.mkApp2 (Lean.mkConst ``Prod [0, 0]) listStr listStr
  let stx ← `(let m := $(mkCIdent decl); (m.invariants.map MachineInvariant.name, m.live.map Liveness.name))
  let e ← elabTermEnsuringType stx ty
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if e.hasMVar then throwError "@[leanto_mutant]: could not read the properties of {decl}"
  evalExpr (List String × List String) ty e

/-- Whether `n`'s type is a (possibly pi-wrapped) `Leanto.Machine`. -/
def isMachineDecl (env : Environment) (n : Name) : Bool :=
  match env.find? n with
  | some ci =>
    let rec go : Expr → Bool
      | .forallE _ _ b _ => go b
      | e => e.isAppOf ``Machine
    go ci.type
  | none => false

/-- Resolve `ofStr` as a machine declaration: as written, or beside the
mutant `decl` (its namespace prefix). -/
def resolveMachine (env : Environment) (decl : Name) (ofStr : String) : Option Name :=
  let want := ofStr.toName
  [want, decl.getPrefix ++ want].find? fun n => env.contains n && isMachineDecl env n

/-- Whether `fails` names a property the mutant machine actually has
(or the stuck failure), per the naming in the module doc. -/
def failsKnown (fails : String) (invs lives : List String) : Bool :=
  match failsKindProp fails with
  | (some "invariant", p) => invs.contains p
  | (some "liveness", p) => lives.contains p
  | (some "vacuous", p) => lives.contains p
  | (some "stuck", _) => fails == "stuck"
  | (some _, _) => false
  | (none, p) => p == "stuck" || invs.contains p || lives.contains p

syntax (name := leanto_mutant) "leanto_mutant" ppSpace "(" ppSpace ident ppSpace ":=" ppSpace ident ppSpace ")" ppSpace "(" ppSpace ident ppSpace ":=" ppSpace str ppSpace ")" (ppSpace "(" ppSpace ident ppSpace ":=" ppSpace ident ppSpace ")")? : attr

unsafe initialize mutantAttr : Lean.ParametricAttribute MutantInfo ←
  Lean.registerParametricAttribute {
    name := `leanto_mutant
    descr := "a broken variant of a machine (`@[leanto_mutant (of := M) (fails := \"P\")]`): the check passes only if it fails with property P"
    applicationTime := .afterCompilation
    getParam := fun n stx => do
      let toks := attrTokens stx
      let ofStr := (tokValue toks "of").getD ""
      let fails := (tokValue toks "fails").getD ""
      let tier := machineTierOf stx
      if ofStr.isEmpty || fails.isEmpty then
        throwError "@[leanto_mutant]: {n}: want `@[leanto_mutant (of := <machine>) (fails := \"<property>\")]`, got `{stx}`"
      if tier.startsWith "?" then
        throwError "@[leanto_mutant]: {n}: unknown tier in `{stx}` (want `routine` or `extended`)"
      let env ← getEnv
      let some ofName := resolveMachine env n ofStr
        | throwError "@[leanto_mutant]: {n}: `of := {ofStr}`: no such machine declaration (want a `Leanto.Machine` declared before this mutant)"
      if ofName == n then
        throwError "@[leanto_mutant]: {n}: `of := {ofStr}` names the declaration itself: a mutant is a different machine from the one it breaks (it would invert its own verdict)"
      if (machineAttr.getParam? env n).isSome then
        throwError "@[leanto_mutant]: {n}: this declaration is also tagged @[leanto_machine]: a declaration is a machine or a mutant, never both"
      if (machineAttr.getParam? env ofName).isNone then
        throwError "@[leanto_mutant]: {n}: `of := {ofStr}` ({ofName}) is not tagged @[leanto_machine]: a mutant must break a machine that is checked"
      let (invs, lives) ← propNamesM n |>.run' |>.run'
      unless failsKnown fails invs lives do
        throwError "@[leanto_mutant]: {n}: `fails := \"{fails}\"` names no property of this mutant machine (invariants: {invs}; liveness: {lives}; or \"stuck\")"
      MachineAttr.addEntry n
      return { ofName := ofName.toString, fails, tier } }

/-- The `@[leanto_mutant]` record of `n`, if tagged. -/
def mutantInfo? (env : Environment) (n : Name) : Option MutantInfo :=
  mutantAttr.getParam? env n

/-- Every declaration tagged `@[leanto_mutant]` in `env`, sorted. -/
def mutantDecls (env : Environment) : Array Name := Id.run do
  let names := env.constants.fold (init := #[]) fun acc n _ =>
    if (mutantAttr.getParam? env n).isSome then acc.push n else acc
  names.qsort Lean.Name.lt

/-- Every `@[leanto_machine]` or `@[leanto_mutant]` declaration. -/
def allMachineDecls (env : Environment) : Array Name :=
  ((machineDecls env).toList ++ (mutantDecls env).toList).eraseDups.toArray.qsort Lean.Name.lt

/-- The tier of a machine declaration: its `@[leanto_machine (tier := …)]`
if tagged that way, else its `@[leanto_mutant … (tier := …)]`, else
`routine`. -/
def tierOf (env : Environment) (n : Name) : String :=
  (machineAttr.getParam? env n).or ((mutantInfo? env n).map (·.tier)) |>.getD "routine"

/-- Whether `o` is the failure `fails` expects (see the module doc). -/
def mutantMatches (fails : String) (o : Machine.Outcome) : Bool :=
  if o.ok || o.inconclusive then false
  else match failsKindProp fails with
    | (some "invariant", p) => o.failureKind == "invariant" && o.failureProp == p
    | (some "liveness", p) =>
      (o.failureKind == "liveness" || o.failureKind == "vacuous") && o.failureProp == p
    | (some "vacuous", p) => o.failureKind == "vacuous" && o.failureProp == p
    | (some "stuck", _) => o.failureKind == "stuck"
    | (some _, _) => false
    | (none, p) => o.failureProp == p || (p == "stuck" && o.failureKind == "stuck")

/-- A short name for the failure in `o`, for mutant reports:
`invariant "agreement"`, `liveness "heldDeployRestarts"`, `stuck`, … -/
def describeFailure (o : Machine.Outcome) : String :=
  if o.inconclusive then "inconclusive (bound)"
  else if o.ok then "pass"
  else match o.failureKind, o.failureProp with
    | "invariant", p => s!"invariant \"{p}\""
    | "liveness", p => s!"liveness \"{p}\""
    | "vacuous", p => s!"liveness \"{p}\" (trigger never reached: vacuous)"
    | "stuck", _ => "stuck (no settled state reachable)"
    | k, p => if p.isEmpty then k else s!"{k} \"{p}\""

/-- What the run of the mutant `name` says, where it failed as it should: `FAIL` is for what is wrong. (Only where a line says it of the
mutant: a state in the trace can have the word in it.) -/
def expectedText (name text : String) : String :=
  let said := s!"{name}: FAIL "
  "\n".intercalate ((text.splitOn "\n").map fun l => if l.startsWith said then s!"{name}: failed, as expected: {l.drop said.length}" else l)

/-- The verdict line for a mutant run, and whether it passes. -/
def mutantVerdict (n : Name) (info : MutantInfo) (o : Machine.Outcome) : Bool × String :=
  if mutantMatches info.fails o then
    (true, s!"{n}: mutant of {info.ofName}: fails as expected ({describeFailure o}; expected \"{info.fails}\")\n")
  else if o.ok then
    (false, s!"{n}: mutant of {info.ofName}: FAIL mutant passed, expected failure \"{info.fails}\"\n")
  else if o.inconclusive then
    (false, s!"{n}: mutant of {info.ofName}: FAIL mutant inconclusive (bound), expected failure \"{info.fails}\"\n")
  else
    (false, s!"{n}: mutant of {info.ofName}: FAIL mutant failed differently ({describeFailure o}), expected \"{info.fails}\"\n")

end Leanto
