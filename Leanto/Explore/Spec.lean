import Leanto.Explore.Core

/-!
# Models in your own project

What a user writes to explore their own state machine with
`leanto explore`: a `Spec` (initial states, the actions enabled in a
state, the step function, named properties), tagged `@[leanto_explore]`
(`Leanto.Explore.Attr`):

```lean
import Leanto.Explore

structure State where
  stock : Nat
  sold : Nat
  deriving BEq, Hashable, Repr

inductive Action where
  | sell
  deriving Repr

@[leanto_explore]
def shop : Leanto.Explore.Spec State Action where
  init := [{ stock := 2, sold := 0 }]
  actions s := if s.stock > 0 then [.sell] else []
  step s _ := { stock := s.stock - 1, sold := s.sold + 1 }
  properties := [
    .invariant "noOversell" (fun s => s.sold ≤ 2) "never sells more than was in stock",
    .reachable "soldOut" (fun s => s.stock == 0) "the stock can run out"]
```

States are deduplicated by `hash` (64-bit fingerprints) or, with
`--exact`, by `BEq` and `Hashable`, so the state type needs both (`deriving
BEq, Hashable`). States and actions are printed with `Repr` unless
`showState`/`showAction` are given; a structure prints one field per line,
and a trace shows only the lines each step changed.

A model with bounds takes a configuration structure whose fields are all
`Nat` with defaults: `def paxos (cfg : Config) : Spec State Ev`. Each field
becomes a command-line option (`--nodes 2`), its docstring the option's help.
-/

namespace Leanto.Explore

/-- Split `{ a := 1, b := [2, 3] }` into `["a := 1", "b := [2, 3]"]`: commas
at depth one, outside brackets and string or character literals. Anything
else is one line. -/
def splitFields (s : String) : List String := Id.run do
  unless s.startsWith "{ " && s.endsWith " }" do return [s]
  let mut out : Array String := #[]
  let mut cur := ""
  let mut depth := 0
  let mut inStr := false
  let mut esc := false
  for c in s.toList do
    if inStr then
      cur := cur.push c
      if esc then esc := false
      else if c == '\\' then esc := true
      else if c == '"' then inStr := false
      continue
    if c == '"' then inStr := true; cur := cur.push c; continue
    if c == '{' || c == '[' || c == '(' then
      depth := depth + 1
      if depth == 1 then continue
    if c == '}' || c == ']' || c == ')' then
      if depth == 1 then depth := 0; continue
      depth := depth - 1
    if c == ',' && depth == 1 then out := out.push cur.trimAscii.toString; cur := ""; continue
    cur := cur.push c
  if depth != 0 || inStr then return [s]
  return (out.push cur.trimAscii.toString).toList

/-- Drop the namespaces of qualified names outside string and character
literals: a derived `Repr` prints `Shop.Stock.Phase.waiting`, a trace
`waiting`. -/
def shortenNames (s : String) : String := Id.run do
  let ident (c : Char) := c.isAlphanum || c == '_' || c == '\'' || c == '!' || c == '?'
  let mut out := ""
  let mut word := ""
  let mut inStr := false
  let mut esc := false
  for c in s.toList do
    if inStr then
      out := out.push c
      if esc then esc := false
      else if c == '\\' then esc := true
      else if c == '"' then inStr := false
      continue
    if ident c || (c == '.' && !word.isEmpty && word.front.isAlpha) then
      word := word.push c; continue
    out := out ++ (word.splitOn ".").getLast!
    word := ""
    if c == '"' then inStr := true
    out := out.push c
  return out ++ (word.splitOn ".").getLast!

/-- A value on one line, by its `Repr`, with constructor names unqualified
(`shortenNames`). -/
def reprLine [Repr α] (a : α) : String := shortenNames (Std.Format.pretty (repr a) 1000000)

/-- A value as lines, by its `Repr`: a structure one field per line. -/
def reprLines [Repr α] (a : α) : List String := splitFields (reprLine a)

/-- A state machine to explore, with its properties. -/
structure Spec (S E : Type) where
  /-- The name `leanto explore` knows it by (default: the declaration's
  last component). -/
  name : String := ""
  /-- The initial states. -/
  init : List S
  /-- The actions enabled in a state. Must be finite: this is where the
  bounds (how many clients, values, retries...) live. -/
  actions : S → List E
  /-- The state after an enabled action. -/
  step : S → E → S
  /-- What `leanto explore` checks: `.invariant` and `.transition`
  properties must hold on every run, `.reachable` ones on some run. -/
  properties : List (Check S E) := []
  /-- How an action is printed in a trace, and matched by `scenario`. -/
  showAction : E → String := by exact Leanto.Explore.reprLine
  /-- A state as lines; a trace prints the initial state in full, then
  after each action only the lines that changed. -/
  showState : S → List String := by exact Leanto.Explore.reprLines
  /-- Extra text after an action in a trace (e.g. the messages it sent). -/
  note : S → E → S → String := fun _ _ _ => ""
  /-- A canonical representative of the state's symmetry class: states with
  the same `canon` are explored once (symmetry reduction, e.g. sorting
  interchangeable clients). Must commute with the model: `canon s` and `s`
  must satisfy the same properties and have equivalent futures. -/
  canon : S → S := id

namespace Check

/-- A property every reachable state must satisfy. -/
def invariant (name : String) (p : S → Bool) (doc : String := "") : Check S E :=
  { property := .ofState name p, doc }

/-- A property every transition `s --a--> s'` must satisfy. -/
def transition (name : String) (p : S → E → S → Bool) (doc : String := "") : Check S E :=
  { property := .ofStep name p, kind := .transition, doc }

/-- A property some reachable state must satisfy: `check` fails when no
run reaches it, which catches a model (or a bound) that cannot do what it
should, where every invariant would hold vacuously. -/
def reachable (name : String) (p : S → Bool) (doc : String := "") : Check S E :=
  { property := .ofState name p, kind := .reachable, doc }

end Check

def Spec.toModel (sp : Spec S E) (name : String) : Model S E :=
  { name, init := sp.init, events := sp.actions, step := sp.step, showEvent := sp.showAction,
    showState := sp.showState, note := sp.note, canon := sp.canon }

/-- The model with its types erased. `name` is used when `sp.name` is empty.

The entry `@[leanto_explore]` defines calls it at your model's types, so
the compiler specializes the search for them in your module, and `leanto
explore` runs that copy in Lean's interpreter. (Keeping the search in
leanto's compiled code with `@[nospecialize]` was twice as slow: every call
into your model's functions crosses from compiled code into the
interpreter.) -/
def Spec.pack [BEq S] [Hashable S] (sp : Spec S E) (name description : String) : Packed :=
  let name := if sp.name.isEmpty then name else sp.name
  match sp.init with
  | [] => { name, description, properties := sp.properties.map fun c => (c.name, c.kind, c.doc),
            run := fun _ _ => pure (.error s!"{name} has no initial state") }
  | s :: _ =>
    have : Inhabited S := ⟨s⟩
    Packed.of (sp.toModel name) description sp.properties

/-- A command-line bound: a `Nat` field of the model's configuration. -/
structure Bound where
  name : String
  default : Nat
  doc : String := ""

/-- What `@[leanto_explore]` registers for a declaration (`Leanto.Explore.Attr`). -/
structure ModelEntry where
  /-- The tagged declaration. -/
  decl : String
  /-- Its docstring. -/
  description : String
  params : List Bound := []
  /-- The model at the given bounds (`none`: the default). -/
  build : (String → Option Nat) → Packed

def ModelEntry.name (e : ModelEntry) : String := (e.build fun _ => none).name

end Leanto.Explore
