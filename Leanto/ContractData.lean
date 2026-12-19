import Lean.Data.Json

/-!
# Contracted exports: the data

What a public function's contract is, as plain data: computed by
`Leanto.Contract` (Leanto/Contract.lean) from the specs, proofs and
exploration records, carried to the backends on `FnDecl.contract`, printed
by one renderer (`Leanto.Contract.contractLinesOf`, Leanto/ContractText.lean) and written as JSON
by `leanto contract`. This file has no dependencies beyond JSON, so the IR
can hold it.

The status vocabulary is fixed (`Status.label`); no other word is used, and
never "verified".
-/

namespace Leanto.Contract

open Lean (Json ToJson FromJson)

/-- A spec's (or an exploration's) status for a function, strongest first. -/
inductive Status where
  /-- A proof without `sorry` or non-standard axioms, and no assumption kit in its statement. -/
  | proved
  /-- Proved, and the statement takes an assumption kit's `Faults` as a hypothesis (M3). -/
  | provedUnderAssumptions
  /-- Checked by a bounded exploration that a record (matching the source) names (M2). -/
  | exploredWithinBounds
  /-- `@[leanto_unproved]`: checked by tests only. -/
  | testedOnly
  deriving Inhabited, BEq, Repr

/-- The words the contract uses, and no others. -/
def Status.label : Status → String
  | .proved => "proved"
  | .provedUnderAssumptions => "proved under assumptions"
  | .exploredWithinBounds => "explored within bounds"
  | .testedOnly => "tested only"

/-- The word for a function with no spec (and no exploration) at all. -/
def noneLabel : String := "none"

/-- Strongest first: what `--require-spec` and a function's summary compare. -/
def Status.rank : Status → Nat
  | .proved => 0
  | .provedUnderAssumptions => 1
  | .exploredWithinBounds => 2
  | .testedOnly => 3

/-- What `--require-spec` demands of a public function (docs/guide.md): `one` (the default, also `--require-spec`): a proved spec, or
one proved under assumptions; `any`: a tested-only spec or an exploration
also counts; `all`: every spec that mentions the function is proved (strictly:
not under assumptions) and none is vacuous. -/
inductive Gate where
  | one
  | any
  | all
  deriving Inhabited, BEq, Repr

/-- Where the function appears in the spec's statement. -/
inductive Position where
  /-- In the conclusion (the part that holds of every instance): the spec constrains the function. -/
  | result
  /-- Only in hypotheses (`f x = y → …`): the spec assumes it and says nothing of it. -/
  | assumes
  deriving Inhabited, BEq, Repr

def Position.label : Position → String
  | .result => "result"
  | .assumes => "assumes"

/-- An assumption kit a spec's statement uses and the
faults it excludes: the `Faults` flags `false` in the kit's `Faults.spec`. -/
structure KitUse where
  kit : String
  excludes : Array String := #[]
  /-- Fields of `Faults` that `Faults.spec` does not reduce to `true`/`false`: not claimed excluded. -/
  undetermined : Array String := #[]
  deriving Inhabited, BEq, Repr, ToJson, FromJson

/-- One spec that mentions the function. -/
structure SpecRef where
  name : String
  /-- The spec's file, relative to the project root (`Specs/Money.lean`). Never a line in the printed block. -/
  file : String
  line : Nat := 0
  status : Status
  position : Position
  /-- The helper definition the mention goes through (the first one), if not direct. -/
  via : Option String := none
  /-- Why the proved statement says nothing (Leanto.Vacuous: `∀ n, f n = f n`,
  `True`, `P → P`): a warning; under `--require-spec=all` it is not a proof. -/
  vacuous : Option String := none
  /-- The axioms its proof uses (standard ones only: anything else is refused). -/
  axioms : Array String := #[]
  proof : Option String := none
  kits : Array KitUse := #[]
  /-- Hypotheses that look like environment assumptions and name no kit (M3):
  the spec is "proved under assumptions (unresolved: ...)". -/
  unresolved : Array String := #[]
  deriving Inhabited, BEq, Repr

/-- The spec's status as a reader sees it: its label, and why it is vacuous. -/
def SpecRef.statusText (s : SpecRef) : String :=
  match s.vacuous with
  | some v => s!"{s.status.label} (vacuous: {v})"
  | none => s.status.label

/-- A spec that `--require-spec=all` accepts: proved, not under assumptions,
and not vacuous. -/
def SpecRef.isProof (s : SpecRef) : Bool :=
  s.status == .proved && s.vacuous.isNone

/-- An exploration record (M2) naming the function: the model's step is, or
mentions, it. Printed only from a record whose source hash matches. -/
structure ExploredRef where
  model : String
  property : String
  /-- The bounds the run used, `name value`. -/
  bounds : Array (String × Nat) := #[]
  states : Nat := 0
  /-- Every reachable state within the bounds was visited (no state or depth limit cut the search). -/
  complete : Bool := false
  deriving Inhabited, BEq, Repr

/-- A check the generated entry point runs on an argument, and the
languages that run it (a statically typed language's types are not
"checked at the call"). -/
structure ArgCheck where
  param : String
  /-- `an Int53 (|n| < 2^53)` -/
  what : String
  langs : Array String
  deriving Inhabited, BEq, Repr

/-- A requirement of Lean's signature the generated entry point does not
check (a `Fin` parameter, a proof argument): its Lean text. -/
structure Unchecked where
  text : String
  deriving Inhabited, BEq, Repr

structure FnContract where
  fn : String
  /-- `Billing.lean:42`: shown in `leanto contract`, not part of the block. -/
  source : String := ""
  checked : Array ArgCheck := #[]
  /-- What the signature requires and the code does not check, from `FnDecl.requires`. -/
  notChecked : Array String := #[]
  /-- Argument types that carry a refinement (a proof field, a `Fin`/`Vector` field): `p : Pos (n > 0)`. -/
  refinedTypes : Array String := #[]
  specs : Array SpecRef := #[]
  explored : Array ExploredRef := #[]
  /-- The export takes no arguments (a constant): `--require-spec` exempts
  it, its value being in the schema. -/
  constant : Bool := false
  deriving Inhabited, BEq, Repr

/-- The translation line's default (`gen` passes its own). -/
def translation : String := "tested against Lean (conformance vectors)"

/-- The function's own status: the strongest among the specs that constrain
it (`position = result`) and its explorations; `none` when there are no
such. A spec that only assumes the function does not count. -/
def FnContract.status (c : FnContract) : Option Status :=
  let ss := (c.specs.filter (·.position == .result)).map (·.status)
  let ss := if c.explored.isEmpty then ss else ss.push .exploredWithinBounds
  ss.foldl (fun (acc : Option Status) s => match acc with
    | none => some s
    | some a => if s.rank < a.rank then some s else some a) none

def FnContract.statusLabel (c : FnContract) : String :=
  match c.status with | some s => s.label | none => noneLabel

-- JSON, written by hand so the keys are stable and `null`s are absent

instance : ToJson Status := ⟨fun s => Json.str s.label⟩
instance : ToJson Position := ⟨fun p => Json.str p.label⟩

def SpecRef.toJson (s : SpecRef) : Json :=
  Json.mkObj <| [("spec", Json.str s.name), ("file", Json.str s.file), ("line", Json.num s.line),
      ("status", Lean.toJson s.status), ("position", Lean.toJson s.position)] ++
    (match s.via with | some v => [("via", Json.str v)] | none => []) ++
    (match s.vacuous with | some v => [("vacuous", Json.str v)] | none => []) ++
    [("axioms", Lean.toJson s.axioms)] ++
    (match s.proof with | some p => [("proof", Json.str p)] | none => []) ++
    (if s.kits.isEmpty then [] else [("assumptions", Lean.toJson s.kits)]) ++
    (if s.unresolved.isEmpty then [] else [("unresolved", Lean.toJson s.unresolved)])

def ExploredRef.toJson (e : ExploredRef) : Json :=
  Json.mkObj [("model", Json.str e.model), ("property", Json.str e.property),
    ("bounds", Json.mkObj (e.bounds.toList.map fun (k, v) => (k, Json.num v))),
    ("states", Json.num e.states), ("complete", Json.bool e.complete)]

def ArgCheck.toJson (a : ArgCheck) : Json :=
  Json.mkObj [("param", Json.str a.param), ("check", Json.str a.what), ("languages", Lean.toJson a.langs)]

def FnContract.toJson (c : FnContract) : Json :=
  Json.mkObj [("function", Json.str c.fn), ("source", Json.str c.source),
    ("status", Json.str c.statusLabel),
    ("checkedAtCall", Json.arr (c.checked.map ArgCheck.toJson)),
    ("notCheckedAtCall", Lean.toJson c.notChecked),
    ("refinedArgumentTypes", Lean.toJson c.refinedTypes),
    ("specs", Json.arr (c.specs.map SpecRef.toJson)),
    ("explored", Json.arr (c.explored.map ExploredRef.toJson)),
    ("translation", Json.str translation)]

end Leanto.Contract
