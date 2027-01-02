import Leanto.Cli.Gen.CrossModel
import Leanto.Frontend.Deep

/-! The first stage of `leanto gen`: a module's functions, translated and proved to the core. Languages that translate alike share it. -/
namespace Leanto.Cli.Gen
open Lean Meta Leanto.Frontend Leanto.Core Leanto.Verification Leanto.Backend

/-- `Module.lean:line` of a declaration. -/
def place (n : Name) : CoreM String := do
  let env ← getEnv
  let some m := (env.getModuleIdxFor? n).bind fun i => env.header.moduleNames[i]? | return ""
  let file := path (m.components.map (·.toString)) ++ ".lean"
  let some r ← findDeclarationRanges? n | return s!"{file}: "
  return s!"{file}:{r.range.pos.line}:{r.range.pos.column + 1}: "

/-- A module's exported functions, and what was made of them for hosts (Leanto/Frontend/HostTwin.lean). -/
structure Exports where
  mod : Name
  roots : List Name
  /-- By function: the one over arrays that the host's calls go to. -/
  twinOf : List (Name × Name) := []
  /-- By type: the one with arrays in it. -/
  twinTypes : List (Name × Name) := []
  /-- The functions that have none, and why. -/
  noTwin : List (Name × String) := []

/-- The parts of the module's name. -/
def Exports.parts (x : Exports) : List String := x.mod.components.map (·.toString)
/-- All that is translated: the functions and their twins. -/
def Exports.all (x : Exports) : List Name := x.roots ++ x.twinOf.map (·.2)
/-- With the functions `rs` alone. -/
def Exports.only (x : Exports) (rs : List Name) : Exports := { x with roots := rs, twinOf := x.twinOf.filter (rs.contains ·.1) }

/-- How far a gen goes. -/
inductive Depth where
  /-- The text alone, of what is proved elsewhere or was before. -/
  | print
  /-- Also that the translation can be proved: the proof is made, and the kernel doesn't check it. Nothing may be said to be proved. -/
  | core
  /-- Every proof, checked. -/
  | all
  deriving BEq

/-- The module's program, for the languages with `forms` or those without. -/
structure Core where
  forms : Bool
  /-- what no variable of it is called, where one would have been (`Target.words`) -/
  words : List String := []
  st : St
  /-- What its theorems are named after. -/
  base : Name

/-- The functions of the program that `from_` get to, by their names in it. Those of `others` are among them, and what only these call isn't. -/
def reached (st : St) (from_ others : List String) : List String := Id.run do
  let mut reach := from_
  let mut frontier := from_
  while !frontier.isEmpty do
    let mut next : List String := []
    for n in frontier do
      match st.fns.toList.find? (·.name == n) with
      | some fn =>
        for c in callsOf fn.code do
          unless reach.contains c do
            reach := reach ++ [c]
            unless others.contains c do next := next ++ [c]
      | none => pure ()
    frontier := next
  return reach

/-- With what the printers need to know of other models' files and of twins. What a model that this one uses has is left out: its file
carries that, exported as its core layer, and this one's file imports it. -/
def forPrinters (env : Environment) (o : Opts) (x : Exports) (st : St) : St :=
  let depModels := o.deps.map (·.model)
  -- (a type of a model further down is in that model's file: one more of it here would be another type)
  let lower := (below o).map (·.model)
  let theirs : List String := st.plain.toList.filterMap fun (lean, plain) =>
    match Leanto.declModel env lean with
    | some m => if depModels.contains m && Leanto.isPublic env lean then some plain else none
    | none => none
  let roots : List String := (x.all.filterMap fun r => (st.plain.toList.find? (fun x => x.1 == r)).map (·.2)).eraseDups
  let reach := reached st roots theirs
  let omitTypes : List Name := st.types.toList.filterMap fun ti => do
    let c ← ti.lean.getAppFn.constName?
    let m ← Leanto.declModel env c
    if depModels.contains m || lower.contains m then some c else none
  { st with
    omitFns := (st.fns.toList.map (·.name)).filter fun n => !reach.contains n || theirs.contains n
    -- a dependency's type is omitted, and so is its twin (the dependency's file has both)
    omitTypes := omitTypes ++ x.twinTypes.filterMap fun (o, tw) => if omitTypes.contains o then some tw else none
    twins := x.twinOf.filterMap fun (f, tw) => return (← st.plain.find? f, ← st.plain.find? tw)
    twinTypes := x.twinTypes.map (·.1)
    deps := o.deps.map fun d => (d.model, d.module) }

/-- Translates the module's functions, and proves them to the core as `depth` says. -/
def coreOf (forms : Bool) (words : List String) (o : Opts) (x : Exports) (depth : Depth) : MetaM Core := do
  let t0 ← IO.monoMsNow
  progress s!"translating {x.all.length} functions (and what they call)..."
  let plain ← translateAll x.all forms
  -- (the languages share one translation unless a variable has a name that this one can't have)
  let words := if words.any (plain.used.contains ·.toName) then words else []
  let st := forPrinters (← getEnv) o x (← if words.isEmpty then pure plain else translateAll x.all forms words)
  -- (before the proofs, which take very long of one)
  notTooDeep (Backend.cfgOf st) st
  let t1 ← IO.monoMsNow
  smallLog s!"translated in {t1 - t0} ms"
  progress s!"translated in {secs (t1 - t0)}; proving to the core..."
  let base := `leanto ++ (if forms then `core else `coreStatements) ++ (if words.isEmpty then .anonymous else `words) ++ x.mod
  match depth with
  | .print => pure ()
  | .core => withOptions (debug.skipKernelTC.set · true) (proveAll base st false)
  | .all => proveAll base st false
  let t2 ← IO.monoMsNow
  smallLog s!"proved to the core in {t2 - t1} ms"
  progress s!"proved to the core in {secs (t2 - t1)}"
  return { forms, words, st, base }

end Leanto.Cli.Gen
