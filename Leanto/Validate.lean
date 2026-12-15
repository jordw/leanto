import Lean
import Leanto.IR
import Leanto.Transcribe

/-!
# Translation validation (`leanto gen --validate`, `leanto validate`; proofs-0.8 M2)

For each exported function `f` of a module, the typed transcription `f_ir` of
its plain IR (`Leanto.Transcribe`, before the self tail call loop) is elaborated in the
module's environment, and `f = f_ir` is proved by a ladder of tactics
(`tactics`). The verdict is *proved* when one tactic's proof elaborates with no
error and `#print axioms` reports only Lean's classical core (`allowedAxioms`).
Everything else is *tested only*, with its reason: the printer refused the
function, its transcription does not elaborate, or no tactic proved the
equation.

The label names the plain IR. It does not say that the generated code is
proved: the printers and the backends are trusted (proposals/proofs-0.8.md,
"What stays trusted").

Elaboration runs in-process (`Lean.Elab.process`) in the environment `leanto`
imported. Hint lemmas (Correctness/Validate/Hints.lean) are used when that
environment has them (`hintLemmas`); a host project does not, and gets the
tactics without them.
-/

namespace Leanto.Validate

open Lean

/-- The label of a function whose translation is proved. -/
def labelProved : String :=
  "leanto: translation proved (pre-pass IR = source, mechanically checked)"

/-- The label of a function whose translation is not proved, with the reason. -/
def labelTested (why : String) : String :=
  s!"leanto: translation tested only ({why})"

/-- One function's verdict: proved, or the reason it is not. -/
structure Verdict where
  fn : Name
  proved : Bool
  /-- why the translation is not proved (one line; empty when it is) -/
  why : String := ""
  /-- for `leanto validate --verbose`: the first error of the failed proof -/
  detail : String := ""

def Verdict.label (v : Verdict) : String :=
  if v.proved then labelProved else labelTested v.why

/-- The axioms a proof of `f = f_ir` may use. Anything else (`sorryAx`, and
`Lean.ofReduceBool` from `native_decide`) makes it no proof. -/
def allowedAxioms : List String := ["propext", "Classical.choice", "Quot.sound"]

/-- Hint lemmas the tactics may use when the environment imports them: the
proved lemmas of Correctness/Validate/Hints.lean that are safe as simp lemmas
(a host project does not have them, and gets the tactics without them).
`foldl_acc_add` is not one: its right-hand side is a `foldl` of the same shape,
so simp would loop on it. -/
def hintLemmas : List Name := [
  `Correctness.Validate.Hints.int_neg_eq, `Correctness.Validate.Hints.int_sub_eq,
  `Correctness.Validate.Hints.negSucc_eq, `Correctness.Validate.Hints.forIn_array_foldl]

/-- The name the hint module has in the environment, if `gen --validate`
imports it (`Cli.loadEnv`). -/
def hintModule : Name := `Correctness.Validate.Hints

/-- A text on one line, cut to a length a label can carry. -/
def oneLine (s : String) : String :=
  let s := (s.replace "\n" " ").trimAscii.toString
  if s.length > 160 then (s.take 160).toString ++ "…" else s

/-- The text of each error message in `msgs`. -/
def errorTexts (msgs : MessageLog) : IO (List String) := do
  let mut out : List String := []
  for m in msgs.toList do
    if m.severity == .error then
      out := out ++ [← m.toString]
  return out

/-- Elaborate `text` in `env`: the environment it leaves, and its messages. An
exception is a failure too (`Except.error`), so no attempt can abort `gen`. -/
def elabChunk (text : String) (env : Environment) : IO (Environment × Except String MessageLog) := do
  try
    let (env', msgs) ← Lean.Elab.process text env {}
    return (env', .ok msgs)
  catch e =>
    return (env, .error (toString e))

/-- The axioms `#print axioms` reports in `text`, if it reports any. -/
def axiomsIn (text : String) : Option (List String) :=
  match text.splitOn "depends on axioms: [" with
  | [_, rest] => some ((rest.takeWhile (· != ']')).toString.splitOn ", ")
  | _ => if (text.splitOn "does not depend on any axioms").length > 1 then some [] else none

/-- The tactics that may prove `f = g` (`g` the transcription of `f`, `arity`
its explicit arguments), in the order tried; each is tried on its own, in a
chunk of its own, so a failed attempt leaves nothing behind (some tactics log
their errors and go on, and a logged error would fail a later attempt that
succeeds). Any tactic that closes the goal proves the equation, so the order
only changes the speed.

`lemmas` are simp lemmas the proof may use: the hint lemmas the environment
has, and the equations of the callees proved before, so a caller's
transcription rewrites to a callee's.

The rungs:
* `rfl`;
* a recursive function (`arity > 0`): `fun_induction` and `simp_all` with the
  transcription in the simp set (it closes the cases that unfold it once);
* the same with the transcription unfolded once instead, and its `if`s and
  `match`es split, with a closing `rfl`, a bound for an `if` that the
  hypotheses refute (`intros; exfalso; omega`), once with `dsimp` to reduce
  its `have`s and once with `unfold`: each form closes functions the other
  does not;
* `fun_induction` with the transcription unfolded once and `simp_all` (the
  transcription is not in the simp set: a recursive one loops there);
* a function with no recursion: `unfold` both sides and `simp_all`, then with
  its `match`es and `if`s split. -/
def tactics (f g : Name) (arity : Nat) (lemmas : List String) : List String := Id.run do
  let fs := toString f
  let gs := toString g
  let argText := " ".intercalate ((List.range arity).map (s!"v{·}"))
  -- `g` is a simp lemma only where it is not unfolded already: a recursive
  -- `g` unfolded by `simp_all` loops (up to the heartbeat limit)
  let simpSet := ", ".intercalate (gs :: "beq_iff_eq" :: lemmas)
  let simpSetUnfolded := ", ".intercalate ("beq_iff_eq" :: lemmas)
  let fi := s!"fun_induction {fs} {argText}"
  let mut rungs : List String := ["rfl"]
  if arity > 0 then
    rungs := rungs ++ [
      s!"{fi} <;> simp_all [{simpSet}] <;> done",
      s!"{fi} <;> (try dsimp only [{gs}]) <;> (try split) <;> (try split) <;> (try simp_all [{simpSetUnfolded}]) <;> (try rfl) <;> (try omega) <;> (try (intros; exfalso; omega)) <;> done",
      s!"{fi} <;> (try unfold {gs}) <;> (try split) <;> (try split) <;> (try simp_all [{simpSetUnfolded}]) <;> (try rfl) <;> (try omega) <;> (try (intros; exfalso; omega)) <;> done",
      s!"{fi} <;> unfold {gs} <;> simp_all [{simpSetUnfolded}] <;> done"]
  -- a function with no recursion: unfolded, and its matches and `if`s split
  -- (a `match` in the source against an `if` in the transcription)
  rungs := rungs ++ [
    s!"unfold {fs} {gs}; (try simp_all [{simpSetUnfolded}]); (try rfl); done",
    s!"unfold {fs} {gs}; (repeat' split) <;> (try simp_all [{simpSetUnfolded}]) <;> (try rfl) <;> (try omega) <;> done"]
  return rungs

/-- The command `theorem leantoValidate<k> : f = g`, proved by `tactic` (after
`funext` of the arguments), with the `#print axioms` that checks it. -/
def theoremText (k : Nat) (f g : Name) (arity : Nat) (tactic : String) : String :=
  let fs := toString f
  let gs := toString g
  let argText := " ".intercalate ((List.range arity).map (s!"v{·}"))
  let intro := if arity > 0 then s!"  funext {argText}\n" else ""
  "set_option maxRecDepth 2000 in\n" ++
  s!"theorem leantoValidate{k} : {fs} = {gs} := by\n{intro}  {tactic}\n" ++
  s!"#print axioms leantoValidate{k}\n"

/-- The verdict of `fn` from the messages of its proof chunk. -/
def verdictOf (fn : Name) (r : Except String MessageLog) : IO Verdict := do
  let msgs ← match r with
    | .error e => return { fn, proved := false, why := "no proof of the transcription by the automation",
                           detail := oneLine e }
    | .ok msgs => pure msgs
  let errs ← errorTexts msgs
  unless errs.isEmpty do
    return { fn, proved := false, why := "no proof of the transcription by the automation",
             detail := oneLine (errs.headD "") }
  let mut axs : Option (List String) := none
  for m in msgs.toList do
    if m.severity == .information then
      if let some l := axiomsIn (← m.toString) then axs := some l
  match axs with
  | none => return { fn, proved := false, why := "the axioms of the proof were not reported" }
  | some l =>
    match l.filter (!allowedAxioms.contains ·) with
    | [] => return { fn, proved := true }
    | bad :: _ => return { fn, proved := false, why := s!"the proof uses the axiom {bad}" }

/-- `verdicts` from given transcriptions: `parts` is `transcribeParts fns`, or
a changed one (the test of a wrong transcription, tests/validate/Mutant.lean). -/
def verdictsOf (env : Environment) (fns : Array IR.FnDecl)
    (parts : Array (IR.FnDecl × Except String String)) : IO (Array Verdict) := do
  let mut env := env
  let mut byName : Std.HashMap Name Verdict := {}
  let mut todo : Array (IR.FnDecl × String) := #[]
  for (f, r) in parts do
    match r with
    | .ok t => todo := todo.push (f, t)
    | .error why =>
      byName := byName.insert f.name { fn := f.name, proved := false, why := "not transcribed: " ++ oneLine why }
  -- the printed definitions elaborate in rounds: one whose callee is not
  -- yet in the environment waits for the next round
  let mut printed : Array (IR.FnDecl × Name) := #[]
  let mut changed := true
  while changed && !todo.isEmpty do
    changed := false
    let mut rest : Array (IR.FnDecl × String) := #[]
    for (f, t) in todo do
      let (env', r) ← elabChunk t env
      let ok ← match r with
        | .ok msgs => pure (← errorTexts msgs).isEmpty
        | .error _ => pure false
      if ok then
        env := env'
        changed := true
        if let .ok g := Transcribe.irName f.name then printed := printed.push (f, g)
      else
        rest := rest.push (f, t)
    todo := rest
  for (f, _) in todo do
    byName := byName.insert f.name { fn := f.name, proved := false, why := "the transcription does not elaborate" }
  -- the proofs, callees first (`printed` is in elaboration order): a proved
  -- equation is a simp lemma for the callers after it
  let mut proved : Array String := #[]
  let mut k := 0
  for (f, g) in printed do
    let lemmas := (hintLemmas.filter env.contains).map toString ++ proved.toList
    let mut verdict : Verdict := { fn := f.name, proved := false, why := "no proof of the transcription by the automation" }
    for tac in tactics f.name g f.params.length lemmas do
      let (env', r) ← elabChunk (theoremText k f.name g f.params.length tac) env
      let v ← verdictOf f.name r
      if v.proved then
        env := env'
        proved := proved.push s!"leantoValidate{k}"
        verdict := v
        break
      verdict := { v with why := "no proof of the transcription by the automation" }
    byName := byName.insert f.name verdict
    k := k + 1
  return fns.map fun f =>
    byName.getD f.name { fn := f.name, proved := false, why := "not validated" }

/-- The verdicts of the exported functions `fns` of a module: their plain IR
printed (`Leanto.Transcribe.transcribeParts`), each transcription elaborated
in `env`, and each equation proved. Returns one verdict per function of
`fns`, in order. -/
def verdicts (env : Environment) (fns : Array IR.FnDecl) : IO (Array Verdict) := do
  let (parts, _) ← (Transcribe.transcribeParts fns).toIO
    { fileName := "<leanto>", fileMap := default } { env }
  verdictsOf env fns parts

/-- `mods` with each exported function's `validated` label set from `vs`
(one verdict per exported function). -/
def attach (mods : Array IR.Module) (vs : Array Verdict) : Array IR.Module :=
  let byName : Std.HashMap Name Verdict := vs.foldl (fun m v => m.insert v.fn v) {}
  mods.map fun m => { m with fns := m.fns.map fun f =>
    if f.exported then
      { f with validated := some ((byName[f.name]?.map Verdict.label).getD (labelTested "not validated")) }
    else f }

end Leanto.Validate
