import Lean
import Leanto.IR
import Leanto.Transcribe
import Leanto.Denote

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
  /-- the kernel accepted `f_ir` as the denotation of the plain IR's body
  (`Leanto.Denote.FnOk`, against one meaning of all the module's denoted
  functions): link 1 needs no transcription hypothesis for it -/
  denoted : Bool := false
  /-- why it is not denoted (one line; empty when it is) -/
  denWhy : String := ""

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
def theoremText (k : Nat) (f g : Name) (arity : Nat) (tactic : String)
    (binders : Option (List Transcribe.Binder) := none) : String :=
  let fs := toString f
  let gs := toString g
  let argText := " ".intercalate ((List.range arity).map (s!"v{·}"))
  let intro := if arity > 0 then s!"  funext {argText}\n" else ""
  match binders with
  | none =>
    "set_option maxRecDepth 2000 in\n" ++
    s!"theorem leantoValidate{k} : {fs} = {gs} := by\n{intro}  {tactic}\n" ++
    s!"#print axioms leantoValidate{k}\n"
  | some bs =>
    -- type parameters: the equation of the functions with every binder
    -- explicit, and `funext` of all of them (the explicit ones `v<i>`)
    let names := Id.run do
      let mut out : List String := []
      let mut i := 0
      let mut j := 0
      for b in bs do
        match b with
        | .explicit => out := out ++ [s!"v{i}"]; i := i + 1
        | _ => out := out ++ [s!"t{j}"]; j := j + 1
      return out
    let intro := if names.isEmpty then "" else s!"  funext {" ".intercalate names}\n"
    "set_option maxRecDepth 2000 in\n" ++
    s!"theorem leantoValidate{k} : @{fs} = @{gs} := by\n{intro}  {tactic}\n" ++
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

/-! ## Link 1 without the hypothesis: the denotation (Leanto/Denote.lean)

For the printed functions whose types the denotation covers, one meaning `G`
of them all is stated (`leantoDenG<i>`: each function's name, its covered
parameter and result types, and its printed `f_ir`, uncurried), and for each
one `FnOk G params ret body sem` is proved, with `params ret body` its plain
IR as a term (`ToExpr`), by `refine ⟨_, rfl, ?_⟩` (the denotation computes)
and one unfolding of `f_ir` (`f_ir.eq_def`) closed by `kernel_rfl` (the kernel
checks that the unfolded `f_ir` is the denotation), against the part of `G` the
body looks up (itself and its callees, `Fns.cons`), each entry shown to be
`G`'s by the kernel (`Sub_cons`). A function that fails is
dropped from `G`, with every function that calls it, and the rest are proved
again against the smaller `G`, until all of `G` is proved: that is `GOk` for the
program (Correctness/Transcription/Sound.lean), so `transcription_faithful`
holds for each of them. -/

/-- Add the definition `n : ty := val` (checked by the kernel). -/
def addDef (env : Environment) (n : Name) (ty val : Expr) : IO (Except String Environment) := do
  try
    let decl := Declaration.defnDecl
      { name := n, levelParams := [], type := ty, value := val, hints := .abbrev, safety := .safe }
    let (_, st) ← (Lean.addDecl decl).toIO { fileName := "<leanto>", fileMap := default } { env }
    return .ok st.env
  catch e => return .error (toString e)

/-- An IR type's head, for a reason. -/
def tyHead : IR.Ty → String
  | .nat => "Nat" | .int => "Int" | .bool => "Bool" | .string => "String" | .unit => "Unit"
  | .float => "Float" | .char => "Char" | .uint b => s!"UInt{b}" | .sint b => s!"Int{b}"
  | .list t => s!"List {tyHead t}" | .array _ => "Array" | .option t => s!"Option {tyHead t}"
  | .except .. => "Except" | .prod a b => s!"({tyHead a} × {tyHead b})" | .map .. => "HashMap"
  | .tmap .. => "TreeMap" | .fn .. => "a function type" | .named .. => "a structure or inductive"
  | .var _ => "a type parameter" | .index => "index" | .bounded _ => "Nat53/Int53"
  | .strBuf => "string buffer"

/-- The first IR type in `t` the denotation does not cover. -/
def tyWhy (t : IR.Ty) : String :=
  match t with
  | .list u | .option u => if (Denote.ofTy u).isSome then s!"type {tyHead t}" else tyWhy u
  | .prod a b => if (Denote.ofTy a).isNone then tyWhy a else if (Denote.ofTy b).isNone then tyWhy b
    else s!"type {tyHead t}"
  | _ => s!"type {tyHead t}"

/-- Whether the denotation has the primitive `op` at some result type. -/
def primCovered (op : IR.Prim) : Bool :=
  Denote.isHinted op ||
    [Denote.STy.nat, .int, .bool, .string, .list .nat, .prod .nat .nat].any fun t => (Denote.denPrim (U := ⟨fun _ => none, []⟩) op t).isSome

mutual
/-- The first construct of an expression outside the denotation's subset
(syntactic: a diagnostic for `validate --verbose`, not part of any proof). -/
partial def exprWhy : IR.Expr → Option String
  | .var _ => none
  | .lit l => match l with
    | .nat _ | .str _ | .bool _ | .unit => none
    | _ => some "a literal of a type it does not cover"
  | .call _ args => args.findSome? exprWhy
  | .prim op args =>
    if primCovered op then args.findSome? exprWhy else some s!"primitive {repr op}"
  | e => some s!"expression {Transcribe.exprKind e}"

/-- The first construct of a block outside the denotation's subset. -/
partial def blockWhy : List IR.Stmt → Option String
  | [] => none
  | .return_ e :: _ => exprWhy e
  | .if_ c t e :: _ => (exprWhy c).orElse fun _ => (blockWhy t).orElse fun _ => blockWhy e
  | .match_ sc ty arms d :: _ =>
    match ty with
    | .list _ | .option _ =>
      if (Denote.ofTy ty).isNone then some s!"match on {tyWhy ty}" else
      (exprWhy sc).orElse fun _ => (arms.findSome? fun (.mk _ _ b) => blockWhy b).orElse fun _ =>
        d.bind blockWhy
    | _ => some s!"match on {tyHead ty}"
  | .let_ _ ty e :: rest =>
    if (Denote.ofTy ty).isNone then some s!"let of {tyWhy ty}" else
    (exprWhy e).orElse fun _ => blockWhy rest
  | s :: _ => some s!"form {Transcribe.stmtKind s}"
end

/-- The term `x.2.2…1` that is the `i`-th argument of an uncurried tuple. -/
def argProj (i : Nat) : String := "x" ++ String.join (List.replicate i ".2") ++ ".1"

/-- The functions of `printed` that the kernel accepts as the denotation of
their plain IR, and why each other one is not. `univText` defines
`leantoDenU`, the universe of the program's user types. -/
def denotedOf (env : Environment) (printed : Array (IR.FnDecl × Name))
    (univText : String := "noncomputable def leantoDenU : Leanto.Denote.Univ := ⟨fun _ => none, []⟩\n") :
    IO (Std.HashMap Name String) := do
  let mut env := env
  let mut why : Std.HashMap Name String := {}
  -- the universe of user types
  let (envU, resU) ← elabChunk univText env
  let errU ← match resU with
    | .ok msgs => pure ((← errorTexts msgs).head?)
    | .error e => pure (some e)
  if let some e := errU then
    for (f, _) in printed do
      why := why.insert f.name s!"the universe of user types does not elaborate: {oneLine e}"
    return why
  env := envU
  -- the candidates: covered types, and their IR, name and meaning in the environment
  let mut cands : Array (IR.FnDecl × Name × Nat) := #[]
  let mut k := 0
  for (f, g) in printed do
    k := k + 1
    let some ps := f.params.mapM (Denote.ofTy ·.2)
      | why := why.insert f.name s!"a parameter of {(f.params.find? (Denote.ofTy ·.2 |>.isNone)).map (tyWhy ·.2) |>.getD "?"}"
    let some r := Denote.ofTy f.ret
      | why := why.insert f.name s!"a result of {tyWhy f.ret}"
    let irTy := ToExpr.toTypeExpr (α := List (String × IR.Ty) × IR.Ty × List IR.Stmt)
    let r1 ← addDef env (.mkSimple s!"leantoDenIr{k}") irTy (toExpr (f.params, f.ret, f.body))
    let .ok env1 := r1 | why := why.insert f.name "its IR is not a term"
    let r2 ← addDef env1 (.mkSimple s!"leantoDenName{k}") (ToExpr.toTypeExpr (α := Name)) (toExpr f.name)
    let .ok env2 := r2 | why := why.insert f.name "its name is not a term"
    let args := " ".intercalate ((List.range f.params.length).map argProj)
    let fn := if f.params.isEmpty then s!"fun _ => {g}" else s!"fun x => {g} {args}"
    let semText := s!"noncomputable def leantoDenSem{k} : Leanto.Denote.FnSem leantoDenU := " ++
      s!"⟨[{", ".intercalate (ps.map (·.text))}], {r.text}, {fn}⟩\n"
    let (env3, res) ← elabChunk semText env2
    let err ← match res with
      | .ok msgs => pure ((← errorTexts msgs).head?)
      | .error e => pure (some e)
    if let some e := err then
      why := why.insert f.name s!"its meaning does not elaborate: {oneLine e}"
      continue
    env := env3
    cands := cands.push (f, g, k)
  -- the rounds: a function that fails leaves `G` with its callers
  let mut live := cands
  let mut round := 0
  let mut done := false
  while !done && !live.isEmpty do
    round := round + 1
    done := true
    -- a chain of small definitions, each deferring to the one before: one
    -- `if` per function in a single term exceeds the elaborator's recursion
    -- depth on a large program
    let mut gText := s!"noncomputable def leantoDenG{round}_0 : Leanto.Denote.Fns leantoDenU := fun _ => none\n"
    let mut prev := s!"leantoDenG{round}_0"
    for (_, _, j) in live do
      gText := gText ++ s!"noncomputable def leantoDenG{round}_{j} : Leanto.Denote.Fns leantoDenU := fun n =>\n" ++
        s!"  if n = leantoDenName{j} then some leantoDenSem{j} else {prev} n\n"
      prev := s!"leantoDenG{round}_{j}"
    gText := gText ++ s!"noncomputable def leantoDenG{round} : Leanto.Denote.Fns leantoDenU := {prev}\n"
    let (envG, resG) ← elabChunk gText env
    let errG ← match resG with
      | .ok msgs => pure ((← errorTexts msgs).head?)
      | .error e => pure (some e)
    if let some e := errG then
      for (f, _, _) in live do
        why := why.insert f.name s!"the meaning of the module's functions does not elaborate: {oneLine e}"
      live := #[]
      break
    env := envG
    let mut failed : Array Name := #[]
    let index : Std.HashMap Name Nat := live.foldl (fun m (f, _, j) => m.insert f.name j) {}
    for (f, g, j) in live do
      let args := " ".intercalate ((List.range f.params.length).map argProj)
      -- the part of `G` the body looks up: itself and its callees, so the
      -- denotation computes against a few names (`GOk` takes a part of `G`,
      -- Correctness/Transcription/Sound.lean); each entry is `G`'s, by the kernel
      let part := ((f.name :: Transcribe.callsS f.body).eraseDups).filterMap (index[·]?)
      let gPart := part.foldr (fun i acc => s!"(Leanto.Denote.Fns.cons leantoDenName{i} leantoDenSem{i} {acc})")
        "(Leanto.Denote.Fns.nil (U := leantoDenU))"
      let subProof := part.foldr (fun _ acc => s!"(Leanto.Denote.Sub_cons (by kernel_rfl) {acc})")
        "(Leanto.Denote.Sub_nil _)"
      let thm := s!"theorem leantoDen{round}_{j} : ∃ G', Leanto.Denote.Sub G' leantoDenG{round} ∧ " ++
        s!"Leanto.Denote.FnOk G' leantoDenIr{j}.1 leantoDenIr{j}.2.1 leantoDenIr{j}.2.2 leantoDenSem{j} := by\n" ++
        s!"  refine ⟨{gPart}, {subProof}, ?_⟩\n" ++
        s!"  refine ⟨_, rfl, ?_⟩\n  intro x\n" ++
        s!"  first\n    | exact ({g}.eq_def {args}).trans (by kernel_rfl)\n    | kernel_rfl\n" ++
        s!"#print axioms leantoDen{round}_{j}\n"
      let (env', r) ← elabChunk thm env
      let v ← verdictOf f.name r
      if v.proved then
        env := env'
      else
        failed := failed.push f.name
        -- the first step fails when the denotation does not compute (a form,
        -- primitive or call outside it); the second when the kernel finds
        -- the unfolded `f_ir` is not the denotation
        let first := (v.detail.splitOn "denFn").length > 1
        why := why.insert f.name (if first then s!"outside the denotation: {(blockWhy f.body).getD "a call of a function not denoted"}"
          else s!"the kernel does not find f_ir to be its body's denotation ({v.detail})")
    unless failed.isEmpty do
      done := false
      -- the callers of a failed function fail with it
      let mut gone := failed
      let mut changed := true
      while changed do
        changed := false
        for (f, _, _) in live do
          if !gone.contains f.name && (Transcribe.callsS f.body).any gone.contains then
            gone := gone.push f.name
            why := why.insert f.name s!"calls a function that is not denoted"
            changed := true
      live := live.filter fun (f, _, _) => !gone.contains f.name
  let mut out : Std.HashMap Name String := why
  for (f, _, _) in live do out := out.insert f.name ""
  return out

/-- `verdicts` from given transcriptions: `parts` is `transcribeParts fns`, or
a changed one (the test of a wrong transcription, tests/validate/Mutant.lean). -/
def verdictsOf (env : Environment) (fns : Array IR.FnDecl)
    (parts : Array (IR.FnDecl × Except String String))
    (foldLemmas : Std.HashMap Name String := {}) : IO (Array Verdict) := do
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
      let (env', r) ← if t.startsWith "-- " then pure (env, .ok {}) else elabChunk t env
      let ok ← match r with
        | .ok msgs => pure (← errorTexts msgs).isEmpty
        | .error _ => pure false
      -- a function of a mutual block is printed with the block (its own
      -- text is a comment): it waits until the block is in the environment
      let inEnv := match Transcribe.irName f.name with
        | .ok g => env'.contains g
        | .error _ => true
      if ok && inEnv then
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
  -- each Lean mutual block's joint proof, by its first function: its index
  -- and the block, or none when it was not found
  let mut mutualProofs : Std.HashMap Name (Option (Nat × List Name)) := {}
  for (f, g) in printed do
    let lemmas := (hintLemmas.filter env.contains).map toString ++ proved.toList
    let mut verdict : Verdict := { fn := f.name, proved := false, why := "no proof of the transcription by the automation" }
    -- a helper lowering made has no Lean function to be equal to: its
    -- transcription is only what its callers' transcriptions call
    if !env.contains f.name then
      byName := byName.insert f.name
        { verdict with why := "a helper lowering made: no Lean function to prove it equal to" }
      -- a loop's helper: the fold it computes (`Transcribe.foldLemma`), proved
      -- here, is a simp lemma for its callers' proofs
      if let some l := foldLemmas[f.name]? then
        let (env', r) ← elabChunk l env
        let ok ← match r with
          | .ok msgs => pure (← errorTexts msgs).isEmpty
          | .error _ => pure false
        if ok then
          env := env'
          proved := proved.push s!"{g}_fold"
      k := k + 1
      continue
    -- a function of a Lean mutual block: the block's equations, proved
    -- together by its `mutual_induct`, give this one's
    let group := match env.find? f.name with
      | some (.defnInfo d) => if d.all.length > 1 then d.all else []
      | _ => []
    if !group.isEmpty then
      let key := group.head!
      unless mutualProofs.contains key do
        let members := group.filterMap fun h => printed.find? (·.1.name == h)
        let res ← if members.length != group.length then pure none else do
          let m := mutualProofs.size
          let stmt := " ∧ ".intercalate (members.map fun (fd, gd) =>
            let vs := (List.range fd.params.length).map (s!"v{·}")
            if vs.isEmpty then s!"({fd.name} = {gd})"
            else s!"(∀ {" ".intercalate vs}, {fd.name} {" ".intercalate vs} = {gd} {" ".intercalate vs})")
          let unfolds := " | ".intercalate (members.map fun (_, gd) => s!"rw [{gd}.eq_def]")
          let defs := ", ".intercalate (members.map fun (fd, _) => toString fd.name)
          let extra := if lemmas.isEmpty then "" else ", " ++ ", ".intercalate lemmas
          let finishers := [s!"simp_all [{defs}{extra}]",
            s!"simp_all [{defs}, Bool.beq_eq_decide_eq, bne{extra}] <;> (try split) <;> (try simp_all) <;> (try omega)",
            s!"(simp [{defs}{extra}] <;> simp_all)",
            s!"(simp only [{defs}] <;> split <;> simp_all [{extra.drop 2}])"]
          let mut got : Option Nat := none
          for fin in finishers do
            let thm := "set_option maxRecDepth 2000 in\n" ++
              s!"theorem leantoMut{m} : {stmt} := by\n" ++
              s!"  apply {key}.mutual_induct <;> intros <;> (first | {unfolds}) <;> {fin}\n" ++
              s!"#print axioms leantoMut{m}\n"
            let (env', r) ← elabChunk thm env
            if (← verdictOf key r).proved then
              env := env'
              got := some m
              break
          pure got
        mutualProofs := mutualProofs.insert key (res.map fun m => (m, group))
      if let some (some (m, grp)) := mutualProofs[key]? then
        let i := grp.idxOf f.name
        let n := grp.length
        let proj := String.join (List.replicate i ".2") ++ (if i + 1 < n then ".1" else "")
        let args := " ".intercalate ((List.range f.params.length).map (s!"v{·}"))
        let (env', r) ← elabChunk (theoremText k f.name g f.params.length s!"exact leantoMut{m}{proj} {args}") env
        let v ← verdictOf f.name r
        if v.proved then
          env := env'
          proved := proved.push s!"leantoValidate{k}"
          byName := byName.insert f.name v
          k := k + 1
          continue
    for tac in tactics f.name g f.params.length lemmas do
      let bs := if f.typeParams.isEmpty then none
        else (env.find? f.name).map (Transcribe.binderKinds ·.type)
      let (env', r) ← elabChunk (theoremText k f.name g f.params.length tac bs) env
      let v ← verdictOf f.name r
      if v.proved then
        env := env'
        proved := proved.push s!"leantoValidate{k}"
        verdict := v
        break
      verdict := { v with why := "no proof of the transcription by the automation" }
    byName := byName.insert f.name verdict
    k := k + 1
  -- link 1 without the hypothesis: which transcriptions are their IR's denotation
  let den ← denotedOf env printed
  for (f, _) in printed do
    if let some v := byName[f.name]? then
      let w := den.getD f.name "not checked"
      byName := byName.insert f.name { v with denoted := w.isEmpty, denWhy := w }
  return fns.map fun f =>
    byName.getD f.name { fn := f.name, proved := false, why := "not validated" }

/-- The verdicts of the exported functions `fns` of a module: their plain IR
printed (`Leanto.Transcribe.transcribeParts`), each transcription elaborated
in `env`, and each equation proved. Returns one verdict per function of
`fns`, in order. -/
def verdicts (env : Environment) (fns : Array IR.FnDecl) : IO (Array Verdict) := do
  let ((parts, lemmas), _) ← (Transcribe.transcribeAll fns).toIO
    { fileName := "<leanto>", fileMap := default } { env }
  verdictsOf env fns parts lemmas

/-- `mods` with each exported function's `validated` label set from `vs`
(one verdict per exported function). -/
def attach (mods : Array IR.Module) (vs : Array Verdict) : Array IR.Module :=
  let byName : Std.HashMap Name Verdict := vs.foldl (fun m v => m.insert v.fn v) {}
  mods.map fun m => { m with fns := m.fns.map fun f =>
    if f.exported then
      { f with validated := some ((byName[f.name]?.map Verdict.label).getD (labelTested "not validated")) }
    else f }

end Leanto.Validate
