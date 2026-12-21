import Lean
import Std.Data.HashSet
import Std.Data.HashMap
import Leanto.Json
import Leanto.JsonDecode
import Leanto.Workflow
import Leanto.Machine.Chunks
import Leanto.Machine.Parallel

namespace Leanto

namespace Machine

variable {σ ι : Type} (m : Machine σ ι)

/-! ## One check, as `leanto check` runs it -/

/-- The outcome of checking one machine: success (or inconclusive at
the bound, see `inconclusive`), the states and transitions counted and
whether the certificates were re-checked; or a failure whose `text`
carries the counterexample (or stuck-state) trace. -/
structure Outcome where
  ok : Bool
  /-- What failed, for `@[leanto_mutant]`: `"invariant"`, `"liveness"`,
  `"vacuous"` (a liveness trigger never reached), `"stuck"` (no settled
  state reachable), `"audit"`, `"refused"` or `"internal"`; `""` on a pass.
  `failureProp` is the name of the property that failed (the invariant or
  liveness name, or `"stuck"`). -/
  failureKind : String := ""
  failureProp : String := ""
  /-- How symmetry was treated, for the summary: `""` (none) or a short
  phrase such as `audited` (the runtime audit ran; the soundness theorem
  is the machine author's `IsSymmetry`/`certifiedBy` proof, if any). -/
  symmetry : String := ""
  /-- A liveness lasso lay wholly in `atBound` states: not a pass and
  not a bug. `leanto check` exits 3 for it (2 is already its usage-error
  code). -/
  inconclusive : Bool := false
  states : Nat := 0
  transitions : Nat := 0
  /-- Liveness properties that passed only by a `vacuousAllowed` entry
  (their trigger was never reached), for the verdict line. -/
  vacuousAllowed : List String := []
  text : String


/-- Check `m` (named `name`): search, re-check the visited set's
certificate, then the no-stuck-states ranking. The re-checks use the
hash-set/hash-map versions (`checkCertificateFast`,
`checkSettleCertificateFast`), equal to the list versions under a lawful
hash, so they are not quadratic in the number of states. Bounded model:
the result is about runs on `inputs` only. -/
def checkPlain [BEq σ] [BEq ι] [Hashable σ] [EncodeJson σ] [EncodeJson ι] (name : String) : Outcome := Id.run do
  let r := m.bfsPar
  let bounded := "bounded model: inputs from the machine's list only"
  match r.failure with
  | some (inv, bad) =>
    let (inputs, _) := m.pathTo r bad
    let t := m.traceTo name r bad
    return { ok := false, failureKind := "invariant", failureProp := inv,
             states := r.visitedList.length, transitions := r.transitions,
             text := s!"{name}: FAIL invariant \"{inv}\" after {inputs.length} input(s) ({bounded})\n" ++
               s!"shortest counterexample: {encodeJson t}\n" ++
               humanTraceText t "invariant violated" ++ "\n" }
  | none => pure ()
  if !m.checkCertificateFastPar r.visitedList then
    return { ok := false, states := r.visitedList.length, transitions := r.transitions,
             text := s!"{name}: internal error: the search's visited set fails its own certificate check\n" }
  let dist := m.settleDistancesPar r.visitedList
  let dmap := distMapOf dist
  match r.visitedList.find? (fun s => (dmap[s]?).isNone) with
  | some stuck =>
    let (inputs, _) := m.pathTo r stuck
    let t := m.traceTo name r stuck
    return { ok := false, failureKind := "stuck", failureProp := "stuck",
             states := r.visitedList.length, transitions := r.transitions,
             text := s!"{name}: FAIL no settled state is reachable from a reachable state, after {inputs.length} input(s) ({bounded})\n" ++
               s!"shortest trace to the stuck state: {encodeJson t}\n" ++
               humanTraceText t "stuck (no settled state reachable from here)" ++ "\n" }
  | none => pure ()
  if !m.checkSettleCertificateFastPar r.visitedList dist then
    return { ok := false, states := r.visitedList.length, transitions := r.transitions,
             text := s!"{name}: internal error: the ranking fails its own certificate check\n" }
  let okText := s!"{name}: OK: {r.visitedList.length} states, {r.transitions} transitions; " ++
             s!"every invariant holds and a settled state is reachable from every state ({bounded}; " ++
             "certificate re-checked, search not proved — discharge it with `native_decide` for a compiler-trusted theorem)\n"
  match m.checkLive name r with
  | .failed text prop kind =>
    return { ok := false, failureKind := kind, failureProp := prop,
             states := r.visitedList.length, transitions := r.transitions, text := text }
  | .inconclusive lines =>
    let incText := s!"{name}: INCONCLUSIVE (bound): {r.visitedList.length} states, {r.transitions} transitions; " ++
      s!"every invariant holds and a settled state is reachable from every state, but a liveness " ++
      s!"property is undecided at the bound ({bounded})\n"
    return { ok := false, inconclusive := true, states := r.visitedList.length,
             transitions := r.transitions, text := incText ++ lines }
  | .holds lines =>
    let allowed := m.live.filterMap fun l => match l.trigger with
      | some trig => if !r.visitedList.any trig && m.vacuousAllowed.any (·.1 == l.name) then some l.name else none
      | none => none
    return { ok := true, states := r.visitedList.length, transitions := r.transitions,
             vacuousAllowed := allowed, text := okText ++ lines }

/-! ## Checking a machine that declares a symmetry reduction -/

/-- Lift a path of canonical states `cs` (the quotient's shortest path,
`canon init` first) to a real run of `m` from `init`: at each step, an input
of the list whose real step lands in the next canonical state. Gives the
inputs and the real states (`init` first), or `none` if some step has no
such input (the declared symmetry is not one). -/
def liftPath [BEq σ] (c : σ → σ) (cs : List σ) : Option (List ι × List σ) := Id.run do
  match cs with
  | [] => return none
  | c0 :: rest =>
    if c m.init != c0 then return none
    let mut cur := m.init
    let mut ins : List ι := []
    let mut states : List σ := [m.init]
    for nxt in rest do
      let found := m.inputs.findSome? fun i => match m.step cur i with
        | some s' => if c s' == nxt then some (i, s') else none
        | none => none
      match found with
      | none => return none
      | some (i, s') => ins := i :: ins; states := s' :: states; cur := s'
    return some (ins.reverse, states.reverse)

/-- The real run `ins` from `init`, and the state it ends in. -/
def runInputs (ins : List ι) : Option σ :=
  ins.foldlM (fun s i => m.step s i) m.init

/-- The real counterexample to `target` (a canonical state of the quotient
search `r`), re-checked as a run of `m`: replayed from `init`, ending in a
state in `reached` terms of `ok`. `none` if the lift or the re-check fails. -/
def liftedTrace [BEq σ] [Hashable σ] (c : σ → σ) (q : Machine σ ι) (r : Result σ ι) (target : σ)
    (name : String) (ok : σ → Bool) : Option (Trace σ ι × σ) :=
  let (_, cs) := q.pathTo r target
  match m.liftPath c cs with
  | none => none
  | some (ins, states) =>
    match m.runInputs ins, states.getLast? with
    | some e, some l =>
      if e == l && ok e then
        some ({ machine := name,
                steps := states.zipIdx.map fun (s, k) =>
                  { state := s, input := if k == 0 then none else ins[k - 1]? } }, e)
      else none
    | _, _ => none

/-- Whether `t` is in the orbit of `s` under the maps of `symAudit` (the
group they generate, searched breadth-first; a bounded search, so an orbit
too large to enumerate counts as "not found"). -/
def inAuditOrbit [BEq σ] [Hashable σ] (s t : σ) : Bool := Id.run do
  if s == t || m.symAudit.any (fun a => a.state s == t) then return true
  let mut seen : Std.HashSet σ := (∅ : Std.HashSet σ).insert s
  let mut todo := [s]
  for _ in [0:100000] do
    match todo with
    | [] => return false
    | x :: rest =>
      todo := rest
      for a in m.symAudit do
        let y := a.state x
        if y == t then return true
        unless seen.contains y do
          seen := seen.insert y
          todo := y :: todo
  return false

/-- The symmetry audit's state-independent first steps: the inputs list is
closed under every audited map, and `canon` maps `init` into its own orbit
under the maps. The first violation, described. -/
def auditPrelude [BEq σ] [BEq ι] [Hashable σ] (c : σ → σ) : Option String := Id.run do
  -- membership by the input type's `==` (lawful: the gate demands `LawfulBEq ι`),
  -- never by a printed form: distinct inputs can print alike
  for a in m.symAudit do
    for mi in m.inputs.map a.input do
      if !m.inputs.contains mi then
        return some "the inputs list is not closed under a symmetry"
  if !m.inAuditOrbit m.init (c m.init) then
    return some "`canon` maps a state outside its orbit under the audited symmetries"
  return none

/-- The symmetry audit's obligations at one visited state `v` (its step
results and invariant/`settled`/`canon` verdicts computed once and reused
for every symmetry), exactly as the state-major loop of `auditSymmetry`
checks them: `canon` maps `v` and each of its step results into their own
orbits, and every audited map leaves `canon`, the invariants and
`settled` unchanged at `v` and commutes with the step there. The first
violation at `v`, described. -/
def auditStateViolation [BEq σ] [Hashable σ] (c : σ → σ)
    (mappedInputsOf : List (List ι)) (v : σ) : Option String := Id.run do
  let orbitMsg := "`canon` maps a state outside its orbit under the audited symmetries"
  let steps := m.inputs.map (m.step v)
  if !m.inAuditOrbit v (c v) then return some orbitMsg
  for res in steps do
    if let some w := res then
      if !m.inAuditOrbit w (c w) then return some orbitMsg
  let invV := m.invariantsHold v
  let settledV := m.settled v
  let canonV := c v
  for (a, mappedInputs) in m.symAudit.zip mappedInputsOf do
    let v' := a.state v
    if c v' != canonV then
      return some "`canon` is not unchanged by a symmetry on a visited state"
    if m.invariantsHold v' != invV then
      return some "an invariant tells a visited state from its symmetric image"
    if m.settled v' != settledV then
      return some "`settled` tells a visited state from its symmetric image"
    for (mi, res) in mappedInputs.zip steps do
      let lhs := m.step v' mi
      let rhs := res.map a.state
      if lhs != rhs then
        return some "the step does not commute with a symmetry on a visited state and input"
  return none

/-- Verify the declared symmetry on the visited (canonical) states, for each
map of `symAudit`: the inputs list is closed under it; and for every visited
state and input, the step commutes with it, invariants and `settled` agree,
and `canon` is unchanged. Also `canon` must map each state the search
touches (`init`, every visited state and every step result from one) into
that state's own orbit under the maps (`IsSymmetry.canon_rel`): `symAudit`
must therefore list the whole group, identity included. The first violation,
described. -/
def auditSymmetry [BEq σ] [BEq ι] [Hashable σ] (c : σ → σ) (visited : List σ) : Option String := Id.run do
  match m.auditPrelude c with
  | some why => return some why
  | none => pure ()
  let mappedInputsOf := m.symAudit.map (fun a => m.inputs.map a.input)
  return parFindMap (m.auditStateViolation c mappedInputsOf) visited

/-- The chunked symmetry audit over an explicit chunking of `visited`:
the first chunk (in order) whose per-state audit finds a violation
supplies it, exactly `auditSymmetry`'s first violation. -/
def auditSymmetryChunked [BEq σ] [BEq ι] [Hashable σ] (c : σ → σ)
    (_visited : List σ) (css : List (List σ)) : Option String :=
  match m.auditPrelude c with
  | some why => some why
  | none =>
    let mappedInputsOf := m.symAudit.map (fun a => m.inputs.map a.input)
    parFindMap (fun chunk => parFindMap (m.auditStateViolation c mappedInputsOf) chunk) css

theorem auditSymmetryChunked_eq [BEq σ] [BEq ι] [Hashable σ] (c : σ → σ)
    (visited : List σ) (css : List (List σ)) (hcss : css.flatten = visited) :
    m.auditSymmetryChunked c visited css = m.auditSymmetry c visited := by
  unfold auditSymmetryChunked auditSymmetry
  cases hpre : m.auditPrelude c with
  | some why => rfl
  | none =>
    simp [← hcss, par_findMap_flatten]

/-- `auditSymmetry` over parallel chunks of the visited states: each
worker audits its chunk sequentially (per state, as above) and the
chunk verdicts are merged in order, so the reported violation is
`auditSymmetry`'s. -/
def auditSymmetryPar [BEq σ] [BEq ι] [Hashable σ] (c : σ → σ) (visited : List σ) : Option String := Id.run do
  if parWorkers ≤ 1 then return m.auditSymmetry c visited
  match m.auditPrelude c with
  | some why => return some why
  | none => pure ()
  let mappedInputsOf := m.symAudit.map (fun a => m.inputs.map a.input)
  let results := parMapTasks
    (fun chunk => parFindMap (m.auditStateViolation c mappedInputsOf) chunk)
    (parChunksFor visited)
  return parFindMap (fun o => o) results

/-- `check` for a machine with a `canon`: the search, certificates and
ranking run on the quotient (`quotientBy`); counterexamples are lifted to
real runs of `m` and re-checked (`liftedTrace`); liveness is refused. -/
def checkReduced [BEq σ] [BEq ι] [Hashable σ] [EncodeJson σ] [EncodeJson ι] (c : σ → σ) (name : String) :
    Outcome := Id.run do
  let bounded := "bounded model: inputs from the machine's list only"
  let reduced := "symmetry-reduced search"
  if !m.live.isEmpty || !m.fair.isEmpty || !m.strong.isEmpty then
    return { ok := false, failureKind := "refused", symmetry := match m.provedSymmetry with | some p => s!"proved: {p}" | none => "audited", text :=
      s!"{name}: REFUSED: `fair`, `strong` and `live` are not supported with a symmetry reduction (`canon`): a lasso of the quotient is not " ++
      "a run of the machine, and fairness is not symmetric. Remove `canon` to check liveness.\n" }
  if m.symAudit.isEmpty && m.provedSymmetry.isNone then
    return { ok := false, failureKind := "refused", symmetry := "audited", text :=
      s!"{name}: REFUSED: `canon` without `symAudit`: nothing checks that `canon` maps each state into its own orbit " ++
      "(`Machine.IsSymmetry.canon_rel`), and a `canon` that does not makes the reduced search report a failing machine OK. " ++
      "List the whole symmetry group, identity included, in `symAudit`, or name a proved symmetry in `provedSymmetry`.\n" }
  let q := m.quotientBy c
  let r := q.bfsPar
  let n := r.visitedList.length
  let internal := fun (what : String) =>
    ({ ok := false, states := n, transitions := r.transitions,
       text := s!"{name}: internal error: {what}\n" } : Outcome)
  match r.failure with
  | some (inv, bad) =>
    match m.liftedTrace c q r bad name (fun s => !m.invariantsHold s) with
    | none =>
      match m.provedSymmetry with
      | some _ => return internal "the quotient's counterexample does not lift to a real run (the declared proved symmetry should make it lift)"
      | none =>
        match m.auditSymmetryPar c r.visitedList with
        | some why => return { ok := false, failureKind := "audit", symmetry := "audited", states := n, transitions := r.transitions,
                               text := s!"{name}: FAIL symmetry audit: {why} ({reduced}; the quotient's counterexample does not lift to a real run)\n" }
        | none => return internal "the quotient's counterexample does not lift to a real run (is `canon` a symmetry of the machine?)"
    | some (t, _) =>
      return { ok := false, failureKind := "invariant", failureProp := inv, symmetry := match m.provedSymmetry with | some p => s!"proved: {p}" | none => "audited", states := n, transitions := r.transitions,
               text := s!"{name}: FAIL invariant \"{inv}\" after {t.steps.length - 1} input(s) ({bounded}; {reduced}, " ++
                 "trace lifted to a run of the unreduced machine and re-checked)\n" ++
                 s!"shortest counterexample: {encodeJson t}\n" ++
                 humanTraceText t "invariant violated" ++ "\n" }
  | none => pure ()
  if !q.checkCertificateFastPar r.visitedList then
    return internal "the search's visited set fails its own certificate check"
  match m.provedSymmetry with
  | some _ => pure ()
  | none =>
    if let some why := m.auditSymmetryPar c r.visitedList then
      return { ok := false, failureKind := "audit", symmetry := "audited", states := n, transitions := r.transitions,
               text := s!"{name}: FAIL symmetry audit: {why} ({reduced})\n" }
  let dist := q.settleDistancesPar r.visitedList
  let dmap := distMapOf dist
  match r.visitedList.find? (fun s => (dmap[s]?).isNone) with
  | some stuck =>
    match m.liftedTrace c q r stuck name (fun _ => true) with
    | none => return internal "the quotient's stuck state does not lift to a real run (is `canon` a symmetry of the machine?)"
    | some (t, _) =>
      return { ok := false, failureKind := "stuck", failureProp := "stuck", symmetry := match m.provedSymmetry with | some p => s!"proved: {p}" | none => "audited", states := n, transitions := r.transitions,
               text := s!"{name}: FAIL no settled state is reachable from a reachable state, after {t.steps.length - 1} input(s) ({bounded}; {reduced}, " ++
                 "trace lifted to a run of the unreduced machine)\n" ++
                 s!"shortest trace to the stuck state: {encodeJson t}\n" ++
                 humanTraceText t "stuck (no settled state reachable from here)" ++ "\n" }
  | none => pure ()
  if !q.checkSettleCertificateFastPar r.visitedList dist then
    return internal "the ranking fails its own certificate check"
  let (audited, soundness) := match m.provedSymmetry with
    | some p => (s!"; symmetry proved: {p}",
        "the reduction's soundness is `Machine.symmetric_certificate_sound_on_fast` for that proof " ++
        "(certificate + `IsSymmetryOn` => invariants of the unreduced machine)")
    | none => ("; symmetry audited on every visited state",
        "the reduction's soundness is `Machine.symmetric_certificate_sound`, " ++
        "assuming `canon` is a symmetry, see `Machine.IsSymmetry`")
  return { ok := true, symmetry := match m.provedSymmetry with | some p => s!"proved: {p}" | none => "audited", states := n, transitions := r.transitions,
           text := s!"{name}: OK: {n} states, {r.transitions} transitions; " ++
             s!"every invariant holds and a settled state is reachable from every state ({bounded}; " ++
             s!"{reduced}: states are canonical representatives of symmetric classes{audited}; " ++
             "certificate re-checked, search not proved; " ++ soundness ++ ")\n" }

/-- Check `m` (named `name`): with no `canon`, `checkPlain`; with one,
`checkReduced`. -/
def check [BEq σ] [BEq ι] [Hashable σ] [EncodeJson σ] [EncodeJson ι] (name : String)
    (proofChecked : Bool := false) : Outcome :=
  let names := m.vacuousAllowed.map (·.1)
  match names.find? (fun n => (names.filter (· == n)).length > 1) with
  | some dup =>
    { ok := false, failureKind := "refused",
      text := s!"{name}: REFUSED: `vacuousAllowed` lists \"{dup}\" more than once: one reason per property\n" }
  | none =>
  match m.canon with
  | none => m.checkPlain name
  | some c =>
    -- The runtime audit is skipped only for a proof the caller validated
    -- (`proofChecked`, set by the command line after `MachineGate`); a bare
    -- `provedSymmetry` name never skips it.
    let m' := if proofChecked then m else { m with provedSymmetry := none }
    m'.checkReduced c name

/-- A workflow started on `input`, as a machine: states are workflow
steps, inputs are the host's responses, a `done` step enables nothing.
Invariants and `settled` are the caller's to add. -/
def ofWorkflow {ι σ ρ π α : Type} (w : Workflow ι σ ρ π α) (input : ι) (responses : List π)
    (invariants : List (MachineInvariant (Step σ ρ α)) := [])
    (settled : Step σ ρ α → Bool := fun s => s matches .done _) :
    Machine (Step σ ρ α) π where
  init := w.start input
  step s r := match s with
    | .await st _ => some (w.resume st r)
    | .done _ => none
  inputs := responses
  invariants := invariants
  settled := settled


end Machine

end Leanto
