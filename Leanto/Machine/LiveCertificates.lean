import Lean
import Std.Data.HashSet
import Std.Data.HashMap
import Leanto.Json
import Leanto.JsonDecode
import Leanto.Workflow
import Leanto.Machine.Chunks
import Leanto.Machine.Fairness

namespace Leanto

namespace Machine

variable {σ ι : Type} (m : Machine σ ι)

/-! ### The certificate the search emits, and its theorems -/

/-- A list of pairs as a hash map, the first pair for a key winning (as
`List.find?` picks it). -/
def assocMap {κ β : Type} [BEq κ] [Hashable κ] : List (κ × β) → Std.HashMap κ β
  | [] => {}
  | (k, v) :: l => (assocMap l).insert k v

theorem getElem?_assocMap {κ β : Type} [BEq κ] [Hashable κ] [EquivBEq κ] [LawfulHashable κ]
    (l : List (κ × β)) (k : κ) :
    (assocMap l)[k]? = (l.find? (·.1 == k)).map (·.2) := by
  induction l with
  | nil => simp [assocMap]
  | cons a l ih =>
    obtain ⟨k', d⟩ := a
    by_cases h : (k' == k) = true
    · rw [assocMap, Std.HashMap.getElem?_insert]; simp [h]
    · rw [assocMap, Std.HashMap.getElem?_insert]; simp [h, ih]

/-- The rank of `s` in the certificate (a linear scan: the version the
theorems are about; `checkLiveCertFast` is the same with hash maps). -/
def LiveCert.rk [BEq σ] (c : LiveCert σ) (s : σ) : Option (List Nat) :=
  (c.rank.find? (·.1 == s)).map (·.2)

/-- The kind of tree node `p` in the certificate. -/
def LiveCert.kd {σ : Type} (c : LiveCert σ) (p : List Nat) : Option CertKind :=
  (c.kinds.find? (·.1 == p)).map (·.2)

/-- The liveness certificate check on a certificate for `l`, with the
visited set of the (safety-certified) search. -/
def checkLiveCert [BEq σ] (visited : List σ) (l : Liveness σ) (c : LiveCert σ) : Bool :=
  m.checkLiveCertWith c.rk c.kd (c.rank.map (·.1)) visited l

/-- `checkLiveCert` with the lookups in hash maps (no quadratic scans). -/
def checkLiveCertFast [BEq σ] [Hashable σ] (visited : List σ) (l : Liveness σ)
    (c : LiveCert σ) : Bool :=
  let rm := assocMap c.rank
  let km := assocMap c.kinds
  m.checkLiveCertWith (fun s => rm[s]?) (fun p => km[p]?) (c.rank.map (·.1)) visited l

theorem checkLiveCertFast_eq [BEq σ] [Hashable σ] [EquivBEq σ] [LawfulHashable σ]
    (visited : List σ) (l : Liveness σ) (c : LiveCert σ) :
    m.checkLiveCertFast visited l c = m.checkLiveCert visited l c := by
  have h1 : (fun s => (assocMap c.rank)[s]?) = c.rk := by
    funext s; simp [LiveCert.rk, getElem?_assocMap]
  have h2 : (fun p => (assocMap c.kinds)[p]?) = c.kd := by
    funext p; simp [LiveCert.kd, getElem?_assocMap]
  simp only [checkLiveCertFast, checkLiveCert, h1, h2]

theorem LiveCert.rk_mem [BEq σ] [LawfulBEq σ] (c : LiveCert σ) (s : σ)
    (h : (c.rk s).isSome = true) : s ∈ c.rank.map (·.1) := by
  unfold LiveCert.rk at h
  cases hf : c.rank.find? (·.1 == s) with
  | none => rw [hf] at h; simp at h
  | some e =>
    have h1 := List.mem_of_find?_eq_some hf
    have h2 := List.find?_some hf
    have : e.1 = s := by simpa using h2
    exact List.mem_map.mpr ⟨e, h1, this⟩

/-- A certificate for `l` from the search `r`: the `¬goal` states reachable
inside `¬goal` from a trigger state, each with the rank vector of the
decomposition, and the kinds of the tree nodes they use. It is only a
claim: `checkLiveCert` decides whether it is one (the search is not
proved), and a property with a fair lasso gets a certificate that fails. -/
def liveCert [BEq σ] [Hashable σ] (r : Result σ ι) (l : Liveness σ) : LiveCert σ := Id.run do
  have : Inhabited σ := ⟨m.init⟩
  let states := r.visitedList.toArray
  let g := m.liveGraph r
  let n := g.n
  let region : Array Bool := states.map fun s => !l.goal s
  let d := g.decompose region
  let mut inW : Array Bool := Array.replicate n false
  let mut queue : Array Nat := #[]
  for k in [0:n] do
    if region[k]! && (match l.trigger with | none => k == 0 | some f => f states[k]!) then
      inW := inW.set! k true
      queue := queue.push k
  let mut qi := 0
  while qi < queue.size do
    let v := queue[qi]!
    qi := qi + 1
    for (w, _) in g.adj[v]! do
      if region[w]! && !inW[w]! then
        inW := inW.set! w true
        queue := queue.push w
  let mut rank : Array (σ × List Nat) := #[]
  let mut needed : Std.HashSet (List Nat) := {}
  for k in [0:n] do
    if inW[k]! then
      let v := d.vec[k]!
      rank := rank.push (states[k]!, v)
      for j in [1:v.length + 1] do needed := needed.insert (v.take j)
  return { rank := rank.toList, kinds := d.kinds.toList.filter fun (p, _) => needed.contains p }

/-- Every liveness property of `m` has a certificate (from the compiled
search) that passes the check, on top of the safety certificate. Discharge
it per machine with `native_decide`, which trusts the Lean compiler (see
the module doc). -/
def liveCertified [BEq σ] [Hashable σ] : Bool :=
  let r := m.bfs
  m.checkCertificateFast r.visitedList &&
    m.live.all fun l => m.checkLiveCertFast r.visitedList l (m.liveCert r l)

/-- Every fair run of the bounded model satisfies every liveness property
of the machine, from a discharged `liveCertified` (compiler-trusted, not
kernel-checked). The runs are `IsRun`: inputs from the list only; weakly
fair for `fair`, strongly fair for `strong`. -/
theorem live_of_certified [BEq σ] [LawfulBEq σ] [Hashable σ]
    (h : m.liveCertified = true) :
    ∀ l ∈ m.live, ∀ ρ : Run σ ι, m.IsRun ρ → m.Fair ρ → Holds l ρ := by
  unfold liveCertified at h
  simp only [Bool.and_eq_true, List.all_eq_true, checkCertificateFast_eq, checkLiveCertFast_eq] at h
  intro l hl
  exact m.live_sound (visited := m.bfs.visitedList) h.1 (fun s hs => LiveCert.rk_mem _ s hs) (h.2 l hl)

/-- One ranked state's obligations in `checkLiveCertFast` (the body of
`checkLiveCertWith`'s first `all`), with the rank/kind lookups as maps. -/
def liveCertElemOk [BEq σ] [Hashable σ] (rm : Std.HashMap σ (List Nat))
    (km : Std.HashMap (List Nat) CertKind) (l : Liveness σ) (s : σ) : Bool :=
  match rm[s]? with
  | none => false
  | some v => m.certStateOk (fun p => km[p]?) s v &&
      m.certEdgesOk (fun s => rm[s]?) (fun p => km[p]?) l s v

/-- The chunked liveness-certificate check over explicit chunkings of the
ranked states and of `visited`. -/
def checkLiveCertFastChunked [BEq σ] [Hashable σ] (visited : List σ) (l : Liveness σ)
    (c : LiveCert σ) (cssWs cssVis : List (List σ)) : Bool :=
  let rm := assocMap c.rank
  let km := assocMap c.kinds
  cssWs.all (fun chunk => chunk.all (m.liveCertElemOk rm km l)) &&
  (match l.trigger with
   | none => m.certTrigOk (fun s => rm[s]?) l visited
   | some f => cssVis.all (fun chunk => chunk.all fun s => !f s || l.goal s || (rm[s]?).isSome))

theorem checkLiveCertFastChunked_eq [BEq σ] [Hashable σ] [EquivBEq σ] [LawfulHashable σ]
    (visited : List σ) (l : Liveness σ) (c : LiveCert σ)
    (cssWs cssVis : List (List σ))
    (hWs : cssWs.flatten = c.rank.map (·.1)) (hVis : cssVis.flatten = visited) :
    m.checkLiveCertFastChunked visited l c cssWs cssVis =
      m.checkLiveCertFast visited l c := by
  have htrig : (match l.trigger with
        | none => m.certTrigOk (fun s => (assocMap c.rank)[s]?) l visited
        | some f => cssVis.all (fun chunk => chunk.all fun s =>
            !f s || l.goal s || ((assocMap c.rank)[s]?).isSome)) =
      m.certTrigOk (fun s => (assocMap c.rank)[s]?) l visited := by
    cases hl : l.trigger with
    | none => simp [certTrigOk, hl]
    | some f =>
      simp only [certTrigOk, hl]
      rw [← par_all_flatten, hVis]
  show (cssWs.all (fun chunk => chunk.all
        (m.liveCertElemOk (assocMap c.rank) (assocMap c.kinds) l)) &&
      (match l.trigger with
       | none => m.certTrigOk (fun s => (assocMap c.rank)[s]?) l visited
       | some f => cssVis.all (fun chunk => chunk.all fun s =>
           !f s || l.goal s || ((assocMap c.rank)[s]?).isSome))) =
    ((c.rank.map (·.1)).all (m.liveCertElemOk (assocMap c.rank) (assocMap c.kinds) l) &&
      m.certTrigOk (fun s => (assocMap c.rank)[s]?) l visited)
  rw [← par_all_flatten, hWs, htrig]

/-- `checkLiveCertFast` over parallel chunks (shared rank/kind maps, built
once and read by every worker). -/
def checkLiveCertFastPar [BEq σ] [Hashable σ] (visited : List σ) (l : Liveness σ)
    (c : LiveCert σ) : Bool :=
  if parWorkers ≤ 1 then m.checkLiveCertFast visited l c
  else
    let rm := assocMap c.rank
    let km := assocMap c.kinds
    parAllTasks (m.liveCertElemOk rm km l) (parChunksFor (c.rank.map (·.1))) &&
    (match l.trigger with
     | none => m.certTrigOk (fun s => rm[s]?) l visited
     | some f => parAllTasks (fun s => !f s || l.goal s || (rm[s]?).isSome)
         (parChunksFor visited))

/-- The verdict on a machine's liveness properties: every property
holds, the first failure text, or lines in which some property is
`INCONCLUSIVE (bound)` (and none really fails). -/
inductive LiveResult where
  | holds (text : String)
  | failed (text : String) (prop : String := "") (kind : String := "liveness")
  | inconclusive (text : String)

/-- The rule for a `vacuousAllowed` reason: at least 3 whitespace-separated
words and 12 characters once trimmed (a "." or "ok" is not a reason). -/
def vacuousReasonMinWords : Nat := 3
def vacuousReasonMinChars : Nat := 12
def vacuousReasonOk (reason : String) : Bool :=
  let t := reason.trimAscii.toString
  t.length ≥ vacuousReasonMinChars &&
    ((t.splitOn " ").filter (fun w => !w.trimAscii.isEmpty)).length ≥ vacuousReasonMinWords

/-- Check every liveness property. Per property, first search for a
fair lasso that is not wholly at the bound (`liveLassoReal`): one
exists iff the property really fails, so an at-bound lasso found
first can never hide it. Only if there is none, search for any fair
lasso: if that one lies wholly in `atBound` states the property is
inconclusive (reported with its lasso, and checking continues with the
next property, so a later real failure still fails — the failure text
is then preceded by the earlier inconclusive reports, so neither is
lost), otherwise it holds. A counterexample is re-checked by
`checkLasso` before it is reported. -/
def checkLive [BEq σ] [BEq ι] [Hashable σ] [EncodeJson σ] [EncodeJson ι]
    (name : String) (r : Result σ ι) : LiveResult := Id.run do
  let bounded := "bounded model: inputs from the machine's list only"
  let mut out := ""
  let mut incOut := ""
  let mut sawInconclusive := false
  for l in m.live do
    let kind := if l.trigger.isNone then "eventually" else "leads-to"
    -- Vacuous trigger: a leads-to property whose trigger holds in no
    -- visited (reachable, bounded-model) state says nothing, so it
    -- fails rather than passing silently. The only escape is the
    -- explicit per-property entry in `vacuousAllowed` (see `Machine`).
    match l.trigger with
    | some trig =>
      if !r.visitedList.any trig then
        match (m.vacuousAllowed.find? (·.1 == l.name)).map (·.2) with
        | some reason =>
          if !vacuousReasonOk reason then
            return .failed (incOut ++ s!"{name}: FAIL liveness \"{l.name}\" ({kind}) under {m.fairText}: " ++
              s!"trigger never reached: vacuous (no visited state satisfies the trigger), so the property says nothing ({bounded}); the `vacuousAllowed` entry for it has no real reason (want at least {vacuousReasonMinWords} words and {vacuousReasonMinChars} characters saying why): give one in the Lean\n") l.name "vacuous"
          out := out ++ s!"{name}: liveness \"{l.name}\" ({kind}) holds vacuously under {m.fairText}: " ++
            s!"trigger never reached in any visited state, allowed by `vacuousAllowed` with reason: {reason} ({bounded})\n"
          continue
        | none =>
          return .failed (incOut ++ s!"{name}: FAIL liveness \"{l.name}\" ({kind}) under {m.fairText}: " ++
            s!"trigger never reached: vacuous (no visited state satisfies the trigger), so the property says nothing ({bounded}); add a `vacuousAllowed` entry with a reason in the Lean if this is intended\n") l.name "vacuous"
    | none => pure ()
    match m.liveLassoReal name r l with
    | some t =>
      if !m.checkLasso l t then
        return .failed s!"{name}: internal error: the liveness counterexample for \"{l.name}\" fails its own check\n" l.name "internal"
      if m.lassoAtBound t then
        return .failed s!"{name}: internal error: the real liveness counterexample for \"{l.name}\" lies wholly at the bound\n" l.name "internal"
      let tail := if t.cycle.isEmpty then "then the machine stops (no input is enabled)"
        else s!"then a cycle of {t.cycle.length} input(s) forever"
      return .failed (incOut ++ s!"{name}: FAIL liveness \"{l.name}\" ({kind}) under {m.fairText}: a stem of " ++
        s!"{t.stem.length - 1} input(s), {tail} ({bounded})\n" ++
        s!"lasso counterexample: {encodeJson t}\n" ++
        humanLassoText t ++ "\n") l.name "liveness"
    | none =>
      match m.liveLasso name r l with
      | some t =>
        if !m.checkLasso l t then
          return .failed s!"{name}: internal error: the liveness counterexample for \"{l.name}\" fails its own check\n" l.name "internal"
        if !m.lassoAtBound t then
          return .failed s!"{name}: internal error: a liveness counterexample for \"{l.name}\" is neither wholly at the bound nor found by the real search\n" l.name "internal"
        sawInconclusive := true
        let incText := s!"{name}: INCONCLUSIVE (bound) liveness \"{l.name}\" ({kind}) under {m.fairText}: " ++
          s!"every fair lasso found lies wholly in atBound states, so the bounded model does not decide it ({bounded})\n" ++
          s!"lasso counterexample: {encodeJson t}\n" ++
          humanLassoText t ++ "\n"
        incOut := incOut ++ incText
        out := out ++ incText
      | none =>
        let cert := m.liveCert r l
        if !m.checkLiveCertFastPar r.visitedList l cert then
          return .failed s!"{name}: internal error: the liveness certificate for \"{l.name}\" fails its own check\n" l.name "internal"
        out := out ++ s!"{name}: liveness \"{l.name}\" ({kind}) holds under {m.fairText} ({bounded}; " ++
          s!"certificate re-checked: {cert.rank.length} states ranked, search not proved — " ++
          "discharge it with `native_decide` (`liveCertified`) for a compiler-trusted theorem)\n"
  return if sawInconclusive then .inconclusive out else .holds out


end Machine

end Leanto
