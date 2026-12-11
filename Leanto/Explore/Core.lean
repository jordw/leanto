import Std.Data.HashSet
import Lean.Data.Json

/-!
# Bounded exhaustive exploration

A small model checker for Lean state machines, in the spirit of Alloy's
small-scope hypothesis: enumerate every state reachable within small bounds,
breadth first, and answer questions about executable properties with the
SHORTEST concrete run. It finds bugs and distinguishing scenarios; it never
proves anything (proofs live in `Proofs/`). "No violation" means only "none
among the states explored", and the statistics say whether that was every
reachable state of the bounded model or a depth/state-limited prefix.

A `Model` is the finite system (initial states, enabled events, step); the
bounds live in the model (how many nodes, how many timeouts...). A `Property`
is a run invariant: it constrains the initial state and every transition.
State predicates `S → Bool` and transition predicates `S → E → S → Bool`
are both properties (`Property.ofState`, `Property.ofStep`).

Queries (`violates`, `witness`, `differ`, `scenario`, `explore`) return a
`Report`: a printable, type-erased result with the trace and statistics,
rendered as numbered text (`Report.render`) or JSON (`Report.toJson`).
-/

namespace Leanto.Explore
open Std

structure Model (S E : Type) where
  name : String
  init : List S
  /-- The events enabled in a state. Must be finite: this is where the bounds
  (nodes, values, timeouts...) live. -/
  events : S → List E
  step : S → E → S
  showEvent : E → String
  /-- The state as lines (e.g. one per node). A trace prints the initial
  state in full, then after each event only the lines that changed. -/
  showState : S → List String
  /-- Extra text after an event in a trace (e.g. the packets it sent). -/
  note : S → E → S → String := fun _ _ _ => ""
  /-- Canonical representative for deduplication (symmetry reduction).
  Off (identity) by default. -/
  canon : S → S := id

/-- A run invariant: `init` must hold of the first state and `step` of every
transition. -/
structure Property (S E : Type) where
  name : String
  init : S → Bool
  step : S → E → S → Bool

def Property.ofState (name : String) (p : S → Bool) : Property S E :=
  { name, init := p, step := fun _ _ s => p s }

def Property.ofStep (name : String) (p : S → E → S → Bool) : Property S E :=
  { name, init := fun _ => true, step := p }

def Property.trivial : Property S E := { name := "true", init := fun _ => true, step := fun _ _ _ => true }

structure Limits where
  /-- Runs longer than this are not explored. -/
  maxDepth : Nat := 1000
  /-- Stop adding states after this many. -/
  maxStates : Nat := 5000000
  /-- Deduplicate on whole states (`BEq`) instead of 64-bit fingerprints
  (`hash`), as TLC does by default. Fingerprints use far less memory; two
  different states with the same fingerprint would wrongly be merged
  (expected number of such collisions ≈ states² / 2^65). -/
  exact : Bool := false
  /-- Stop searching after this many milliseconds (0: no limit). Checked
  every 1024 states, so the search may run slightly longer. -/
  timeoutMs : Nat := 0
  /-- Ignore `Model.canon`: explore every state, not one per symmetry
  class (to check that a reduction gives the same answers). -/
  noSymmetry : Bool := false
  deriving Repr

structure Stats where
  states : Nat := 0
  transitions : Nat := 0
  /-- Length of the longest run explored (BFS level reached). -/
  depth : Nat := 0
  /-- Every reachable state (along allowed transitions) was explored: no
  depth or state limit cut the search short. -/
  complete : Bool := false
  /-- `maxStates` was reached: some new states were dropped. A run found
  is then shortest only among the states kept. -/
  truncated : Bool := false
  /-- `timeoutMs` ran out before the search finished. -/
  timedOut : Bool := false
  ms : Nat := 0
  deriving Repr

structure Trace (S E : Type) where
  init : S
  steps : Array (E × S) := #[]

def Trace.length (t : Trace S E) : Nat := t.steps.size

/-- What a breadth-first search looks for. Only `allow`ed transitions are
followed (the run so far satisfies a property); the search stops at the
first initial state satisfying `goalInit` or allowed transition satisfying
`goal`. Since levels are expanded in order, that run is a shortest one. -/
structure Search (S E : Type) where
  allowInit : S → Bool := fun _ => true
  allow : S → E → S → Bool := fun _ _ _ => true
  goalInit : S → Bool := fun _ => false
  goal : S → E → S → Bool := fun _ _ _ => false

/-! ### Compact storage

The visited set and the parent pointers are the memory that grows with every
state, so they are kept unboxed in `ByteArray`s: 16 bytes per state for the
fingerprint table (8-byte slots, at most half full) and 6 for the parent
pointer (a 4-byte state index and a 2-byte position in the parent's event
list: `bfs` keeps at most 2^32 - 1 states and stops with an error at a state
with more than 2^16 events, or more initial states, rather than store a
pointer that would replay a different run). Only the states of the level being expanded and the next one are
kept; runs are rebuilt by replaying events. -/

@[inline] def getU64 (a : ByteArray) (i : Nat) : UInt64 :=
  let b k := (a.get! (i + k)).toUInt64
  b 0 ||| (b 1 <<< 8) ||| (b 2 <<< 16) ||| (b 3 <<< 24) ||| (b 4 <<< 32) ||| (b 5 <<< 40) |||
    (b 6 <<< 48) ||| (b 7 <<< 56)

@[inline] def setU64 (a : ByteArray) (i : Nat) (v : UInt64) : ByteArray :=
  let b k := (v >>> (8 * k)).toUInt8
  a.set! i (b 0) |>.set! (i + 1) (b 1) |>.set! (i + 2) (b 2) |>.set! (i + 3) (b 3)
    |>.set! (i + 4) (b 4) |>.set! (i + 5) (b 5) |>.set! (i + 6) (b 6) |>.set! (i + 7) (b 7)

/-- A set of 64-bit fingerprints: the nonzero ones in an open-addressing
table (a zero slot is empty), and 0 itself as a flag. (0 used to be stored as
1, which merged the states hashing to 0 and to 1: every `Nat` state 0 and 1,
since `hash` is the identity on `Nat`.) -/
structure FpSet where
  slots : ByteArray
  size : Nat
  /-- The fingerprint 0 is in the set. -/
  hasZero : Bool := false
  /-- capacity - 1; the capacity is a power of two. -/
  mask : Nat

def FpSet.empty (cap : Nat := 1 <<< 16) : FpSet :=
  { slots := ⟨Array.replicate (8 * cap) 0⟩, size := 0, mask := cap - 1 }

/-- Insert `fp` (nonzero) by linear probing; `false` if it was there. -/
partial def FpSet.probe (slots : ByteArray) (mask : Nat) (fp : UInt64) (i : Nat) : ByteArray × Bool :=
  let v := getU64 slots (8 * i)
  if v == 0 then (setU64 slots (8 * i) fp, true)
  else if v == fp then (slots, false)
  else probe slots mask fp ((i + 1) &&& mask)

def FpSet.grow (t : FpSet) : FpSet := Id.run do
  let cap := 2 * (t.mask + 1)
  let mut slots : ByteArray := ⟨Array.replicate (8 * cap) 0⟩
  for i in [0:t.mask + 1] do
    let v := getU64 t.slots (8 * i)
    if v != 0 then slots := (FpSet.probe slots (cap - 1) v (v.toNat &&& (cap - 1))).1
  return { slots, size := t.size, mask := cap - 1, hasZero := t.hasZero }

def FpSet.insert (t : FpSet) (fp : UInt64) : FpSet × Bool :=
  if fp == 0 then
    if t.hasZero then (t, false) else ({ t with hasZero := true, size := t.size + 1 }, true)
  else
  let t := if 2 * (t.size + 1) > t.mask + 1 then t.grow else t
  match t with
  | { slots, size, mask, hasZero } =>
    let (slots, new) := FpSet.probe slots mask fp (fp.toNat &&& mask)
    ({ slots, size := if new then size + 1 else size, mask, hasZero }, new)

/-- Is `fp` (nonzero) in the slots, by linear probing from `i`? -/
partial def FpSet.find (slots : ByteArray) (mask : Nat) (fp : UInt64) (i : Nat) : Bool :=
  let v := getU64 slots (8 * i)
  if v == 0 then false
  else if v == fp then true
  else find slots mask fp ((i + 1) &&& mask)

def FpSet.contains (t : FpSet) (fp : UInt64) : Bool :=
  if fp == 0 then t.hasZero else FpSet.find t.slots t.mask fp (fp.toNat &&& t.mask)

/-- A set of visited keys: exact states, or fingerprints. -/
class Seen (T : Type) (K : outParam Type) where
  empty : T
  insertNew : T → K → T × Bool
  contains : T → K → Bool

instance [BEq K] [Hashable K] : Seen (HashSet K) K where
  empty := {}
  insertNew t k := let (had, t) := t.containsThenInsert k; (t, !had)
  contains t k := t.contains k

instance : Seen FpSet UInt64 where
  empty := FpSet.empty
  insertNew := FpSet.insert
  contains := FpSet.contains

/-- Parent pointers: per state, the parent's index (a root points at itself)
and the event's position in the parent's `events` list (for a root: its
position in `Model.init`). -/
def pushParent (a : ByteArray) (parent : Nat) (ev : Nat) : ByteArray :=
  let p := parent.toUInt32
  ((((a.push p.toUInt8).push (p >>> 8).toUInt8).push (p >>> 16).toUInt8).push (p >>> 24).toUInt8
    |>.push ev.toUInt8).push (ev >>> 8).toUInt8

/-- The largest state index and event position a parent pointer holds. -/
def maxIndex : Nat := 2 ^ 32 - 1
def maxEvent : Nat := 2 ^ 16 - 1

def getParent (a : ByteArray) (id : Nat) : Nat × Nat :=
  let b k := (a.get! (6 * id + k)).toNat
  (b 0 ||| (b 1 <<< 8) ||| (b 2 <<< 16) ||| (b 3 <<< 24), b 4 ||| (b 5 <<< 8))

/-- Breadth-first search, deduplicating on `key` in a `Seen` set. -/
def bfsWith (T : Type) [Seen T K] [Inhabited S] (key : S → K) (m : Model S E) (lim : Limits) (q : Search S E) :
    IO (Option (Trace S E) × Stats) := do
  let t0 ← IO.monoMsNow
  let inits := m.init.toArray
  let mut seen : T := Seen.empty
  let mut parents : ByteArray := .empty
  let mut count := 0
  let mut frontier : Array (S × Nat) := #[]
  let mut found : Option (Trace S E) := none
  -- a new state was dropped (`maxStates`); the depth limit cut the search
  let mut dropped := false
  let mut cut := false
  -- parent pointers hold a 4-byte state index (`maxStates` is capped below
  -- it) and a 2-byte event position: more events from one state, or more
  -- initial states, would be stored wrong and replay a different run
  let maxStates := min lim.maxStates maxIndex
  -- the run to state `id`, then events `last`
  let rebuild (parents : ByteArray) (id : Nat) (last : Array Nat) : Trace S E := Id.run do
    let mut idx := last
    let mut j := id
    while true do
      let (p, k) := getParent parents j
      if p == j then j := k; break
      idx := idx.push k; j := p
    let mut s := inits[j]!
    let mut steps := #[]
    for k in idx.reverse do
      let some e := (m.events s)[k]? | break
      s := m.step s e
      steps := steps.push (e, s)
    return { init := inits[j]!, steps }
  for h : r in [0:inits.size] do
    let s := inits[r]
    if q.allowInit s then
      if found.isNone && q.goalInit s then found := some { init := s }
      if count ≥ maxStates then
        if !Seen.contains seen (key s) then dropped := true
        continue
      if r > maxEvent then
        throw (IO.userError s!"more than {maxEvent + 1} initial states: not supported")
      let (seen', new) := Seen.insertNew seen (key s)
      seen := seen'
      if new then
        frontier := frontier.push (s, count)
        parents := pushParent parents count r
        count := count + 1
  let mut transitions := 0
  let mut depth := 0
  let mut timedOut := false
  let deadline := t0 + lim.timeoutMs
  while found.isNone && !frontier.isEmpty && !timedOut do
    if depth ≥ lim.maxDepth then cut := true; break
    let mut next : Array (S × Nat) := #[]
    for i in [0:frontier.size] do
      if lim.timeoutMs != 0 && i % 1024 == 1023 then
        if (← IO.monoMsNow) ≥ deadline then timedOut := true; break
      let (s, id) := frontier[i]!
      frontier := frontier.set! i default   -- free the level as it is expanded
      let mut k := 0
      for e in m.events s do
        let s' := m.step s e
        transitions := transitions + 1
        k := k + 1
        if !q.allow s e s' then continue
        if q.goal s e s' then
          found := some (rebuild parents id #[k - 1])
          break
        -- at the limit: only a state not seen before is lost
        if count ≥ maxStates then
          if !Seen.contains seen (key s') then dropped := true
          continue
        let (seen', new) := Seen.insertNew seen (key s')
        seen := seen'
        if !new then continue
        if k - 1 > maxEvent then
          throw (IO.userError s!"a state with more than {maxEvent + 1} events: not supported")
        next := next.push (s', count)
        parents := pushParent parents id (k - 1)
        count := count + 1
      if found.isSome then break
    if timedOut then break
    frontier := next
    if found.isNone && !next.isEmpty then depth := depth + 1
  if let some t := found then depth := t.length
  let t1 ← IO.monoMsNow
  return (found, { states := count, transitions, depth, complete := found.isNone && !dropped && !cut && !timedOut,
                   truncated := dropped, timedOut, ms := t1 - t0 })

/-- Breadth-first search: the first run found is a shortest one. -/
def bfs [BEq S] [Hashable S] [Inhabited S] (m : Model S E) (lim : Limits) (q : Search S E) :
    IO (Option (Trace S E) × Stats) :=
  let canon := if lim.noSymmetry then id else m.canon
  if lim.exact then bfsWith (HashSet S) canon m lim q else bfsWith FpSet (fun s => hash (canon s)) m lim q

/-! ## Reports -/

structure Line where
  event : String
  note : String := ""
  /-- The state lines that changed (all of them for the initial state). -/
  changed : List String
  /-- For scenarios: the properties checked at this step and whether they held. -/
  checks : List (String × Bool) := []
  /-- For scenarios: the reachable properties (goals) and whether this step reached them. -/
  reached : List (String × Bool) := []

/-- A query's result, independent of the model's types. -/
structure Report where
  model : String
  query : String
  /-- One line: the answer. -/
  verdict : String
  /-- Did the query find a run? -/
  found : Bool
  trace : Array Line := #[]
  stats : Stats
  limits : Limits
  /-- Replaces the statistics line (scenarios search nothing). -/
  summary : Option String := none

def traceLines (m : Model S E) (t : Trace S E) (checks : S → Option (E × S) → List (String × Bool) := fun _ _ => [])
    (reached : S → Option (E × S) → List (String × Bool) := fun _ _ => []) : Array Line := Id.run do
  let mut out := #[{ event := "init", changed := m.showState t.init, checks := checks t.init none,
                     reached := reached t.init none : Line }]
  let mut prev := t.init
  for (e, s) in t.steps do
    let old := m.showState prev
    let changed := (m.showState s).filter (!old.contains ·)
    out := out.push { event := m.showEvent e, note := m.note prev e s, changed, checks := checks prev (some (e, s)),
                      reached := reached prev (some (e, s)) }
    prev := s
  return out

def statsLine (st : Stats) (lim : Limits) : String :=
  let scope :=
    if st.complete then "all reachable states explored"
    else if st.timedOut then s!"stopped at --timeout {lim.timeoutMs / 1000} (seconds)"
    else if st.truncated then
      s!"hit --max-states {lim.maxStates}: states were dropped, so any run above is shortest only among those kept"
    else if st.depth ≥ lim.maxDepth then s!"stopped at --depth {lim.maxDepth}"
    else "stopped at the first match"
  s!"{st.states} states, {st.transitions} transitions, depth {st.depth}; {scope}"

def timeLine (st : Stats) : String :=
  let rate := if st.ms == 0 then st.states * 1000 else st.states * 1000 / st.ms
  s!"{st.ms} ms, {rate} states/s"

/-- A trace as numbered lines, each followed by the state lines it changed. -/
def renderTrace (trace : Array Line) : String := Id.run do
  let mut out := ""
  let mut k := 0
  for l in trace do
    let head := if k == 0 then "  0. init" else s!"  {k}. {l.event}"
    let head := if l.note.isEmpty then head else s!"{head}  ({l.note})"
    out := out ++ head ++ "\n"
    for c in l.changed do out := out ++ s!"       {c}\n"
    if !l.checks.isEmpty || !l.reached.isEmpty then
      let cs := l.checks.map fun (n, b) => s!"{n} {if b then "holds" else "FAILS"}"
      let rs := l.reached.map fun (n, b) => s!"{n} {if b then "reached" else "not reached"}"
      let both := if cs.isEmpty || rs.isEmpty then ", ".intercalate (cs ++ rs)
        else ", ".intercalate cs ++ "; " ++ ", ".intercalate rs
      out := out ++ s!"       [{both}]\n"
    k := k + 1
  return out

def Report.render (r : Report) : String :=
  s!"{r.model}: {r.query}\n{r.verdict}\n" ++ renderTrace r.trace ++ r.summary.getD (statsLine r.stats r.limits) ++ "\n"

open Lean in
def Report.toJson (r : Report) : Json :=
  Json.mkObj [
    ("model", r.model), ("query", r.query), ("verdict", r.verdict), ("found", r.found),
    ("trace", Json.arr <| r.trace.map fun l => Json.mkObj [
      ("event", l.event), ("note", l.note), ("changed", Json.arr (l.changed.toArray.map Json.str)),
      ("checks", Json.mkObj (l.checks.map fun (n, b) => (n, Json.bool b))),
      ("reached", Json.mkObj (l.reached.map fun (n, b) => (n, Json.bool b)))]),
    ("stats", Json.mkObj [
      ("states", r.stats.states), ("transitions", r.stats.transitions), ("depth", r.stats.depth),
      ("complete", r.stats.complete), ("truncated", r.stats.truncated), ("timedOut", r.stats.timedOut),
      ("ms", r.stats.ms)]),
    ("limits", Json.mkObj [("maxDepth", r.limits.maxDepth), ("maxStates", r.limits.maxStates),
      ("exact", r.limits.exact), ("timeoutMs", r.limits.timeoutMs)])]

/-! ## Queries -/

variable [BEq S] [Hashable S] [Inhabited S]

/-- The shortest run on which `p` fails. -/
def violates (m : Model S E) (lim : Limits) (p : Property S E) : IO Report := do
  let (t, st) ← bfs m lim { goalInit := (!p.init ·), goal := fun s e s' => !p.step s e s' }
  let verdict := match t with
    | some t => s!"VIOLATED: {p.name} fails after {t.length} steps (shortest run)"
    | none => s!"no violation of {p.name} found"
  return { model := m.name, query := s!"violates {p.name}", verdict, found := t.isSome,
           trace := (t.map (traceLines m)).getD #[], stats := st, limits := lim }

/-- The shortest run ending where `p` holds: in its initial state (`p.init`)
or at its last transition (`p.step`). None within the bound means `p` is
unreachable there, or vacuous. -/
def witness (m : Model S E) (lim : Limits) (p : Property S E) : IO Report := do
  let (t, st) ← bfs m lim { goalInit := p.init, goal := p.step }
  let verdict := match t with
    | some t => s!"WITNESS: {p.name} holds after {t.length} steps (shortest run)"
    | none => s!"no witness for {p.name}: unreachable within the bound (or vacuous)"
  return { model := m.name, query := s!"witness {p.name}", verdict, found := t.isSome,
           trace := (t.map (traceLines m)).getD #[], stats := st, limits := lim }

/-- The shortest run allowed by one property and forbidden by the other:
every step satisfies the first, the last one violates the second. Both
directions are searched; the shorter run is reported (ties: `p` first). -/
def differ (m : Model S E) (lim : Limits) (p q : Property S E) : IO Report := do
  let srch (a b : Property S E) : Search S E :=
    { allowInit := a.init, allow := a.step, goalInit := (!b.init ·), goal := fun s e s' => !b.step s e s' }
  let (t1, st1) ← bfs m lim (srch p q)
  let (t2, st2) ← bfs m lim (srch q p)
  let st : Stats := { states := st1.states + st2.states, transitions := st1.transitions + st2.transitions,
                      depth := max st1.depth st2.depth, complete := st1.complete && st2.complete,
                      truncated := st1.truncated || st2.truncated,
                      ms := st1.ms + st2.ms }
  let pick : Option (Trace S E × String × String) := match t1, t2 with
    | some a, some b => if b.length < a.length then some (b, q.name, p.name) else some (a, p.name, q.name)
    | some a, none => some (a, p.name, q.name)
    | none, some b => some (b, q.name, p.name)
    | none, none => none
  let dir (a b : Property S E) : Option (Trace S E) → Stats → String
    | some t, _ => s!"  {a.name} but not {b.name}: a run of {t.length} steps"
    | none, st => s!"  {a.name} but not {b.name}: none ({if st.complete then "all such runs explored" else "within the bound"})"
  let verdict := match pick with
    | some (t, yes, no) =>
      s!"DIFFER: a run of {t.length} steps satisfies {yes} but violates {no} (shortest such run, shown)"
    | none => s!"no difference between {p.name} and {q.name} found: every explored run satisfying one satisfies the other"
  let verdict := verdict ++ "\n" ++ dir p q t1 st1 ++ "\n" ++ dir q p t2 st2
  return { model := m.name, query := s!"differ {p.name} {q.name}", verdict, found := pick.isSome,
           trace := (pick.map (traceLines m ·.1)).getD #[], stats := st, limits := lim }

/-- Is this event sequence possible? Events are matched by their printed
form (`Model.showEvent`) among the enabled events at each step. Prints the
run and which properties hold at each step (a transition property is shown
for the transition into that state), and which `goals` (reachable
properties) the step reached. -/
def scenario (m : Model S E) (lim : Limits) (props : List (Property S E)) (evs : List String)
    (goals : List (Property S E) := []) : IO Report := do
  let t0 ← IO.monoMsNow
  let some s0 := m.init.head? | return { model := m.name, query := "scenario", verdict := "no initial state",
                                          found := false, stats := {}, limits := lim }
  let mut s := s0
  let mut steps : Array (E × S) := #[]
  let mut failure : Option String := none
  for txt in evs do
    match (m.events s).find? (m.showEvent · == txt) with
    | some e => let s' := m.step s e; steps := steps.push (e, s'); s := s'
    | none =>
      let enabled := (m.events s).map m.showEvent
      failure := some s!"IMPOSSIBLE: step {steps.size + 1} '{txt}' is not enabled; enabled: {", ".intercalate enabled}"
      break
  let eval (ps : List (Property S E)) (prev : S) : Option (E × S) → List (String × Bool)
    | none => ps.map fun p => (p.name, p.init prev)
    | some (e, s') => ps.map fun p => (p.name, p.step prev e s')
  let t : Trace S E := { init := s0, steps }
  let t1 ← IO.monoMsNow
  return { model := m.name, query := s!"scenario ({evs.length} events)",
           verdict := failure.getD s!"POSSIBLE: all {evs.length} events ran", found := failure.isNone,
           trace := traceLines m t (eval props) (eval goals),
           stats := { states := steps.size + 1, transitions := steps.size, depth := steps.size, ms := t1 - t0 },
           limits := lim, summary := s!"{steps.size} of {evs.length} events run" }

/-- Explore everything within the bounds; report the statistics. -/
def explore (m : Model S E) (lim : Limits) : IO Report := do
  let (_, st) ← bfs m lim {}
  return { model := m.name, query := "explore", verdict := "explored", found := false, stats := st, limits := lim }

/-! ## Packaging models for a command line -/

/-- What `check` does with a property: an `invariant` (of states) or a
`transition` property must hold on every run; a `reachable` one must hold
on some run, which shows that the model (and its bounds) can get there, so
the invariants do not hold vacuously. -/
inductive Kind where
  | invariant
  | transition
  | reachable
  deriving BEq, Repr, Inhabited

def Kind.name : Kind → String
  | .invariant => "invariant"
  | .transition => "transition"
  | .reachable => "reachable"

/-- A named property with its role and a one-line description. -/
structure Check (S E : Type) where
  property : Property S E
  kind : Kind := .invariant
  doc : String := ""

def Check.name (c : Check S E) : String := c.property.name

inductive Query where
  | explore
  | violates (p : String)
  | witness (p : String)
  | differ (p q : String)
  | scenario (evs : List String)
  /-- Every invariant has no violation and every reachable property a witness. -/
  | check

def steps (n : Nat) : String := if n == 1 then "1 step" else s!"{n} steps"

/-- `check`: one line per property, then the shortest run violating each
violated invariant. Fails (`found`) when an invariant is violated or a reachable property
is not reached. -/
def checkAll (m : Model S E) (lim : Limits) (cs : List (Check S E)) : IO Report := do
  let mut lines : Array String := #[]
  let mut runs : Array (String × Report) := #[]
  let mut failed := 0
  let mut stats : Stats := { complete := true }
  let mut ms := 0
  for c in cs do
    let always := c.kind != .reachable
    let r ← if always then violates m lim c.property else witness m lim c.property
    let bad := if always then r.found else !r.found
    let what := match always, r.found with
      | true, true => s!"violated after {steps (r.trace.size - 1)}"
      | true, false => if r.stats.complete then "holds on every reachable run" else "no violation within the bound"
      | false, true => s!"reached after {steps (r.trace.size - 1)}"
      | false, false => if r.stats.complete then "unreachable" else "not reached within the bound"
    ms := ms + r.stats.ms
    lines := lines.push s!"  {if bad then "FAIL" else "ok  "} {c.kind.name} {c.name}: {what}"
    if bad then failed := failed + 1
    if always && r.found then runs := runs.push (c.name, r)
    -- the statistics are those of the invariants' searches (a witness
    -- search stops at its first match), unless there are none
    if always || cs.all (·.kind == .reachable) then
      stats := { states := max stats.states r.stats.states, transitions := stats.transitions + r.stats.transitions,
                 depth := max stats.depth r.stats.depth, complete := stats.complete && r.stats.complete,
                 truncated := stats.truncated || r.stats.truncated, timedOut := stats.timedOut || r.stats.timedOut,
                 ms := stats.ms + r.stats.ms }
  stats := { stats with ms }
  let head := if failed == 0 then s!"OK: all {cs.length} properties hold" else s!"FAILED: {failed} of {cs.length} properties"
  let verdict := "\n".intercalate (head :: lines.toList)
  -- each violated invariant's run, the first one as the report's trace
  let header (n : String) (r : Report) := s!"shortest run violating {n} ({steps (r.trace.size - 1)}):"
  let verdict := match runs[0]? with
    | some (n, r) => verdict ++ "\n" ++ header n r
    | none => verdict
  let key (r : Report) := r.trace.map fun l => (l.event, l.changed)
  let rest := (runs.toList.drop 1).map fun (n, r) =>
    match runs.find? (key ·.2 == key r) with
    | some (n', _) => if n' == n then header n r ++ "\n" ++ renderTrace r.trace
                      else s!"shortest run violating {n}: the same run as for {n'}\n"
    | none => header n r ++ "\n" ++ renderTrace r.trace
  return { model := m.name, query := "check", verdict, found := failed != 0,
           trace := (runs[0]?.map (·.2.trace)).getD #[], stats, limits := lim,
           summary := some (String.join rest ++ statsLine stats lim) }

/-- A model with its properties, types erased. -/
structure Packed where
  name : String
  description : String
  /-- Name, kind and description of each property. -/
  properties : List (String × Kind × String)
  run : Limits → Query → IO (Except String Report)

def Packed.of (m : Model S E) (description : String) (props : List (Check S E)) : Packed where
  name := m.name
  description := description
  properties := props.map fun c => (c.name, c.kind, c.doc)
  run lim q := do
    let find (n : String) : Except String (Property S E) :=
      match props.find? (·.name == n) with
      | some c => .ok c.property
      | none => .error s!"unknown property {n}; known: {", ".intercalate (props.map (·.name))}"
    match q with
    | .explore => return .ok (← explore m lim)
    | .check => return .ok (← checkAll m lim props)
    | .violates n => match find n with
      | .ok p => return .ok (← violates m lim p)
      | .error e => return .error e
    | .witness n => match find n with
      | .ok p => return .ok (← witness m lim p)
      | .error e => return .error e
    | .differ a b => match find a, find b with
      | .ok p, .ok q => return .ok (← differ m lim p q)
      | .error e, _ | _, .error e => return .error e
    | .scenario evs =>
      let (goals, always) := props.partition (·.kind == .reachable)
      return .ok (← scenario m lim (always.map (·.property)) evs (goals.map (·.property)))

end Leanto.Explore
