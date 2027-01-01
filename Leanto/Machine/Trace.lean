import Lean
import Std.Data.HashSet
import Std.Data.HashMap
import Leanto.Json
import Leanto.JsonDecode
import Leanto.Workflow
import Leanto.Machine.Chunks
import Leanto.Machine.Symmetry

namespace Leanto

namespace Machine

variable {σ ι : Type} (m : Machine σ ι)

/-- The shortest input sequence reaching `target` (rebuilt from the
search's parent map), with the states along it, `init` first. -/
def pathTo [BEq σ] [Hashable σ] (r : Result σ ι) (target : σ) : List ι × List σ := Id.run do
  let mut inputs : List ι := []
  let mut states : List σ := [target]
  let mut cur := target
  while cur != m.init do
    match r.parent[cur]? with
    | some (p, i) => inputs := i :: inputs; states := p :: states; cur := p
    | none => break
  return (inputs, states)

/-- The trace to `target`. -/
def traceTo [BEq σ] [Hashable σ] [EncodeJson σ] [EncodeJson ι]
    (name : String) (r : Result σ ι) (target : σ) : Trace σ ι :=
  let (inputs, states) := m.pathTo r target
  { machine := name,
    steps := states.zipIdx.map fun (s, k) =>
      { state := s, input := if k == 0 then none else inputs[k - 1]? } }

/-- The trace to `target` as JSON text. -/
def traceText [BEq σ] [Hashable σ] [EncodeJson σ] [EncodeJson ι]
    (name : String) (r : Result σ ι) (target : σ) : String :=
  encodeJson (m.traceTo name r target)

/-! ## A human-readable rendering of a trace

Alongside the JSON trace (whose lines keep their exact text and place),
a failure also prints the same states and inputs as compact one-line
JSON (the representation the JSON trace already uses), truncated if
long, one step per line. Long traces elide the middle, keeping the
first and last steps and any marked step (the last step, a loop start). -/

/-- One line at most `maxChars` characters: newlines and tabs become
spaces, and an over-long text is cut with a trailing `...`. -/
def compactText (maxChars : Nat) (s : String) : String :=
  let chars := s.toList.map fun c => if c == '\n' || c == '\r' || c == '\t' then ' ' else c
  if chars.length ≤ maxChars then String.ofList chars
  else String.ofList (chars.take (maxChars - 3)) ++ "..."

/-- Where `new` differs from `old`, each part by its way in the JSON and what is there now. -/
partial def changedParts (path : String) (old new : Lean.Json) : List String :=
  let at_ (k : String) := if path.isEmpty then k else s!"{path}.{k}"
  let whole := [s!"{if path.isEmpty then "state" else path} = {compactText 80 new.compress}"]
  if old.compress == new.compress then [] else
  match old, new with
  | .obj a, .obj b =>
    if (a.toList.map (·.1)) != (b.toList.map (·.1)) then whole
    else (a.toList.zip b.toList).flatMap fun ((k, x), (_, y)) => changedParts (at_ k) x y
  | .arr a, .arr b =>
    if a.size != b.size then whole
    else ((a.toList.zip b.toList).zipIdx).flatMap fun ((x, y), i) => changedParts (at_ (toString i)) x y
  | _, _ => whole

/-- The state after a step: whole if it is short, and else what the step changed. -/
def stepText (old new : String) : String :=
  if new.length ≤ 120 then compactText 120 new else
  match Lean.Json.parse old, Lean.Json.parse new with
  | .ok a, .ok b => match changedParts "" a b with
    | [] => "(nothing changed)"
    | ps => "changed: " ++ "; ".intercalate (ps.take 12) ++ (if ps.length > 12 then s!"; and {ps.length - 12} more" else "")
  | _, _ => compactText 120 new

/-- A value as the JSON trace prints it, compact on one line. -/
def compactJson [EncodeJson α] (v : α) : String :=
  compactText 120 (encodeJson v)

/-- The human-readable steps: `Initial state`, then `Input <input>` per
step, the state reached, and any note (`← …`) on the loop-start step
(`loopStart`) or the last step (`finalNote`). Leading blank line, no
trailing newline; empty when there are no steps. -/
def humanStepsText [EncodeJson σ] [EncodeJson ι] (entries : List (TraceEntry σ ι))
    (loopStart : Option Nat) (finalNote : Option String) : String := Id.run do
  if entries.isEmpty then return ""
  let n := entries.length
  let labelOf : Nat → TraceEntry σ ι → String := fun k e =>
    match k, e.input with
    | 0, none => "Initial state"
    | _, some i => "Input " ++ compactJson i
    | _, none => "Input"
  let noteOf : Nat → String := fun k =>
    let notes := (if loopStart == some k then ["loop starts here"] else []) ++
      (if k + 1 == n then finalNote.toList else [])
    if notes.isEmpty then "" else "  \u2190 " ++ "; ".intercalate notes
  let texts := entries.map fun e => encodeJson e.state
  let rows := entries.zipIdx.map fun (e, k) =>
    (k, labelOf k e, if k == 0 then compactJson e.state else stepText (texts[k - 1]?.getD "") (texts[k]?.getD ""), noteOf k)
  let widest := rows.foldl (fun w r => max w r.2.1.toList.length) 0
  let width := min (widest + 2) 44
  let lineOf : (Nat × String × String × String) → String := fun r =>
    let label := r.2.1
    let padded := if label.toList.length ≥ width then label ++ "  "
      else label ++ String.join (List.replicate (width - label.toList.length) " ")
    "  " ++ padded ++ r.2.2.1 ++ r.2.2.2
  let specials := loopStart.toList ++ [n - 1]
  let around := specials.flatMap fun s => [s - 1, s, s + 1]
  let shown := (List.range n).filter fun k =>
    n ≤ 24 || k < 8 || n - k ≤ 8 || around.contains k
  let mut lines : List String := []
  let mut prev : Option Nat := none
  for k in shown do
    match prev with
    | some p =>
      if k > p + 1 then lines := lines ++ [s!"  ... ({k - p - 1} step(s) omitted) ..."]
    | none =>
      if k > 0 then lines := lines ++ [s!"  ... ({k} step(s) omitted) ..."]
    prev := some k
    match rows[k]? with
    | some r => lines := lines ++ [lineOf r]
    | none => pure ()
  return "\n" ++ "\n".intercalate lines

/-- The human-readable trace of `t`, marking its last step with
`finalNote` (for example `invariant violated`). -/
def humanTraceText [EncodeJson σ] [EncodeJson ι] (t : Trace σ ι)
    (finalNote : String) : String :=
  humanStepsText t.steps none (some finalNote)

/-- Distances to a settled state, by backward search from the settled
visited states over the bounded model's transitions. Passes repeat until
one ranks nothing new (more passes would repeat it); lookups go through a
hash map, the result is the list `checkSettleCertificate` reads. -/
def settleDistances [BEq σ] [Hashable σ] (visited : List σ) : List (σ × Nat) := Id.run do
  let mut dist : List (σ × Nat) := []
  let mut ranked : Std.HashMap σ Nat := {}
  for s in visited do
    if m.settled s then
      dist := (s, 0) :: dist
      ranked := ranked.insert s 0
  for _ in visited do
    let mut changed := false
    for s in visited do
      if ranked.contains s then continue
      for i in m.inputs do
        let some s' := m.step s i | continue
        if let some d := ranked[s']? then
          dist := (s, d + 1) :: dist
          ranked := ranked.insert s (d + 1)
          changed := true
          break
    if !changed then break
  return dist


end Machine

end Leanto
