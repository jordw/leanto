import Lean
import Leanto.Specs
import Leanto.Summary
import Leanto.Review.IR
import Leanto.Review.Extract
import Leanto.Review.Render
import Leanto.Vocab

/-!
# `leanto review`: the specs of a module, in English

Pairs the existing spec/proof report (`Leanto.Specs.check`, the one `leanto
check` and `leanto summary` use; the proof status is never computed here)
with the English of each spec's elaborated statement
(`Leanto.Review.Extract`, `Leanto.Review.Render`). The Lean statement is the
single source of truth; the English is a deterministic rendering of it, and
a rendering never confers "proved".

Rendering never fails the command: if reading a statement throws, the
statement is kept as Lean and reported `unsupported`.
-/

namespace Leanto.Review

open Lean Meta Leanto.Specs

structure Entry where
  info : SpecInfo
  rendering : Rendering
  /-- The English, one string per line. -/
  english : Array String
  /-- Lean kept as Lean inside the English. -/
  fallbacks : Array String
  /-- Terminology from `@[leanto_vocab]` annotations that the English uses. -/
  vocabulary : Array String
  notes : Array String
  /-- The statement, as Lean. -/
  lean : String
  /-- The spec's doc comment: written by a person, not checked. -/
  doc : String
  specLoc : String
  proofLoc : Option String

def locOf (env : Environment) (n : Name) : MetaM String := do
  let file := Summary.modulePath (moduleOf env n)
  match ← findDeclarationRanges? n with
  | some r => return s!"{file}:{r.range.pos.line}"
  | none => return file

/-- The entry of one spec. -/
def entryOf (vocab : Name → Option VocabEntry) (s : SpecInfo) : MetaM Entry := do
  let env ← getEnv
  let ns := s.name.getPrefix
  let lean ← match env.find? s.name with
    | some (.defnInfo d) => (try Summary.ppIn ns d.value catch _ => pure "")
    | _ => pure ""
  let (form, notes) ← try
      match ← Extract.review s.name vocab with
      | some (f, notes) => pure (f, notes)
      | none => pure (Form.lean lean, #["the statement is not a definition: kept as Lean"])
    catch e =>
      pure (Form.lean lean, #[s!"reading the statement failed ({← e.toMessageData.toString}): kept as Lean"])
  let doc := ((← findDocString? env s.name).map fun d => " ".intercalate ((d.trimAscii.toString.splitOn "\n").map (·.trimAscii.toString))).getD ""
  return {
    info := s, rendering := form.rendering, english := Render.english form,
    fallbacks := form.fallbacks, vocabulary := (Render.formVocab form).toList.eraseDups.toArray,
    notes, lean, doc,
    specLoc := ← locOf env s.name,
    proofLoc := ← match s.proof with
      | some p => do pure (some (← locOf env p))
      | none => pure none }

/-- The vocabulary declared for each function (`@[leanto_vocab]`). -/
def vocabOf (env : Environment) : Name → Option VocabEntry := Vocab.entry? env

def entries (vocab : Name → Option VocabEntry) (r : Report) : MetaM (Array Entry) :=
  r.specs.mapM (entryOf vocab)

def proofTag : Specs.Status → String
  | .proved => "proved"
  | .unproved => "unproved"
  | .missing => "missing"
  | .sorry => "sorry"
  | .badAxioms _ => "non_standard_axioms"
  | .nativeDecide _ => "native_decide"

structure Totals where
  total : Nat
  complete : Nat
  partly : Nat
  unsupported : Nat

def totals (es : Array Entry) : Totals :=
  let n (s : Rendering) := (es.filter (·.rendering == s)).size
  { total := es.size, complete := n .complete, partly := n .partly, unsupported := n .unsupported }

def legend : String :=
  "Reading guide: the English is a deterministic rendering of the elaborated Lean statement; it is not itself checked. \
   The Lean statement is the specification; it is proved only where the proof status says proved. «…» is terminology supplied by a @[leanto_vocab] annotation (rendering \"with vocabulary\"); \
   ⟦Lean: …⟧ is Lean the renderer did not read, kept in place."

def Totals.line (t : Totals) : String :=
  s!"{t.total} specs: {t.complete} complete, {t.partly} partial, {t.unsupported} unsupported (rendering)"

/-- Whether the English uses terminology from `@[leanto_vocab]` annotations:
the words are then partly the annotation author's, not only the renderer's. -/
def Entry.withVocabulary (e : Entry) : Bool := !e.vocabulary.isEmpty

/-- The rendering status as shown: `complete` is mechanical only; `complete,
with vocabulary` has terms an annotation labelled. -/
def Entry.renderingText (e : Entry) : String :=
  e.rendering.label ++ (if e.withVocabulary then ", with vocabulary" else "")

/-- The status line of one spec. -/
def Entry.statusLine (e : Entry) : String :=
  s!"proof: {e.info.status.label}; rendering: {e.renderingText}"

def indent (n : Nat) (ls : Array String) : String :=
  "".intercalate (ls.toList.map fun l => "".pushn ' ' n ++ l ++ "\n")

def renderText (es : Array Entry) (withLean : Bool) : String := Id.run do
  let mut out := ""
  for e in es do
    out := out ++ s!"{e.info.name}\n"
    out := out ++ s!"  {e.statusLine}\n"
    out := out ++ s!"  spec: {e.specLoc}" ++
      (match e.info.proof, e.proofLoc with
        | some p, some l => s!"; proof: {p} ({l})"
        | _, _ => "") ++ "\n"
    out := out ++ indent 2 e.english
    for n in e.notes do out := out ++ s!"  note: {n}\n"
    if withLean then
      out := out ++ "  Lean:\n" ++ indent 4 ((e.lean.splitOn "\n").toArray)
    out := out ++ "\n"
  out := out ++ (totals es).line ++ "\n"
  out := out ++ legend ++ "\n"
  return out

def renderMarkdown (es : Array Entry) : String := Id.run do
  let mut out := "# Specification review\n\n" ++ legend ++ "\n\n" ++ (totals es).line ++ ".\n"
  for e in es do
    out := out ++ s!"\n## `{e.info.name}`\n\n"
    out := out ++ s!"- Proof: {e.info.status.label}" ++
      (match e.info.proof, e.proofLoc with
        | some p, some l => s!" (`{p}`, {l})"
        | _, _ => "") ++ "\n"
    out := out ++ s!"- Rendering: {e.renderingText}\n- Spec: {e.specLoc}\n"
    if !e.doc.isEmpty then out := out ++ s!"- Author's comment (written by a person, not checked): {e.doc}\n"
    for n in e.notes do out := out ++ s!"- Note: {n}\n"
    out := out ++ "\nEnglish (generated from the Lean below):\n\n```text\n" ++ indent 0 e.english ++ "```\n"
    out := out ++ "\nLean specification:\n\n```lean\n" ++ e.lean ++ "\n```\n"
  return out

def entryJson (e : Entry) : Json :=
  let loc (s : String) : Json :=
    match s.splitOn ":" with
    | [f, l] => Json.mkObj [("file", f), ("line", l.toNat?.getD 0)]
    | _ => Json.mkObj [("file", s)]
  Json.mkObj [
    ("name", e.info.name.toString),
    ("module", e.info.module.toString),
    ("proof_status", proofTag e.info.status),
    ("proof_status_text", e.info.status.label),
    ("proof", match e.info.proof with | some p => Json.str p.toString | none => Json.null),
    ("proof_location", match e.proofLoc with | some l => loc l | none => Json.null),
    ("spec_location", loc e.specLoc),
    ("rendering", e.rendering.label),
    ("with_vocabulary", e.withVocabulary),
    ("english", Json.arr (e.english.map Json.str)),
    ("fallbacks", Json.arr (e.fallbacks.map Json.str)),
    ("vocabulary", Json.arr (e.vocabulary.map Json.str)),
    ("notes", Json.arr (e.notes.map Json.str)),
    ("lean", e.lean),
    ("author_comment", e.doc)]

def renderJson (es : Array Entry) : String :=
  let t := totals es
  (Json.mkObj [
    ("note", legend),
    ("totals", Json.mkObj [("total", t.total), ("complete", t.complete), ("partial", t.partly), ("unsupported", t.unsupported)]),
    ("specs", Json.arr (es.map entryJson))]).pretty ++ "\n"

end Leanto.Review
