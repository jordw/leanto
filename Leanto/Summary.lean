import Lean
import Leanto.Specs

/-!
# `leanto summary`: the specs, for a PR description

Markdown, one section per spec module (titled by the module doc's heading):
the assumptions the module doc states, then per spec its status, docstring,
statement (pretty-printed) and the axioms its proof uses.
-/

namespace Leanto.Summary

open Lean Meta Leanto.Specs

def trim (s : String) : String := s.trimAscii.toString

/-- Paragraphs of a docstring (blank-line separated), each on one line, except
that list items keep their own lines. -/
def paragraphs (doc : String) : List String :=
  let paras := (doc.splitOn "\n\n").map trim |>.filter (!·.isEmpty)
  paras.map fun p =>
    let lines := (p.splitOn "\n").map trim
    -- join continuation lines; a line starting a list item starts a new line
    let (acc, cur) := lines.foldl (init := (([] : List String), "")) fun (acc, cur) l =>
      if l.startsWith "- " || l.startsWith "* " then
        ((if cur.isEmpty then acc else acc ++ [cur]), l)
      else (acc, if cur.isEmpty then l else cur ++ " " ++ l)
    "\n".intercalate (acc ++ [cur])

def mentionsAssumption (s : String) : Bool :=
  (s.toLower.splitOn "assum").length > 1

/-- Sentences of a paragraph, split after `. ` (not inside backquotes). -/
def sentences (p : String) : List String := Id.run do
  let mut out := #[]
  let mut cur := ""
  let mut code := false
  let cs := p.toList.toArray
  for i in [0:cs.size] do
    let c := cs[i]!
    cur := cur.push c
    if c == '`' then code := !code
    if c == '.' && !code && (cs[i+1]? == some ' ' || cs[i+1]? == none) then
      out := out.push (trim cur)
      cur := ""
  if !(trim cur).isEmpty then out := out.push (trim cur)
  return out.toList

/-- What a spec module's docstring says about assumptions: list items or a
paragraph introducing a list, else the sentences, that mention one. -/
def assumptions (doc : String) : List String := Id.run do
  let mut out := #[]
  for p in paragraphs doc do
    unless mentionsAssumption p do continue
    let lines := p.splitOn "\n"
    if lines.length > 1 then
      let items := lines.filter mentionsAssumption
      -- "Assumptions:" followed by its items: keep them all
      if items.any (·.endsWith ":") then out := out ++ lines.toArray
      else out := out ++ items.toArray
    else if (p.toLower.startsWith "assum") || (p.toLower.startsWith "no assum") then
      out := out.push p
    else
      out := out ++ ((sentences p).filter mentionsAssumption).toArray
  return out.toList

/-- The heading (`# …`) of a module doc, and the doc without it. -/
def splitHeading (doc : String) : Option String × String :=
  let doc := trim doc
  if doc.startsWith "# " then
    match doc.splitOn "\n" with
    | h :: rest => (some (trim (h.drop 2).toString), "\n".intercalate rest)
    | [] => (none, doc)
  else (none, doc)

def modulePath (m : Name) : String :=
  "/".intercalate (m.components.map toString) ++ ".lean"

def code (s : String) : String := s!"`{s}`"

def statusIcon : Status → String
  | .proved => "✅"
  | .unproved => "⚠️"
  | _ => "❌"

/-- `e` pretty-printed as if written inside namespace `ns`. -/
def ppIn (ns : Name) (e : Expr) : MetaM String := do
  let f ← withTheReader Core.Context (fun c => { c with currNamespace := ns, openDecls := [] }) do
    ppExpr e
  return f.pretty 100

def axiomsNote (s : SpecInfo) : String :=
  if s.proof.isNone then "" else
  -- the standard axioms are listed once, at the top
  let axs := s.axioms.filter fun a => a != ``sorryAx && !standardAxioms.contains a
  if axs.isEmpty then ""
  else "; axioms: " ++ ", ".intercalate (axs.toList.map (code ∘ toString))

def specEntry (s : SpecInfo) : MetaM String := do
  let env ← getEnv
  let ns := s.name.getPrefix
  let short := s.name.replacePrefix ns .anonymous
  let doc := ((← findDocString? env s.name).map (fun d => " ".intercalate (((trim d).splitOn "\n").map trim))).getD ""
  let stmt ← match env.find? s.name with
    | some (.defnInfo d) => ppIn ns d.value
    | _ => pure ""
  let proof := match s.proof with
    | some p => s!" by {code p.toString}"
    | none => ""
  let stmt := "\n".intercalate ((stmt.splitOn "\n").map ("  " ++ ·))
  return s!"- {statusIcon s.status} **{code short.toString}**: {s.status.label}{proof}{axiomsNote s}\n" ++
    (if doc.isEmpty then "" else s!"  {doc}\n") ++
    s!"  ```lean\n{stmt}\n  ```\n"

def render (r : Report) : MetaM String := do
  let env ← getEnv
  let count (p : Status → Bool) := (r.specs.filter (p ·.status)).size
  let allAxs := r.specs.foldl (init := (#[] : Array Name)) fun acc s =>
    s.axioms.foldl (fun acc a => if acc.contains a then acc else acc.push a) acc
  let allAxs := allAxs.qsort Name.lt
  let mut out := "## Specs\n\n"
  out := out ++ s!"**{count (· == .proved)} of {r.specs.size} proved**"
  let others := [(count (· == .unproved), "not proved (tested only)"), (count (· == .sorry), "`sorry`"),
    (count (· matches .badAxioms _), "non-standard axioms"),
    (count (· matches .nativeDecide _), "proved by native_decide (compiler-trusted)"),
    (count (· == .missing), "missing")]
  for (n, what) in others do
    if n > 0 then out := out ++ s!", {n} {what}"
  out := out ++ ". Axioms used: " ++
    (if allAxs.isEmpty then "none" else ", ".intercalate (allAxs.toList.map (code ∘ toString))) ++
    (if allAxs.all (standardAxioms.contains ·) then " (all standard)" else "") ++ ".\n"
  unless r.badTheorems.isEmpty do
    out := out ++ "\n❌ Other theorems using `sorry` or non-standard axioms: " ++
      ", ".intercalate (r.badTheorems.toList.map (code ∘ toString ∘ (·.1))) ++ "\n"
  let mods := r.specs.map (·.module) |>.toList.eraseDups
  for m in mods do
    let doc := ((getModuleDoc? env m).bind (·[0]?)).map (·.doc) |>.getD ""
    let (title, body) := splitHeading doc
    out := out ++ s!"\n### {title.getD m.toString} ({code (modulePath m)})\n\n"
    let as := assumptions body
    -- a bare "Assumptions:" lead-in adds nothing under the heading below
    let as := as.filter fun a => !(a.endsWith ":" && (a.splitOn " ").length ≤ 2)
    let as := as.map fun a => if a.startsWith "- " || a.startsWith "* " then (a.drop 2).toString else a
    if as.isEmpty then out := out ++ "Assumptions: none stated in the spec file.\n\n"
    else
      out := out ++ "Assumptions (from the spec file):\n" ++ "".intercalate (as.map (s!"* {·}\n")) ++ "\n"
    for s in r.specs.filter (·.module == m) do
      out := out ++ (← specEntry s)
  return out

end Leanto.Summary
