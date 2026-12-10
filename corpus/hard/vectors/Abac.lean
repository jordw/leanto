import CorpusHard.Policy.Abac
import Corpus.Enc

/-! Lean's results for the Abac program (hard corpus): attribute-based decisions
over a document policy, deny-overrides combination, and clearance checks.
Inputs are chosen by the author: an admin, a viewer, a finance user with a clearance,
a locked account (deny overrides a permit), an empty attribute list, an action no
rule covers, and the wildcard action. Expected results are Lean's own values
(`Corpus.enc`). -/

def actions : List String := ["invoice.read", "invoice.delete", "report.export", "unknown.action", ""]

def attrSets : List (List (String × String)) :=
  [[("role", "admin"), ("dept", "finance")], [("role", "viewer")], [("role", "admin"), ("locked", "true")],
   [("clearance", "3")], [("clearance", "1"), ("role", "viewer")], []]

def casesDecideDocument : List Lean.Json :=
  (actions.flatMap fun a => attrSets.map fun at_ => (a, at_)).map fun (a, at_) =>
    Corpus.case [Corpus.enc a, Corpus.enc at_] (Corpus.enc (Abac.decideDocument a at_))

def casesExplainDocument : List Lean.Json :=
  (actions.flatMap fun a => attrSets.map fun at_ => (a, at_)).map fun (a, at_) =>
    Corpus.case [Corpus.enc a, Corpus.enc at_] (Corpus.enc (Abac.explainDocument a at_))

def casesPermitted : List Lean.Json :=
  (actions.flatMap fun a => attrSets.map fun at_ => (a, at_)).map fun (a, at_) =>
    Corpus.case [Corpus.enc a, Corpus.enc at_] (Corpus.enc (Abac.permitted a at_))

def casesFirstEffect : List Lean.Json :=
  (actions.flatMap fun a => attrSets.map fun at_ => (a, at_)).map fun (a, at_) =>
    Corpus.case [Corpus.enc a, Corpus.enc at_] (Corpus.enc (Abac.firstEffect a at_))

def casesRulesForAction : List Lean.Json :=
  actions.map fun a => Corpus.case [Corpus.enc a] (Corpus.enc (Abac.rulesForAction a))

def casesClassOf : List Lean.Json :=
  attrSets.map fun at_ => Corpus.case [Corpus.enc at_] (Corpus.enc (Abac.classOf at_))

def casesWithinClearance : List Lean.Json :=
  attrSets.map fun at_ => Corpus.case [Corpus.enc at_] (Corpus.enc (Abac.withinClearance at_))

def casesHoldsWithoutAttributes : List Lean.Json :=
  [Corpus.case [] (Corpus.enc Abac.holdsWithoutAttributes)]

def main : IO Unit :=
  IO.println (Lean.Json.mkObj [
    ("Abac.decideDocument", Lean.Json.arr casesDecideDocument.toArray),
    ("Abac.explainDocument", Lean.Json.arr casesExplainDocument.toArray),
    ("Abac.permitted", Lean.Json.arr casesPermitted.toArray),
    ("Abac.firstEffect", Lean.Json.arr casesFirstEffect.toArray),
    ("Abac.rulesForAction", Lean.Json.arr casesRulesForAction.toArray),
    ("Abac.classOf", Lean.Json.arr casesClassOf.toArray),
    ("Abac.withinClearance", Lean.Json.arr casesWithinClearance.toArray),
    ("Abac.holdsWithoutAttributes", Lean.Json.arr casesHoldsWithoutAttributes.toArray)
  ]).compress
