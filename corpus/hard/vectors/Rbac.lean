import CorpusHard.Policy.Rbac
import Corpus.Enc

/-! Lean's results for the Rbac program (hard corpus): the role inheritance
closure, cycle detection and permission-pattern well-formedness. Inputs are
chosen by the author: a chain of three roles, a diamond, a self-loop, a two-role
cycle, a role with no parents, an unknown role, and wildcard patterns that are
right and wrong (`*` alone, `invoice.*`, a trailing dot, a wildcard in the
middle). Expected results are Lean's own values (`Corpus.enc`). -/

def chain : List (String × String) := [("editor", "viewer"), ("admin", "editor")]
def diamond : List (String × String) := [("staff", "viewer"), ("staff", "editor"), ("editor", "viewer"), ("admin", "staff")]
def selfLoop : List (String × String) := [("admin", "admin")]
def twoCycle : List (String × String) := [("a", "b"), ("b", "a"), ("c", "a")]
def noInherit : List (String × String) := []

def inheritSets : List (List (String × String)) := [chain, diamond, selfLoop, twoCycle, noInherit]

def roleSets : List (List String) := [["admin"], ["viewer"], ["editor", "admin"], ["nobody"], []]

def casesEffectiveRoleCount : List Lean.Json :=
  (inheritSets.flatMap fun inh => roleSets.map fun rs => (inh, rs)).map fun (inh, rs) =>
    Corpus.case [Corpus.enc inh, Corpus.enc rs] (Corpus.enc (Rbac.effectiveRoleCount inh rs))

def casesHasCycle : List Lean.Json :=
  inheritSets.map fun inh => Corpus.case [Corpus.enc inh] (Corpus.enc (Rbac.hasCycle inh))

def casesWellFormedPattern : List Lean.Json :=
  ["invoice.read", "invoice.*", "*", "invoice.", "invoice.*.read", "", ".a", "a..b", "inv*ce"].map fun p =>
    Corpus.case [Corpus.enc p] (Corpus.enc (Rbac.wellFormedPattern p))

def main : IO Unit :=
  IO.println (Lean.Json.mkObj [
    ("Rbac.effectiveRoleCount", Lean.Json.arr casesEffectiveRoleCount.toArray),
    ("Rbac.hasCycle", Lean.Json.arr casesHasCycle.toArray),
    ("Rbac.wellFormedPattern", Lean.Json.arr casesWellFormedPattern.toArray)
  ]).compress
