import CorpusHard.Text.Expr
import Corpus.Enc

/-! Lean's results for the Expr program (hard corpus): the expression parser and
evaluator for integer arithmetic, and the spreadsheet-style cell sums. Inputs are
chosen by the author: precedence (1+2*3), parentheses, left-associative minus,
nested parentheses, an empty source, an unclosed parenthesis, a dangling operator,
a letter in the source, a leading minus, whitespace, and cells that are sums,
products, an empty list, and a cell that does not parse. Expected results are
Lean's own values (`Corpus.enc`). -/

def sources : List String :=
  ["1+2*3", "(1+2)*3", "10-4-3", "2*(3+4)*5", "", "(", "7/", "12", "-5", "2*-3",
   "1 + 2", "9x", "((2))", "100*100*100"]

def casesEvalText : List Lean.Json :=
  sources.map fun s => Corpus.case [Corpus.enc s] (Corpus.enc (Expr.evalText s))

def casesTokenCount : List Lean.Json :=
  sources.map fun s => Corpus.case [Corpus.enc s] (Corpus.enc (Expr.tokenCount s))

def casesWellFormed : List Lean.Json :=
  sources.map fun s => Corpus.case [Corpus.enc s] (Corpus.enc (Expr.wellFormed s))

def casesValueOrZero : List Lean.Json :=
  sources.map fun s => Corpus.case [Corpus.enc s] (Corpus.enc (Expr.valueOrZero s))

def cellSets : List (List String) :=
  [["1+1", "2*3", "10"], ["10", "-4"], [], ["(2"], ["9x", "1"], ["1+1", "2*3", "x"]]

def casesSumCells : List Lean.Json :=
  cellSets.map fun cs => Corpus.case [Corpus.enc cs] (Corpus.enc (Expr.sumCells cs))

def casesMaxCell : List Lean.Json :=
  cellSets.map fun cs => Corpus.case [Corpus.enc cs] (Corpus.enc (Expr.maxCell cs))

def casesNonNegative : List Lean.Json :=
  sources.map fun s => Corpus.case [Corpus.enc s] (Corpus.enc (Expr.nonNegative s))

def main : IO Unit :=
  IO.println (Lean.Json.mkObj [
    ("Expr.evalText", Lean.Json.arr casesEvalText.toArray),
    ("Expr.tokenCount", Lean.Json.arr casesTokenCount.toArray),
    ("Expr.wellFormed", Lean.Json.arr casesWellFormed.toArray),
    ("Expr.valueOrZero", Lean.Json.arr casesValueOrZero.toArray),
    ("Expr.sumCells", Lean.Json.arr casesSumCells.toArray),
    ("Expr.maxCell", Lean.Json.arr casesMaxCell.toArray),
    ("Expr.nonNegative", Lean.Json.arr casesNonNegative.toArray)
  ]).compress
