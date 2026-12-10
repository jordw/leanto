import CorpusHard.Text.Csv
import Corpus.Enc

/-! Lean's results for the Csv program (hard corpus): one-line and table parsing,
the field count and field access, quoting and writing, and the shape check
between a header and a line. Inputs are chosen by the author: plain fields, an
empty field, quoted commas, doubled quotes, a carriage return, an unclosed quote,
a stray quote in the middle of a field, an empty line, and a table with a
trailing line feed. Expected results are Lean's own values (`Corpus.enc`). -/

def lines : List String :=
  ["a,b,c", "\"x,y\",z", "\"he said \"\"hi\"\"\",2", "a,,c", "", "\"unclosed,x", "a,b\"c", "1,2,3\r", "only"]

def casesFields : List Lean.Json :=
  lines.map fun l => Corpus.case [Corpus.enc l] (Corpus.enc (Csv.fields l))

def casesFieldCount : List Lean.Json :=
  lines.map fun l => Corpus.case [Corpus.enc l] (Corpus.enc (Csv.fieldCount l))

def casesField : List Lean.Json :=
  (lines.flatMap fun l => [0, 1, 2, 5].map fun c => (l, c)).map fun (l, c) =>
    Corpus.case [Corpus.enc l, Corpus.enc c] (Corpus.enc (Csv.field l c))

def casesWellFormed : List Lean.Json :=
  lines.map fun l => Corpus.case [Corpus.enc l] (Corpus.enc (Csv.wellFormed l))

def fieldSets : List (List String) :=
  [["a", "b", "c"], ["x,y", "z"], ["he said \"hi\"", "2"], ["", ""], [], ["line\nbreak"]]

def casesWriteLine : List Lean.Json :=
  fieldSets.map fun fs => Corpus.case [Corpus.enc fs] (Corpus.enc (Csv.writeLine fs))

def casesRoundTrip : List Lean.Json :=
  lines.map fun l => Corpus.case [Corpus.enc l] (Corpus.enc (Csv.roundTrip l))

def casesWrittenLength : List Lean.Json :=
  fieldSets.map fun fs => Corpus.case [Corpus.enc fs] (Corpus.enc (Csv.writtenLength fs))

def tables : List String :=
  ["name,qty\nap,3\npear,10\n", "name,qty\nap,3", "", "a,\"b\nc\",d\n", "x,\"open\n", "h1,h2\n\"q,1\",2\r\n"]

def casesParseTable : List Lean.Json :=
  tables.map fun t => Corpus.case [Corpus.enc t] (Corpus.enc (Csv.parseTable t))

def casesRowCount : List Lean.Json :=
  tables.map fun t => Corpus.case [Corpus.enc t] (Corpus.enc (Csv.rowCount t))

def rowSets : List (List (List String)) :=
  [[["a", "bb"], ["ccc", "d"]], [["x"]], [], [["", "long cell here"], ["1", "2"]]]

def casesColumnWidths : List Lean.Json :=
  rowSets.map fun rs => Corpus.case [Corpus.enc rs] (Corpus.enc (Csv.columnWidths rs))

def casesStrayQuote : List Lean.Json :=
  lines.map fun l => Corpus.case [Corpus.enc l] (Corpus.enc (Csv.strayQuote l))

def casesSameShape : List Lean.Json :=
  ([("a,b,c", "1,2,3"), ("a,b,c", "1,2"), ("a", "\"x,y\""), ("a,b", "\"x,y\",z"), ("a,b", "\"unclosed")] :
    List (String × String)).map fun (h, l) =>
    Corpus.case [Corpus.enc h, Corpus.enc l] (Corpus.enc (Csv.sameShape h l))

def main : IO Unit :=
  IO.println (Lean.Json.mkObj [
    ("Csv.fields", Lean.Json.arr casesFields.toArray),
    ("Csv.fieldCount", Lean.Json.arr casesFieldCount.toArray),
    ("Csv.field", Lean.Json.arr casesField.toArray),
    ("Csv.wellFormed", Lean.Json.arr casesWellFormed.toArray),
    ("Csv.writeLine", Lean.Json.arr casesWriteLine.toArray),
    ("Csv.roundTrip", Lean.Json.arr casesRoundTrip.toArray),
    ("Csv.writtenLength", Lean.Json.arr casesWrittenLength.toArray),
    ("Csv.parseTable", Lean.Json.arr casesParseTable.toArray),
    ("Csv.rowCount", Lean.Json.arr casesRowCount.toArray),
    ("Csv.columnWidths", Lean.Json.arr casesColumnWidths.toArray),
    ("Csv.strayQuote", Lean.Json.arr casesStrayQuote.toArray),
    ("Csv.sameShape", Lean.Json.arr casesSameShape.toArray)
  ]).compress
