import Leanto

/-! # Text: a CSV reader and writer (hard corpus, program 16)

The import job reads customer files exported from spreadsheets. They are
RFC-4180-style CSV: fields separated by commas, a field may be wrapped in
double quotes, a quote inside a quoted field is written doubled (`""`), and a
quoted field may contain commas and line breaks.

Rules the importer depends on:

* **Quotes only open a field at its start.** A quote in the middle of an
  unquoted field is an ordinary character. Spreadsheets write `5" screen` as
  is, and the importer keeps it.
* **An unterminated quote is an error.** A file whose quoted field never closes
  is rejected as a whole (`none`); the importer does not guess where the field
  ends.
* **Rows end at a newline outside quotes.** A newline inside quotes belongs to
  the field. A carriage return before a newline is dropped.
* **Writing escapes what reading needs.** A field is quoted when it contains a
  comma, a quote, or a line break, and its quotes are doubled, so that reading
  what was written gives the same fields back (`roundTrip`).

Fields are processed one character at a time. Positions are 0-based character
indices, so an error can name the place in the line.
-/

namespace Csv

/-- Reads one line of CSV into its fields, one character at a time. The fuel
is the number of characters plus one, so the walk always finishes. `none` if a
quoted field is not closed before the end of the line. A field's text is what
its characters spell, with doubled quotes collapsed. -/
def readLine : Nat → List Char → Bool → List Char → List String → Option (List String)
  | 0, _, _, _, _ => none
  | _ + 1, [], true, _, _ => none
  | _ + 1, [], false, cur, fs => some ((String.ofList cur.reverse :: fs).reverse)
  | fuel + 1, c :: cs, false, cur, fs =>
    if c == ',' then readLine fuel cs false [] (String.ofList cur.reverse :: fs)
    else if c == '"' && cur.isEmpty then readLine fuel cs true [] fs
    else readLine fuel cs false (c :: cur) fs
  | fuel + 1, c :: cs, true, cur, fs =>
    if c == '"' then
      match cs with
      | '"' :: rest => readLine fuel rest true ('"' :: cur) fs
      | _ => readLine fuel cs false cur fs
    else readLine fuel cs true (c :: cur) fs

/-- The fields of a list of characters forming one line. -/
def lineFields (cs : List Char) : Option (List String) :=
  readLine (cs.length + 1) cs false [] []

/-- The fields of one CSV line. `none` for an unterminated quote. -/
@[leanto] def fields (line : String) : Option (List String) :=
  lineFields line.toList

/-- The number of fields in a line, if the line is well formed. -/
@[leanto] def fieldCount (line : String) : Option Nat :=
  (fields line).map List.length

/-- The field at a 0-based column of a line, if the line is well formed and
has that column. -/
@[leanto] def field (line : String) (column : Nat) : Option String := do
  let fs ← fields line
  fs[column]?

/-- Whether a line is well formed: every quoted field is closed. -/
@[leanto] def wellFormed (line : String) : Bool :=
  (fields line).isSome

/-- Whether a field must be quoted when written: it contains a comma, a quote, a
carriage return or a line feed. -/
def needsQuotes (f : String) : Bool :=
  f.toList.any fun c => c == ',' || c == '"' || c == '\r' || c == '\n'

/-- A field as it is written: quoted and with its quotes doubled, if needed. -/
def quoteField (f : String) : String :=
  if needsQuotes f then
    "\"" ++ String.ofList (f.toList.flatMap fun c => if c == '"' then ['"', '"'] else [c]) ++ "\""
  else f

/-- A line from its fields. -/
@[leanto] def writeLine (fs : List String) : String :=
  ",".intercalate (fs.map quoteField)

/-- Whether writing a line's fields and reading the result gives the same
fields back. Lines that are not well formed have no round trip. -/
@[leanto] def roundTrip (line : String) : Bool :=
  match fields line with
  | none => false
  | some fs => fields (writeLine fs) == some fs

/-- The number of characters a line has after it is written, including the
commas and the quotes it needs. -/
@[leanto] def writtenLength (fs : List String) : Nat :=
  (writeLine fs).length

/-- Splits a text into rows: a row ends at a line feed outside quotes; a carriage
return just before that line feed is dropped. The fuel is the text's length
plus one. `none` if a quote never closes. -/
def splitRows : Nat → List Char → Bool → List Char → List (List Char) → Option (List (List Char))
  | 0, _, _, _, _ => none
  | _ + 1, [], true, _, _ => none
  | _ + 1, [], false, cur, rows => some (((cur.reverse) :: rows).reverse)
  | fuel + 1, c :: cs, false, cur, rows =>
    if c == '\n' then
      let row := match cur with
        | '\r' :: rest => rest
        | _ => cur
      splitRows fuel cs false [] (row.reverse :: rows)
    else if c == '"' then splitRows fuel cs true (c :: cur) rows
    else splitRows fuel cs false (c :: cur) rows
  | fuel + 1, c :: cs, true, cur, rows =>
    if c == '"' then splitRows fuel cs false (c :: cur) rows
    else splitRows fuel cs true (c :: cur) rows

/-- Parses a text of CSV rows into rows of fields. An empty last row (a text
ending in a line feed) is not a row. `none` for an unterminated quote. -/
@[leanto] def parseTable (text : String) : Option (List (List String)) := do
  let rows ← (splitRows (text.length + 1) text.toList false [] []).map id
  let nonEmpty := rows.filter fun r => !r.isEmpty
  nonEmpty.mapM lineFields

/-- The number of rows of a text (blank rows excluded), if it parses. -/
@[leanto] def rowCount (text : String) : Option Nat :=
  (parseTable text).map List.length

/-- The width of each column: the most characters any row puts in it. -/
@[leanto] def columnWidths (rows : List (List String)) : List Nat :=
  let width := rows.foldl (fun (acc : List Nat) r =>
    let padded := acc ++ List.replicate (r.length - acc.length) 0
    List.zipWith (fun a f => max a f.length) padded r ++ padded.drop r.length) []
  width

/-- The 0-based position of the first quote that is not at the start of a
field, in a line: a stray quote in an unquoted field. `none` when there is none. -/
@[leanto] def strayQuote (line : String) : Option Nat :=
  let rec go : List Char → Nat → Bool → Option Nat
    | [], _, _ => none
    | c :: cs, i, atStart =>
      if c == ',' then go cs (i + 1) true
      else if c == '"' && !atStart then some i
      else go cs (i + 1) false
  go line.toList 0 true

/-- Whether a line has the same number of fields as a header. -/
@[leanto] def sameShape (header line : String) : Bool :=
  match fieldCount header, fieldCount line with
  | some a, some b => a == b
  | _, _ => false

end Csv
