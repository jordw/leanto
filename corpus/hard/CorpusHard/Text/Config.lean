import Leanto

/-! # Text: configuration files (hard corpus, program 17)

Each service reads its settings from an INI-style file: sections in square
brackets, `key = value` lines, and `#` comments. The config check runs in CI
and rejects a change to the file before it is deployed, so a mistake shows as
a list of messages with line numbers, not as a crash in production.

Rules:

* **Structure.** A section header is `[name]`, the name being letters, digits,
  `-` or `.`. A line that is blank, a comment (`#` first), a header or a
  `key = value` line is valid; any other line is an error.
* **Keys.** A key is letters, digits and `_`, and may be given once per section.
  A repeated key is an error at its second occurrence, and the first wins.
* **Values.** A value is the text after the first `=`, trimmed of spaces at both
  ends. Quotes around a value are removed when it is a whole quoted string.
* **Errors, not exits.** The check collects every problem in file order, with
  the line number, rather than stopping at the first.

Numeric settings and their ranges are checked by `ConfigRanges`, which is a
separate module: parsing a number from text uses `String.toNat?`, which leanto
does not yet lower (see the report).
-/

namespace Config

/-- A line of a config file, classified. -/
inductive Line where
  | blank
  | comment
  | sect (name : String)
  | pair (key value : String)
  | bad
  deriving DecidableEq, Repr

/-- Whether a character may appear in a section name. -/
def nameChar (c : Char) : Bool :=
  c.isAlphanum || c == '-' || c == '.'

/-- Whether a character may appear in a key. -/
def keyChar (c : Char) : Bool :=
  c.isAlphanum || c == '_'

/-- Whether every character of a string satisfies a predicate, and it is not
empty. -/
def allNonEmpty (p : Char → Bool) (s : String) : Bool :=
  !s.isEmpty && s.toList.all p

/-- Removes a pair of double quotes around a whole value, if it has them. -/
def unquote (v : String) : String :=
  if v.length ≥ 2 && v.startsWith "\"" && v.endsWith "\"" then
    ((v.drop 1).dropEnd 1).toString
  else v

/-- Classifies one line of a config file. -/
def classify (raw : String) : Line :=
  let line := raw.trimAscii.toString
  if line.isEmpty then .blank
  else if line.startsWith "#" then .comment
  else if line.startsWith "[" && line.endsWith "]" then
    let name := ((line.drop 1).dropEnd 1).toString
    if allNonEmpty nameChar name then .sect name else .bad
  else match line.splitOn "=" with
    | k :: rest =>
      let key := k.trimAscii.toString
      if rest.isEmpty then .bad
      else if !allNonEmpty keyChar key then .bad
      else .pair key (unquote (String.intercalate "=" rest).trimAscii.toString)
    | [] => .bad

/-- A problem found in a file, with its 1-based line number. -/
structure Problem where
  line : Nat
  message : String
  deriving Repr

/-- The state of the scan: the current section, the keys seen in it, and the
problems found so far, most recent first. -/
structure Scan where
  sect : String
  seen : List (String × String)
  problems : List Problem

/-- Scans one classified line. -/
def scanLine (n : Nat) (raw : String) (st : Scan) : Scan :=
  match classify raw with
  | .blank => st
  | .comment => st
  | .sect name => { st with sect := name }
  | .bad => { st with problems := ⟨n, "not a sect, key or comment"⟩ :: st.problems }
  | .pair k v =>
    if st.seen.contains (st.sect, k) then
      { st with problems := ⟨n, s!"duplicate key {k} in [{st.sect}]"⟩ :: st.problems }
    else
      { st with seen := (st.sect, k) :: st.seen }

/-- Scans every line of a file, numbering them from 1. -/
def scanFile (text : String) : Scan :=
  let (_, st) := (text.splitOn "\n").foldl (fun (acc : Nat × Scan) raw =>
    (acc.1 + 1, scanLine (acc.1 + 1) raw acc.2)) (0, { sect := "", seen := [], problems := [] })
  st

/-- The problems of a config file, in line order, as messages with their line
numbers. An empty list means the file is well formed. -/
@[leanto] def problems (text : String) : List String :=
  ((scanFile text).problems.reverse).map fun p => s!"line {p.line}: {p.message}"

/-- Whether a config file is well formed. -/
@[leanto] def wellFormed (text : String) : Bool :=
  (scanFile text).problems.isEmpty

/-- The number of sections in a file, as the scan sees them (a section that is
repeated counts each time it is written). -/
@[leanto] def sectionCount (text : String) : Nat :=
  ((text.splitOn "\n").filter fun raw =>
    match classify raw with
    | .sect _ => true
    | _ => false).length

/-- The value of a key in a section, the first one written, if the file has it.
Lines are read in order; a duplicate later in the file does not change the
answer. -/
@[leanto] def valueOf (text sect key : String) : Option String :=
  let rec go : List String → String → Option String
    | [], _ => none
    | raw :: rest, sec =>
      match classify raw with
      | .sect name => go rest name
      | .pair k v => if sec == sect && k == key then some v else go rest sec
      | _ => go rest sec
  go (text.splitOn "\n") ""

/-- The keys of one section, in the order they are first written. -/
@[leanto] def keysOf (text sect : String) : List String :=
  let rec go : List String → String → List String → List String
    | [], _, acc => acc.reverse
    | raw :: rest, sec, acc =>
      match classify raw with
      | .sect name => go rest name acc
      | .pair k _ => if sec == sect && !acc.contains k then go rest sec (k :: acc) else go rest sec acc
      | _ => go rest sec acc
  go (text.splitOn "\n") "" []

/-- Whether a file defines a key in a section. -/
@[leanto] def hasKey (text sect key : String) : Bool :=
  (valueOf text sect key).isSome

/-- The section names of a file, in the order first written, without repeats. -/
@[leanto] def sectionNames (text : String) : List String :=
  let names := (text.splitOn "\n").filterMap fun raw =>
    match classify raw with
    | .sect name => some name
    | _ => none
  names.eraseDups

/-- A value in a file, unquoted and trimmed; `none` for a key that is absent or
has an empty value. -/
@[leanto] def nonEmptyValue (text sect key : String) : Option String :=
  match valueOf text sect key with
  | some v => if v.isEmpty then none else some v
  | none => none

/-- Whether a file's first section is `[general]`, which every file must start
with. -/
@[leanto] def startsWithGeneral (text : String) : Bool :=
  match sectionNames text with
  | first :: _ => first == "general"
  | [] => false

end Config
