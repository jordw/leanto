import Leanto
import CorpusHard.Text.Config

/-! # Text: numeric settings and their ranges (hard corpus, program 17, second module)

The service's numeric settings have ranges: a worker count between 1 and 64, a
timeout in seconds between 1 and 3600, a retry budget of at most 10. The check
reads the value of each setting from the config file and reports the ones out
of range, with their line numbers.

The numbers are read with `String.toNat?`, which leanto does not yet lower (see
the report), so this module is refused as a whole. The file structure, which
the check also needs, is in `CorpusHard.Text.Config` and is measured there.

Rules:

* A numeric setting must be a whole number written in decimal, with no sign and
  no separator. `-1`, `1_000` and `2.5` are not numbers and are reported as such.
* A setting outside its range is reported with the range it must lie in.
* A missing setting is not an error here: defaults apply, and `Config` reports
  the file's other problems.
-/

namespace ConfigRanges

open Config

/-- A numeric setting: its section, key, and the inclusive range it must be in. -/
structure Setting where
  sect : String
  key : String
  low : Nat
  high : Nat
  deriving Repr

/-- The numeric settings of the service, with their ranges. -/
def settings : List Setting := [
  { sect := "pool", key := "workers", low := 1, high := 64 },
  { sect := "pool", key := "queue", low := 0, high := 10000 },
  { sect := "http", key := "timeout_seconds", low := 1, high := 3600 },
  { sect := "http", key := "retries", low := 0, high := 10 },
  { sect := "cache", key := "ttl_minutes", low := 1, high := 1440 }
]

/-- Whether a string is a decimal whole number: digits only, not empty. -/
def isDecimal (s : String) : Bool :=
  !s.isEmpty && s.toList.all Char.isDigit

/-- The reason a setting's value is wrong, if it is. `none` when it is in range,
or when the setting is absent (defaults apply). -/
def problemOf (text : String) (st : Setting) : Option String :=
  match valueOf text st.sect st.key with
  | none => none
  | some v =>
    if !isDecimal v then some s!"[{st.sect}] {st.key} = {v}: not a whole number"
    else match v.toNat? with
      | none => some s!"[{st.sect}] {st.key} = {v}: not a whole number"
      | some n =>
        if n < st.low || n > st.high then
          some s!"[{st.sect}] {st.key} = {v}: must be between {st.low} and {st.high}"
        else none

/-- The range problems of a config file, in the order of `settings`. -/
@[leanto] def rangeProblems (text : String) : List String :=
  settings.filterMap (problemOf text)

/-- Whether every numeric setting that is present is in range. -/
@[leanto] def rangesOk (text : String) : Bool :=
  (rangeProblems text).isEmpty

/-- The value of a numeric setting, if it is present and a whole number. -/
@[leanto] def numericValue (text sect key : String) : Option Nat :=
  (valueOf text sect key).bind fun v => v.toNat?

/-- The worker count the pool will use: the file's value, or 4 when the setting
is absent or out of range (the default the service documents). -/
@[leanto] def workerCount (text : String) : Nat :=
  match numericValue text "pool" "workers" with
  | some n => if n ≥ 1 && n ≤ 64 then n else 4
  | none => 4

/-- The total of the timeout and retry budget, in seconds, when both are present
and in range. -/
@[leanto] def worstCaseSeconds (text : String) : Option Nat := do
  let t ← numericValue text "http" "timeout_seconds"
  let r ← numericValue text "http" "retries"
  if t < 1 || t > 3600 || r > 10 then none
  else pure (t * (r + 1))

end ConfigRanges
