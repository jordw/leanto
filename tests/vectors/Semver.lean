import Examples.Semver

/-! Conformance vectors for `Examples.Semver`: Lean's own results for
`Version.parse` (valid and invalid inputs, with the parsed fields and the
printed form), `Version.compare` on every pair of a list of versions, and
`satisfies` on every pair of ranges and versions. JSON as in §3.5: numbers are
decimal strings. Every language's test suite replays this file. -/

open Lean Examples.Semver

def nat (n : Nat) : Json := .str (toString n)

def identJson : Examples.Semver.Ident → Json
  | .num n => Json.mkObj [("num", nat n)]
  | .alnum s => Json.mkObj [("alnum", .str s)]

def versionJson (v : Version) : Json :=
  Json.mkObj [("major", nat v.major), ("minor", nat v.minor), ("patch", nat v.patch),
    ("pre", .arr (v.pre.map identJson).toArray), ("build", .arr (v.build.map Json.str).toArray),
    ("printed", .str v.toString)]

def big : String := toString (2 ^ 64)

/-- Inputs to `Version.parse`: the grammar's edge cases, valid and not. -/
def parseInputs : List String := [
  "", "1", "1.2", "1.2.3", "0.0.0", "10.20.30", "01.0.0", "1.02.3", "1.2.03", "00.0.0", "1.2.3.4",
  "v1.2.3", " 1.2.3", "1.2.3 ", "-1.2.3", "1.-2.3", "+1.2.3", "1..3", ".1.2.3", "1.2.3.", "a.b.c",
  "1.2.3-", "1.2.3+", "1.2.3-+", "1.2.3-+b", "1.2.3-a+", "1.2.3-alpha", "1.2.3-alpha.1", "1.2.3-0",
  "1.2.3-00", "1.2.3-01", "1.2.3-0a", "1.2.3-a0", "1.2.3-a.b.c", "1.2.3-a..b", "1.2.3-.a", "1.2.3-a.",
  "1.2.3--", "1.2.3---", "1.2.3-x-y-z.--", "1.2.3-a-b.c", "1.2.3+build", "1.2.3+build.01",
  "1.2.3+a+b", "1.2.3+.a", "1.2.3+a..b", "1.2.3-rc.1+build.5", "1.2.3+build-5.x", "1.2.3-é",
  "1.2.3+é", "1.2.3-𝄞", "1.2.3-alpha_beta", "1.2.3-a b", "1.0.0-0.3.7", "1.0.0-x.7.z.92",
  "1.0.0-x-y-z.--", "1.0.0+20130313144700", "1.0.0-beta+exp.sha.5114f85",
  "1.0.0+21AF26D3----117B344092BD", s!"{big}.0.0", s!"0.{big}.1", s!"1.2.{big}",
  s!"1.2.3-{big}", s!"1.2.3-{big}a", "99999999999999999999.999999999999999999.99999999999999",
  "1.2.3-999999999999999999999.0", "1.2.3+0", "1.2.3-0+0", "١.2.3"]

/-- Versions compared pairwise: the semver spec's ordered examples, equal
precedence with different build metadata, numeric against alphanumeric
identifiers, and numbers past 2^64. -/
def compareInputs : List String := [
  "1.0.0-alpha", "1.0.0-alpha.1", "1.0.0-alpha.beta", "1.0.0-beta", "1.0.0-beta.2",
  "1.0.0-beta.11", "1.0.0-rc.1", "1.0.0", "1.0.0+build.1", "1.0.0+other", "1.0.0-alpha+x",
  "0.0.0", "0.0.1", "0.1.0", "2.0.0", "2.1.0", "2.1.1", "10.0.0", "1.0.0-0", "1.0.0-1", "1.0.0-9",
  "1.0.0-10", "1.0.0-a", "1.0.0-A", "1.0.0-a-", "1.0.0--", "1.0.0-alpha.1.1", "1.0.0-alpha.0",
  s!"{big}.0.0", "18446744073709551615.0.0", s!"1.0.0-{big}", "1.0.0-18446744073709551615"]

def ranges : List String := [
  ">=1.2.0 <2.0.0", "^1.2.3", "^0.2.3", "^0.0.3", "^0.0.0", "~1.2.3", "~0.2.3", "1.2.3", "=1.2.3",
  ">1.0.0", "<1.0.0", "<=1.0.0", ">=1.0.0", ">=1.0.0-alpha", "<1.0.0 || >=2.0.0",
  "^1.0.0 || ^2.0.0", "  >=1.0.0   <1.1.0  ", ">=1.0.0 <1.0.0", "", " ", "||", ">=1.0.0 ||",
  "|| >=1.0.0", "^1.2", ">= 1.2.3", "foo", "<2.0.0-0", ">=18446744073709551615.0.0", "~1.0.0-rc.1",
  "^1.0.0-beta.2", "1.0.0+build", ">1.0.0-alpha <1.0.0", "=>1.0.0", "<<1.0.0", "^^1.0.0",
  "^1.2.3 <1.5.0", "1.0.0 1.0.0"]

def satisfiesVersions : List String := [
  "0.0.0", "0.0.3", "0.0.4", "0.2.3", "0.2.9", "0.3.0", "1.0.0-alpha", "1.0.0-beta.2",
  "1.0.0-rc.1", "1.0.0", "1.0.0+b", "1.0.1", "1.1.0", "1.2.2", "1.2.3", "1.2.3-rc.1", "1.2.4",
  "1.3.0", "1.4.9", "1.5.0", "1.9.9", "2.0.0-alpha", "2.0.0", "2.5.0", "3.0.0",
  "18446744073709551615.0.0", s!"{big}.0.0"]

def ord : Ordering → Json
  | .lt => .str "lt" | .eq => .str "eq" | .gt => .str "gt"

def main : IO Unit := do
  let parses := parseInputs.map fun s =>
    Json.mkObj [("input", .str s), ("result", match Version.parse s with
      | some v => versionJson v | none => .null)]
  -- `Spec.parsePrint` (stated, not proved), checked on every input
  for s in parseInputs do
    if let some v := Version.parse s then
      if v.toString != s then throw (IO.userError s!"{s} prints as {v.toString}")
  let vs := compareInputs.filterMap Version.parse
  if vs.length != compareInputs.length then throw (IO.userError "a compare input does not parse")
  let compares := compareInputs.flatMap fun a => compareInputs.map fun b =>
    Json.mkObj [("a", .str a), ("b", .str b),
      ("result", ord ((Version.parse a).get!.compare (Version.parse b).get!))]
  let rangeJson := ranges.map fun r =>
    Json.mkObj [("range", .str r), ("valid", .bool (Range.parse r).isSome)]
  let sats := ranges.flatMap fun r => satisfiesVersions.map fun v =>
    Json.mkObj [("range", .str r), ("version", .str v), ("result", .bool (satisfies r (Version.parse v).get!))]
  IO.println (Json.mkObj [("parse", .arr parses.toArray), ("compare", .arr compares.toArray),
    ("ranges", .arr rangeJson.toArray), ("satisfies", .arr sats.toArray)]).pretty
