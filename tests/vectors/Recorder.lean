import Fixtures.Recorder

/-!
# The recorder workflows' vectors: Lean's own traces

`tests/vectors/recorder.json`, one trace per line between the array's
brackets, as `apps/refund/vectors/refund.json`: each language's test
(`tests/<lang>/recorder*_test.*`) feeds Lean's input and responses to its
generated recorder and compares the recorder's text with the raw line,
byte for byte. The strings carry every JSON escape (quote, backslash,
newline, tab, control character `U+0001`, the non-BMP `U+1F600` and the
musical symbol `U+1D11E`, and `é`); the values carry a negative and a
large `Int` and `Float`s. Nothing here is typed from a host language:
Lean writes these bytes.
-/

open Leanto Fixtures.Recorder

/-- Quote, backslash, newline, tab, control, non-BMP, non-ASCII. -/
def tricky : String := "q\"\\\n\t\u0001é𝄞😀"

/-- A second string needing escapes, for responses and state. -/
def reply : String := "a\"b\\c\nd\te\u0001f😀é"

def echoRuns : List (EchoInput × List (Option String)) := [
  ({ label := tricky, count := -42, ratio := 1.5 }, [some reply, some tricky]),
  ({ label := tricky, count := 0, ratio := -2.25 }, [none]),
  ({ label := "plain", count := 9223372036854775807, ratio := 3.25 }, [some reply, none]),
  ({ label := reply, count := -9223372036854775808, ratio := -0.5 }, [])
]

def tickRuns : List (TickInput × List Unit) := [
  ({ label := tricky, count := -7, ratio := 2.5 }, [()]),
  ({ label := reply, count := 123456789012345678, ratio := -1.25 }, [])
]

def main : IO Unit := do
  let echo := echoRuns.map fun (input, rs) =>
    echoWorkflow.trace "Fixtures.Recorder.echoWorkflow" input rs
  let tick := tickRuns.map fun (input, rs) =>
    tickWorkflow.trace "Fixtures.Recorder.tickWorkflow" input rs
  let traces := echo.map encodeJson ++ tick.map encodeJson
  IO.println ("[\n" ++ ",\n".intercalate traces ++ "\n]")
