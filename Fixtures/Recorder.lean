import Leanto

/-!
# Workflow trace recorders: escapes, `Int`/`Float`, nullable responses

Two workflows whose traces (`Leanto.Workflow.Trace`, written by Lean in
`tests/vectors/Recorder.lean`) exercise what a recorder must write byte for
byte: strings needing JSON escapes (quote, backslash, newline, tab, a
control character, a non-BMP character and a non-ASCII letter), an `Int`
and a `Float` (canonical encodings: decimal digits and `0x` bits), and
responses whose codec can be `null` -- `Option String` for `echoWorkflow`
and `Unit` for `tickWorkflow` -- so the trace boxes them as `{"some": …}`.

Each language's generated recorder is run against these traces in
`tests/<lang>/recorder*_test.*`, comparing its text with Lean's raw line.
-/

namespace Fixtures.Recorder

open Leanto

/-- Input carrying every value kind the trace must reproduce. -/
@[leanto] structure EchoInput where
  label : String
  count : Int
  ratio : Float
  deriving Repr, BEq, Inhabited, EncodeJson, DecodeJson

/-- The host is asked to say `text` with `count` and `ratio` attached. -/
@[leanto] inductive EchoRequest where
  | say (text : String) (count : Int) (ratio : Float)
  deriving Repr, BEq, Inhabited, EncodeJson, DecodeJson

/-- The text echoed, with the input's `count` and `ratio`. -/
@[leanto] inductive EchoOutcome where
  | echoed (text : String) (count : Int) (ratio : Float)
  deriving Repr, BEq, Inhabited, EncodeJson, DecodeJson

/-- `stage` 0: waiting for the first answer; 1: for the second. -/
@[leanto] structure EchoState where
  input : EchoInput
  stage : Nat
  last : String
  deriving Repr, BEq, Inhabited, EncodeJson, DecodeJson

@[leanto] def echoStart (input : EchoInput) : Step EchoState EchoRequest EchoOutcome :=
  .await { input, stage := 0, last := "" } (.say input.label input.count input.ratio)

@[leanto] def echoResume (s : EchoState) (r : Option String) : Step EchoState EchoRequest EchoOutcome :=
  if s.stage == 0 then
    match r with
    | some text => .await { s with stage := 1, last := text } (.say text s.input.count s.input.ratio)
    | none => .done (.echoed s.input.label s.input.count s.input.ratio)
  else
    match r with
    | some text => .done (.echoed text s.input.count s.input.ratio)
    | none => .done (.echoed s.last s.input.count s.input.ratio)

/-- An `Option String` response workflow: a `some` response is boxed in the
trace as `{"some": <text>}`, a `none` as `{"some": null}`. -/
@[leanto] def echoWorkflow : Workflow EchoInput EchoState EchoRequest (Option String) EchoOutcome :=
  { start := echoStart, resume := echoResume }

/-- Input for the `Unit`-response workflow. -/
@[leanto] structure TickInput where
  label : String
  count : Int
  ratio : Float
  deriving Repr, BEq, Inhabited, EncodeJson, DecodeJson

/-- One tick, carrying the label, count and ratio. -/
@[leanto] inductive TickRequest where
  | tick (text : String) (count : Int) (ratio : Float)
  deriving Repr, BEq, Inhabited, EncodeJson, DecodeJson

/-- The label ticked. -/
@[leanto] structure TickState where
  input : TickInput
  deriving Repr, BEq, Inhabited, EncodeJson, DecodeJson

@[leanto] def tickStart (input : TickInput) : Step TickState TickRequest String :=
  .await { input } (.tick input.label input.count input.ratio)

@[leanto] def tickResume (s : TickState) (_r : Unit) : Step TickState TickRequest String :=
  .done s.input.label

/-- A `Unit` response workflow: its only response is boxed in the trace as
`{"some": null}`. -/
@[leanto] def tickWorkflow : Workflow TickInput TickState TickRequest Unit String :=
  { start := tickStart, resume := tickResume }

end Fixtures.Recorder
