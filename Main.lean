import Leanto.Cli
import Leanto.Small.Gen

/-! `leanto`: `gen` (Leanto/Small/Gen.lean) and the other commands (Leanto/Cli.lean). -/

unsafe def main (args : List String) : IO UInt32 :=
  Leanto.Cli.main Leanto.Small.Gen.main args
