import Leanto.Cli
import Leanto.Small.Gen
import Leanto.ModelsCmd

/-! `leanto`: `gen` (Leanto/Small/Gen.lean), the model convention
(Leanto/ModelsCmd.lean) and the other commands (Leanto/Cli.lean). -/

unsafe def main (args : List String) : IO UInt32 :=
  Leanto.Cli.main Leanto.Small.Gen.main Leanto.ModelsCmd.main args
