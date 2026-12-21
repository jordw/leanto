import Leanto.Cli
import Leanto.Cli.Gen
import Leanto.ModelsCmd
import Leanto.MachinesCmd

/-! `leanto`: `gen` (Leanto/Cli/Gen.lean), the model convention
(Leanto/ModelsCmd.lean) and the other commands (Leanto/Cli.lean). -/

unsafe def main (args : List String) : IO UInt32 :=
  Leanto.Cli.main Leanto.Cli.Gen.main Leanto.ModelsCmd.main Leanto.MachinesCmd.main args
