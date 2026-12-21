import Leanto.Cli.Main
import Leanto.Cli.Gen
import Leanto.Cli.ModelsCmd
import Leanto.Cli.MachinesCmd

/-! `leanto`: `gen` (Leanto/Cli/Gen.lean), the model convention
(Leanto/Cli/ModelsCmd.lean) and the other commands (Leanto/Cli/Main.lean). -/

unsafe def main (args : List String) : IO UInt32 :=
  Leanto.Cli.main Leanto.Cli.Gen.main Leanto.Cli.ModelsCmd.main Leanto.Cli.MachinesCmd.main args
