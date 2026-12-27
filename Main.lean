import Leanto.Cli.Main
import Leanto.Cli.Gen
import Leanto.Cli.ModelsCmd
import Leanto.Cli.MachinesCmd
import Leanto.Cli.Translate
import Leanto.Cli.EvalBatch
import Leanto.Build

/-! `leanto`: `gen` (Leanto/Cli/Gen.lean), the model convention
(Leanto/Cli/ModelsCmd.lean) and the other commands (Leanto/Cli/Main.lean). -/

unsafe def main (args : List String) : IO UInt32 := do
  Leanto.Host.builtFrom.set Leanto.Build.modules
  Leanto.Cli.main Leanto.Cli.Gen.main Leanto.Cli.ModelsCmd.main Leanto.Cli.MachinesCmd.main rules args
where
  rules : List String → IO UInt32
    | "eval" :: rest => Leanto.Cli.EvalBatch.main rest
    | args => Leanto.Cli.Translate.main args
