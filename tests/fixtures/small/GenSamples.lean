import Leanto.Cli.Gen
import Examples.Money
import Examples.Validators
/-!
# `leanto gen` proves the files of whole modules

With all that a module exports, host twins included, for each language whose file's text is proved.
-/
open Lean Meta Elab Command Leanto.Cli.Gen Leanto.Frontend

namespace Small.GenSamples

elab "#gen " t:ident m:ident : command => do
  let some t := [go, rust, py, rb, java].find? (·.code == t.getId.toString) | throwError "no such language"
  let env ← getEnv
  let mod := m.getId
  let roots ← rootsOf env mod
  let (twEnv, twinOf, twinTypes) ← match ← HostTwin.make env mod roots run1 runCommands with
    | .ok r => pure r
    | .error e => throwError "{e}"
  setEnv twEnv
  liftTermElabM do
    let [{ files, pub, .. }] ← build [t] { deps := ← computeDeps mod roots } mod roots (twinOf := twinOf) (twinTypes := twinTypes) | throwError "expected one language"
    unless !files.isEmpty && pub.length == roots.length do throwError "{roots.length} functions, but {pub.length} are exported"
  setEnv env

#gen go Examples.Money
#gen go Examples.Validators
#gen java Examples.Money
#gen java Examples.Validators
#gen py Examples.Money
#gen py Examples.Validators
#gen rb Examples.Money
#gen rb Examples.Validators
#gen rs Examples.Money
#gen rs Examples.Validators

end Small.GenSamples
