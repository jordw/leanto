import Leanto.Frontend.HostTwin
import Leanto.Frontend.Translate
/-!
# Running Lean on an environment, and a translation with its host twins
-/
open Lean Meta

namespace Leanto.Frontend

def run1 (env : Environment) (x : MetaM α) : IO (Except String α) := do
  let ctx : Core.Context := { fileName := "<leanto>", fileMap := default, maxRecDepth := 50000, maxHeartbeats := 0,
                              -- (`withOptions` takes the depth from here)
                              options := maxRecDepth.set {} 50000 }
  let go : MetaM (Except String α) := do
    -- (too deep a recursion too, which `try` lets through)
    tryCatchRuntimeEx (return .ok (← x)) fun e => return .error (← e.toMessageData.toString)
  return (← (go.run' {}).toIO ctx { env }).1

def runCommands (env : Environment) (x : Elab.Command.CommandElabM α) : IO (Except String (Environment × α)) := do
  let opts := maxRecDepth.set {} 50000
  match ← ((x.run { fileName := "<leanto>", fileMap := default, snap? := none, cancelTk? := none }).run
      (Elab.Command.mkState env {} opts)).toIO' with
  | .error e => return .error (← e.toMessageData.toString)
  | .ok (a, st) =>
    for m in st.messages.toList do
      if m.severity == .error then return .error (← m.data.toString)
    return .ok (st.env, a)

/-- `roots` translated as gen does it, with their host twins, which are declared in the environment: the translation, and the
roots with the twins. -/
def HostTwin.translateWith (mod : Name) (roots : List Name) (forms : Bool) : MetaM (St × List Name) := do
  match ← HostTwin.make (← getEnv) mod roots run1 runCommands with
  | .error e => throwError e
  | .ok (env, fns, types) =>
    setEnv env
    let all := roots ++ fns.map (·.2)
    let st ← translateAll all forms
    let plain (n : Name) := st.plain.toList.lookup n
    return ({ st with twins := fns.filterMap (fun (f, t) => return (← plain f, ← plain t)), twinTypes := types.map (·.1) }, all)

end Leanto.Frontend
