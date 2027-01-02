import Leanto.Cli.Certificate
import Leanto.Cli.Gen.Job
import Leanto.Cli.Gen.Contracts

/-! A gen's proofs, for others than Lean's kernel: `leanto verify --independent` and `leanto gen --certificate`. -/
namespace Leanto.Cli.Gen
open Lean Meta Leanto.Frontend Leanto.Core Leanto.Verification Leanto.Backend

/-- The theorems about every language's file, and the proofs that they are in. -/
def Kept.all (k : Kept) (j : Job) : Step (List Name × Environment) := do
  let some env := k.env | refuse j.mod "the proofs weren't kept"
  if k.theorems.map (·.1) != j.targets.map (·.1.code) || k.theorems.any (·.2.isEmpty) then refuse j.mod "a language has no theorem"
  return ((k.theorems.flatMap (·.2)).eraseDups, env)

/-- `leanto verify --independent`. -/
def checkIndependently (sysroot : System.FilePath) (j : Job) (k : Kept) : Step Unit := do
  progress "checking the proofs with con-ron and nanoda..."
  let (want, env) ← k.all j
  let no ← ExceptT.lift <| IO.FS.withTempDir fun d => do
    try Certificate.saveProofs env d; Certificate.independent sysroot (← searchPathRef.get) d want
    catch e => return some e.toString
  if let some no := no then refuse j.mod no
  IO.println s!"leanto verify: {j.mod}: con-ron and nanoda, which have none of the code of Lean's kernel, accept the {want.length} theorems about the files and all that they rest on"

/-- `--certificate <dir>`. `args`: the options that gen was given. -/
def writeCertificate (j : Job) (k : Kept) (dirs : Array (System.FilePath × Files)) (dir : System.FilePath) (args : List String) : Step Unit := do
  let (_, env) ← k.all j
  orRefuse j.mod (at_ := s!"cannot write the certificate to {dir}: ") do
    try
      Certificate.saveProofs env dir
      let files := j.targets.flatMap fun (t, out) => ((dirs.toList.lookup out).getD []).map fun (p, text) => (t.code, p, text)
      let trusted ← j.targets.mapM fun (t, _) => do
        -- (those that write the files, which no theorem is about, and those that the theorems are in terms of)
        let ms := (t.trusted ++ Certificate.statedIn env ((k.theorems.lookup t.code).getD [])).eraseDups
        return (t.code, ← ms.mapM fun m => do return (m, Certificate.sha256 (← IO.FS.readBinFile (← findOLean m))))
      IO.FS.writeFile (dir / "certificate.json")
        (Certificate.describe j.mod.toString Leanto.Host.version args (!(← unchecked)) trusted k.theorems files (← IO.FS.readBinFile (dir / "LeantoCert.olean")))
      return .ok ()
    catch e => return .error e.toString
  IO.println s!"leanto gen: wrote the proofs, and what they are of, to {dir}"

end Leanto.Cli.Gen
