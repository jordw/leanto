import Leanto.Cli.Certificate
/-! What the checkers that aren't Lean's kernel are given, and what they refuse (Leanto/Cli/Certificate.lean): run by
tests/genout/certificate.sh. -/
open Lean Leanto.Cli

/-- A proof that is none, let through by leaving out the kernel's check. -/
def unchecked (env : Environment) (n : Name) (type value : Expr) : IO Environment :=
  IO.ofExcept <| (env.addDeclCore 0 1000 (.thmDecl { name := n, levelParams := [], type, value }) none (doCheck := false)).mapError fun _ => "not added"

def main : List String → IO Unit
  | ["sha256", f] => do IO.println (Certificate.sha256 (← IO.FS.readBinFile f))
  | [dir] => do
    let sysroot ← findSysroot
    initSearchPath sysroot
    let env ← importModules #[{ module := `Init }] {} (trustLevel := 0)
    let path ← searchPathRef.get
    let yes := mkConst ``True; let no := mkConst ``False; let proof := mkConst ``True.intro
    let check (what : String) (env : Environment) (want : List Name) (says : Option String) : IO Unit := do
      let d : System.FilePath := (dir : System.FilePath) / what
      Certificate.saveProofs env d
      let got ← Certificate.independent sysroot path d want
      let ok := match says, got with | none, none => true | some s, some g => (g.splitOn s).length > 1 | _, _ => false
      unless ok do throw <| .userError s!"{what}: {got.getD "accepted"}"
      IO.println s!"{what}: {if got.isSome then "refused" else "accepted"}"
    let good ← unchecked env `good yes proof
    check "a proof" good [`good] none
    check "no theorem at all" good [] "no theorems"
    check "a theorem that isn't there" good [`good, `missing] "leanexport failed"
    let bad ← unchecked good `bad no proof
    check "a proof of False" bad [`good, `bad] "con-ron doesn't accept"
    -- (nanoda by itself: con-ron is asked first)
    let bin := sysroot / "bin" / "nanoda_bin"
    let o ← IO.Process.output { cwd := some ((dir : System.FilePath) / "a proof of False"), cmd := bin.toString, args := #["nanoda.json"] }
    if o.exitCode == 0 then throw <| .userError "nanoda accepts a proof of False"
    let ax ← IO.ofExcept <| (good.addDeclCore 0 1000 (.axiomDecl { name := `more, levelParams := [], type := no, isUnsafe := false }) none).mapError fun _ => "not added"
    let ax ← unchecked ax `byAxiom no (mkConst `more)
    check "a proof by another axiom" ax [`byAxiom] "the axiom more"
  | _ => throw <| .userError "usage: Independent.lean <dir> | sha256 <file>"
