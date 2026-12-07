import Leanto.MetaLower.Expr
import Leanto.Machine
import Leanto.Lower.Inline

/-!
# MetaLower: queue driver, `Machine` pass and module assembly
-/

namespace Leanto.MetaLower

open Lean Meta
open Leanto.IR (Ty Stmt FnDecl TypeDecl)

partial def moduleOf (env : Environment) (n : Name) : Name :=
  match n with
  | .str p s =>
    if (s == "loop" || s == "rec") && (env.find? n).isNone then moduleOf env p else byName
  | _ => byName
where
  byName : Name :=
    match env.getModuleIdxFor? n with
    | some idx => env.header.moduleNames[idx.toNat]!
    | none =>
      match n with
      | .str p _ => if !p.isAnonymous && (env.getModuleIdxFor? p).isSome then moduleOf env p else env.mainModule
      | _ => env.mainModule

def libraryModule (env : Environment) (n : Name) : Name :=
  let m := moduleOf env n
  if [`Init, `Std, `Lean, `Leanto].contains m.getRoot then `Lean else m

def errorText (e : Exception) : CoreM String := do
  return (← e.toMessageData.format).pretty 100000

def viaChain (env : Environment) (usedBy : NameMap Name) (start : Name) : List Name := Id.run do
  let mut out : List Name := []
  let mut cur := start
  let mut seen : NameSet := {}
  while !seen.contains cur do
    seen := seen.insert cur
    match usedBy.find? cur with
    | some p =>
      out := out ++ [p]
      if isUserModule env p then break
      cur := p
    | none => break
  return out

def drainQueue (start : Nat) (exported : Name → Bool) : M Unit := do
  let mut i := start
  while i < (← get).fnQueue.size do
    let n := (← get).fnQueue[i]!
    i := i + 1
    if (← get).skip n then continue
    try
      let f ← lowerFn n (exported n)
      modify fun s => { s with fns := s.fns.push f }
    catch e =>
      let env ← getEnv
      let via := viaChain env (← get).usedBy n
      let loc ← sourceLoc? (via.getLast?.getD n)
      let msg ← errorText e
      modify fun s => { s with errors := s.errors.push { decl := n, msg, loc, via } }

def lowerRoots (roots : Array Name) (exported : Name → Bool) : M Unit := do
  let env ← getEnv
  let start := (← get).fnQueue.size
  for n in roots do
    match env.find? n with
    | some (.inductInfo _) =>
      try let _ ← ensureType n
      catch e =>
        let msg ← errorText e
        let loc ← sourceLoc? n
        modify fun s => { s with errors := s.errors.push { decl := n, msg, loc } }
    | some (.defnInfo _) | some (.opaqueInfo _) => queueFn n
    | _ => pure ()
  drainQueue start exported

def machinePass : M Unit := pure ()

end Leanto.MetaLower
