import Leanto.Backend.TypeScript.TextProof
import tests.fixtures.small.Mutate
import tests.fixtures.small.Fixtures.CallbacksOrder
import tests.fixtures.small.Fixtures.OptionalFields
import Examples.Cart
import Examples.Money
import Examples.Paxos
import Examples.Validators
import Examples.Consent
/-!
# A TypeScript file with one word changed is not what was proved

The command `#file_mutants`, which tests/lean/FileMutantsTS*.lean use: as MutantsGo.lean, for the check that the theorems
about a whole file rest on (Leanto/Backend/TypeScript/TextProof.lean): `readFile` has to say of each changed file that
something in it isn't as the proofs say. The files are as gen writes them, with the functions that the host calls.
-/
open Lean Meta Elab Command Leanto.Core Leanto.Frontend Leanto.Backend Leanto.Backend.TypeScript

elab "#file_mutants " ids:ident+ : command => liftTermElabM <| withoutModifyingEnv do
  let roots ← ids.toList.mapM fun i => realizeGlobalConstNoOverloadWithInfo i.raw
  let (st, _) ← HostTwin.translateWith (roots.head! ++ `module) roots true
  let texts ← IO.mkRef (#[] : Array String)
  let (tree, _) ← moduleText st roots "./rt.ts" fun text => texts.modify (·.push text)
  let file := tree.text
  let wrong (text : String) : List String := (readFile text (cfgOf st) st roots).not
  unless (wrong file).isEmpty do throwError "not covered: {wrong file}\n{file}"
  -- (what the host calls is on a line of its own; its body starts after a line's end for `mutants`)
  let calls := (file.splitOn "\n").filter fun l => (l.splitOn "Host(").length > 1 && (l.splitOn "{ return ").length > 1
  let found := readFile file (cfgOf st) st roots
  let R := reserved found.file
  -- Whether `text`, as the file's function that was `was`, is refused. Its own function decides most; what that lets
  -- through, and one in `few`, is put to the check of the whole file.
  let few := 50
  let refuses (k : Nat) (was text : String) : Bool :=
    let whole (_ : Unit) := !(wrong (file.replace was text)).isEmpty
    if k % few == 0 then whole () else
      let alone := match readFunctions was, readFunctions text with
        | ([g], []), ([g'], []) =>
          let F := File.mk (found.own.map fun f => if f.name == g.name then g' else f) found.file.exports []
          match st.fns.toList.find? (fun f => found.names.lookup f.name == some g.name) with
          | some f => !fnWritten (cfgOf st) found.names [] F R (f.name, f.params, f.code)
          | none => false
        | _, _ => false
      alone || whole ()
  let mut refused := 0
  let mut kept := #[]
  for (text, start) in (← texts.get).toList.map (fun t => (t, t)) ++ calls.map (fun l => (l, l.replace "{ return " "{\n return ")) do
    unless (file.splitOn text).length == 2 do throwError "not in the file once:\n{text}"
    for (_, what, m) in mutants "typescript" (pieces #[] start.toList) do
      if !refuses (refused + kept.size) text (String.join m.toList) then kept := kept.push s!"{what}: {(text.splitOn "(").head!}"
      else refused := refused + 1
  -- a function left out, one written twice, and one that nobody asked for
  for text in (← texts.get).toList ++ calls do
    if (wrong (file.replace text "")).isEmpty then kept := kept.push s!"left out: {text}"
  if (wrong (file ++ "\nfunction extra(x: bigint): bigint {\n  return x;\n}\n")).isEmpty then kept := kept.push "extra"
  if refused < 10 * ids.size then throwError "only {refused} refused"
  logInfo ("\n".intercalate ("accepted:" :: kept.toList))
