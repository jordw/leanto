import Leanto.Backend.TypeScript.TextProof
import tests.fixtures.small.MutateTree
import tests.fixtures.small.Fixtures.CallbacksOrder
import tests.fixtures.small.Fixtures.OptionalFields
import Examples.Cart
import Examples.Money
import Examples.Paxos
import Examples.Validators
import Examples.Consent
/-!
# A TypeScript file with one thing changed is not what was proved

The command `#file_mutants`, which tests/lean/FileMutantsTS*.lean use: as MutantsGo.lean, for the check that the theorems
about a whole file rest on (Leanto/Backend/TypeScript/TextProof.lean): `examine` has to say of each changed file that
something in it isn't as the proofs say. The files are the trees that gen writes, with the functions that the host calls.
-/
open Lean Meta Elab Command Leanto.Core Leanto.Frontend Leanto.Backend Leanto.Backend.TypeScript
open Leanto.Backend.Check.Read (Fun mapS mapX)

elab "#file_mutants " ids:ident+ : command => liftTermElabM <| withoutModifyingEnv do
  let roots ← ids.toList.mapM fun i => realizeGlobalConstNoOverloadWithInfo i.raw
  let (st, _) ← HostTwin.translateWith (roots.head! ++ `module) roots true
  let (file, _) ← moduleText st roots "./rt.ts"
  let found := examine file (cfgOf st) st roots
  unless found.not.isEmpty do throwError "not covered: {found.not}\n{file.text}"
  let wrong (items : List Item) : Bool := !(examine { file with items } (cfgOf st) st roots).not.isEmpty
  let R := reserved found.file
  let own := file.functions
  let hosts := roots.filterMap fun r => st.plain.toList.lookup r
  -- What no theorem is about: the message of a refusal, and the marks by which `rt.asked` knows what `rt.made` was given (marks.ts). To the
  -- model `made` gives its first argument and `asked` asks; what is refused, and that marks are right, is for the tests that run it.
  let quiet : Fun → Fun := fun f => { f with body := f.body.map (mapS (mapX fun
    | .call (.mem (.id "rt") "refused") [.str _, .str _, x] => .call (.mem (.id "rt") "refused") [.str "", .str "", x]
    | .call (.mem (.id "rt") "asked") [.str _, x, g] => .call (.mem (.id "rt") "asked") [.str "", x, g]
    | .call (.mem (.id "rt") "made") (c :: _) => .call (.mem (.id "rt") "made") [c]
    | e => e)) }
  let mut refused := 0
  let mut kept := #[]
  for (item, k) in file.items.zipIdx do
    let .func d e gs g ps r := item | continue
    for (what, m) in Small.Fun.mutants g do
      -- Its own function decides most; what that lets through, and one in 50, is put to the check of the whole file.
      let m' : Fun := { m with body := m.body.map (mapS erase) }
      -- (to an engine it is the same function: another type, or one left out)
      if own.any (fun f => f.name == g.name && f.params == m'.params && Check.Read.oneSs (quiet f).body (quiet m').body) then continue
      let alone := match st.fns.toList.find? fun f => found.names.lookup f.name == some g.name with
        | some f => !fnWritten (cfgOf st) found.names [] (File.mk (found.own.map fun f => if f.name == g.name then m' else f) found.file.exports []) R (f.name, f.params, f.code)
        | none => false
      if (alone && (refused + kept.size) % 50 != 0) || wrong (file.items.set k (.func d e gs m ps r)) then refused := refused + 1
      else kept := kept.push s!"{g.name}: {what}"
    -- left out, written twice, by another name, and exported or not
    for (what, items) in [("left out", file.items.eraseIdx k), ("twice", item :: file.items), ("renamed", file.items.set k (.func d e gs { g with name := g.name ++ "_x" } ps r)),
        ("not exported", file.items.set k (.func d false gs g ps r))] do
      -- (that what others call is exported is checked with their files: ImportsTS.lean)
      if what == "not exported" && !hosts.contains g.name then continue
      if wrong items then refused := refused + 1 else kept := kept.push s!"{g.name}: {what}"
  if !wrong (file.items ++ [.func [] false [] ⟨"extra", [("x", "")], [.ret (.id "x")]⟩ [.simple "bigint"] (.simple "bigint")]) then kept := kept.push "extra"
  if refused < 10 * ids.size then throwError "only {refused} refused"
  logInfo ("\n".intercalate ("accepted:" :: kept.toList))
