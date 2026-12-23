import Leanto.Core.Kernel
/-! Proofs that the kernel checks side by side (Kernel.addThms): each is checked, and a wrong one is refused as it is alone.
Lean keeps the name of a refused one, as an axiom: what rests on it is found out (Kernel.badAxiom). -/
open Lean Meta Elab Command Leanto.Core

/-- `a + b = c`, by working it out. -/
def sum (n : Name) (a b c : Nat) : TheoremVal :=
  let e := mkNatAdd (mkRawNatLit a) (mkRawNatLit b)
  { name := n, levelParams := [], type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) e (mkRawNatLit c), value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) e }

run_cmd liftTermElabM do
  if (← IO.getEnv "LEANTO_KERNEL") == some "skip" then throwError "run it with the kernel's check"
  let good := (List.range 30).map fun i => sum (.num `good i) i i (i + i)
  Kernel.addThms good
  for t in good do unless (← getEnv).contains t.name do throwError "{t.name} isn't there"
  -- wherever the wrong one is, and however many are at work
  for at_ in [0, 13, 29] do for width in [1, 3, 8] do
    let ts := (List.range 30).map fun i => sum (.num (.num (.num `bad at_) width) i) i i (if i == at_ then i + i + 1 else i + i)
    let said ← withoutModifyingEnv do
      try Kernel.addThms ts width; pure "nothing" catch e => e.toMessageData.toString
    unless (said.splitOn "type mismatch").length > 1 do throwError "the wrong proof {at_}: {said}"
  -- one that has the name of another is no less checked
  let said ← withoutModifyingEnv do
    try Kernel.addThms [sum `twice 1 1 2, sum `twice 1 1 3]; pure "nothing" catch e => e.toMessageData.toString
  if said == "nothing" then throwError "two of one name are accepted"
  -- the name of a refused one stays: gen asks this of each theorem that it reports
  for side in [true, false] do
    let n := if side then `left else `alone
    let wrong := sum n 1 1 3
    try (if side then Kernel.addThms [sum `right 1 1 2, wrong] else withOptions (Elab.async.set · false) <| Kernel.addThm wrong)
    catch _ => pure ()
    withOptions (Elab.async.set · false) <| Kernel.addThm { wrong with name := n ++ `user, value := mkConst n }
    unless (← Kernel.badAxiom (← IO.mkRef {}) (n ++ `user)) == some n do throwError "what rests on the refused {n} isn't found out"
