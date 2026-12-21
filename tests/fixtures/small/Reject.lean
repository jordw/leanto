import Leanto.Frontend.Translate
import Examples.Paxos
/-! The kernel refuses a proof for wrong code: `pickValue`'s code with the two results of the
ballot comparison swapped, proved by the same `prove`. -/
open Examples.Paxos Leanto.Frontend Leanto.Core Lean Meta Elab Command
enc_instance Ballot
partial def swapArms : E → E
  | .case ty c [([], a), ([], b)] => .case ty c [([], swapArms b), ([], swapArms a)]
  | .case ty c arms => .case ty (swapArms c) (arms.map fun (xs, b) => (xs, swapArms b))
  | .con ty t es => .con ty t (es.map swapArms)
  | .call f es => .call f (es.map swapArms)
  | e => e
run_cmd liftTermElabM do
  let st ← translate ``Ballot.lt
  let some fn := st.fns.back? | throwError "nothing translated"
  for (what, code) in [("right", fn.code), ("wrong", swapArms fn.code)] do
    let fn := { fn with code }
    let r ← withLocalDeclD `o (mkConst ``Oracle) fun o => do
      let c : PCtx := { o, P := mkL (mkApp2 (mkConst ``Prod [0, 0]) tStr tArm) [], fns := #[fn], thms := {} }
      try
        let pf ← instantiateMVars (← proveFn c fn)
        addDecl (.thmDecl { name := (`tests.fixtures.small.Reject).str what, levelParams := [], type := ← mkForallFVars #[o] (← statement c fn), value := ← mkLambdaFVars #[o] pf })
        pure "accepted"
      catch _ => pure "refused"
    logInfo m!"{what} code: {r}"
    unless (r == "accepted") == (what == "right") do throwError "{what} code was {r}"
