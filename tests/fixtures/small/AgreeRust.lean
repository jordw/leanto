import Leanto.Backend.Rust.RustPrint
import Leanto.Backend.Rust.RustAgree
import tests.fixtures.small.Ops
import tests.fixtures.small.Samples.Raft
import Examples.Money
import Examples.Semver
import Examples.Consent
import Examples.Paxos
/-!
# What a file's tree may differ in

RustAgree.lean's check, run on the samples: each function agrees with itself without its references and copies, and with
nothing else that is changed in it.
-/
open Lean Meta Elab Command Term Leanto.Frontend Leanto.Backend.Rust Read

/-- `e` without references and copies; the `k`th other thing that can be changed is, if there is one. -/
abbrev Edit := StateM Nat
def edit {α} (a b : α) : Edit α := modifyGet fun k => (if k == 1 then b else a, k - 1)
mutual
partial def bare : RE → Edit RE
  | .un o e => do if o == "&" || o == "*" || o == arcNew then bare e else edit (.un o (← bare e)) (← bare e)
  | .method e m [] => do if Model.kept m then bare e else edit (.method (← bare e) m []) (← bare e)
  | .method e m es => return .method (← bare e) (← edit m "head") (← es.mapM bare)
  | .path p => edit (.path p) (.path ("other" :: p))
  | .int n w => edit (.int n w) (.int (n + 1) w)
  | .str s => edit (.str s) (.str (s ++ " "))
  | .chr n => edit (.chr n) (.chr (n + 1))
  | .bin o a b => do let a ← bare a; let b ← bare b; edit (.bin o a b) (.bin (if o == "+" then "*" else "+") a b)
  | .cast e t => return .cast (← bare e) (← edit t "u7")
  | .call f es => return .call (← bare f) (← es.mapM bare)
  | .field e f => return .field (← bare e) (← edit f "other")
  | .index a i => return .index (← bare a) (← bare i)
  | .tuple es => do let es ← es.mapM bare; edit (.tuple es) (.tuple es.reverse)
  | .struct p fs b => return .struct p (← fs.mapM fun (f, e) => return (← edit f "other", ← bare e)) (← b.mapM bare)
  | .isMatch e ps => return .isMatch (← bare e) (← edit ps (.wild :: ps))
  | .ifE q a b => return .ifE (← bare q) (← bareB a) (← edit (← b.mapM bareB) (if b.isNone then some (.mk [] none) else none))
  | .ifLet p e a b => return .ifLet (← edit p .wild) (← bare e) (← bareB a) (← b.mapM bareB)
  | .matchE e as => do
    let as ← as.mapM fun (ps, e) => return (ps, ← bare e)
    return .matchE (← bare e) (← edit as as.dropLast)
  | .block b => return .block (← bareB b)
  | .ret e => do let e ← bare e; edit (.ret e) e
  | e => return e
partial def bareB : B → Edit B
  | .mk ss e => do
    let ss ← ss.mapM fun
      | .letS x ty e => return .letS (← edit x "other") ty (← e.mapM bare)
      | .letElse p e b => return .letElse p (← bare e) (← bareB b)
      | .assign x e => return .assign (← edit x "other") (← bare e)
      | .run e => return .run (← bare e)
    return .mk (← edit ss (.run .cont :: ss)) (← e.mapM bare)
end

elab "#agree_rust " ids:ident+ : command => liftTermElabM <| withoutModifyingEnv do
  let roots ← ids.toList.mapM fun i => realizeGlobalConstNoOverloadWithInfo i.raw
  let (st, _) ← Leanto.Frontend.HostTwin.translateWith (roots.head! ++ `agreeRust) roots true
  let n ← IO.mkRef 0
  discard <| moduleText st roots fun _ name _ text => do
    let f ← Lean.ofExcept (readFn text)
    unless Model.agreesB ((bareB f.body).run 0).1 f.body do throwError "{name} doesn't agree with itself"
    -- (0 changes nothing, and counts from there)
    for k in List.range 400 do
      let (b, left) := (bareB f.body).run (k + 1)
      if left > 0 then break
      -- (a pair of two equal things, the other way round)
      if b.lines == ((bareB f.body).run 0).1.lines then continue
      if Model.agreesB b f.body then throwError "{name}: change {k} agrees\n{"\n".intercalate b.lines}"
      n.modify (· + 1)
  if (← n.get) < 20 then throwError "only {← n.get} changes"

#agree_rust Examples.Money.parse Examples.Money.format Examples.Money.convertCents Examples.Money.splitCharge
#agree_rust Examples.Semver.Version.parse Examples.Semver.Range.parse Examples.Semver.satisfies
#agree_rust Examples.Consent.decideConsent Examples.Consent.stepPhase Examples.Consent.start Examples.Consent.resume
#agree_rust Examples.Paxos.step Examples.Paxos.simulate Examples.Paxos.Cluster.agrees
#agree_rust Small.Samples.Raft.step Small.Samples.Raft.simulate Small.Samples.Raft.Cluster.logMatching
#agree_rust Small.Test.u8 Small.Test.u64 Small.Test.strs Small.Test.arrs Small.Test.text Small.Test.lists
