import tests.printer.Rust
import tests.fixtures.small.MutateRust
import tests.fixtures.small.Ops
import tests.fixtures.small.Fixtures.Lists
import tests.fixtures.small.Fixtures.Unions
import tests.fixtures.small.Fixtures.CallbacksOrder
import tests.fixtures.small.Samples.Raft
import tests.fixtures.small.Samples.RaftKit
import tests.fixtures.small.Samples.ORSet
import Examples.Cart
import Examples.Money
import Examples.Semver
import Examples.Validators
import Examples.Consent
import Examples.Paxos
/-!
# The functions that the proofs are about, against `syn`

The proofs are about a smaller tree than the one that is written (`Read.Fn`; `Read.Fn.ast` makes the other). Here the JSON is the smaller
one's own, so a mistake on the way from it to the text is found: for each function of the samples, and for what it is with one
thing changed (MutateRust.lean), some of each. `tests/printer/rust.sh bodies` has it write its lines; as a module it only compiles.
-/
open Lean Meta Elab Command Leanto.Frontend Leanto.Backend.Rust Leanto.Backend.Rust.Read PrinterTest PrinterTest.Rust

namespace PrinterTest.RustBodies

def name (p : List String) : Json := strs (p.flatMap (·.splitOn "::"))
def pat : Pat → Json
  | .wild => ja ["_"]
  | .path p =>
    let w : List String := p.flatMap (·.splitOn "::")
    if w.length == 1 then ja ["bind", false, w.headD ""] else ja ["path", strs w]
  | .struct p fs more => ja ["pstruct", name p, ja (fs.map fun (f, x) => ja [f, ja ["bind", false, x]]), more]
  | .tuple p x => ja ["con", name p, ja [match x with | some x => ja ["bind", false, x] | none => ja ["_"]]]
mutual
partial def exprOf : RE → Json
  | .path p => ja ["path", name p]
  | .int n w => ja ["int", toString n, match w with | some w => s!"u{w}" | none => ""]
  | .chr n => ja ["chr", n]
  | .str s => ja ["str", s]
  | .un "std::sync::Arc::new" e => ja ["call", ja ["path", strs ["std", "sync", "Arc", "new"]], ja [exprOf e]]
  | .un o e => ja ["un", o, exprOf e]
  | .bin o a b => ja ["bin", o, exprOf a, exprOf b]
  | .cast e t => ja ["cast", exprOf e, ja ["app", strs [t], ja []]]
  | .call f es => ja ["call", exprOf f, ja (es.map exprOf)]
  | .method e m es => ja ["method", exprOf e, m, ja [], ja (es.map exprOf)]
  | .field e f => ja ["field", exprOf e, f]
  | .index e i => ja ["index", exprOf e, exprOf i]
  | .tuple es => ja ["tup", ja (es.map exprOf)]
  | .struct p fs b => ja ["struct", name p, ja (fs.map fun (f, e) => ja [f, exprOf e]), opt exprOf b]
  | .isMatch e ps => ja ["matches", exprOf e, ja (ps.map pat)]
  | .unreachable => ja ["unreachable"]
  | .ifE q a b => ja ["if", match q with | .bin "&&" p q => ja [ja ["is", exprOf p], ja ["is", exprOf q]] | q => ja [ja ["is", exprOf q]], blockOf a, opt blockOf b]
  | .ifLet p e a b => ja ["if", ja [ja ["isP", pat p, exprOf e]], blockOf a, opt blockOf b]
  | .matchE e as => ja ["match", exprOf e, ja (as.map fun (ps, e) => ja [ja (ps.map pat), .null, exprOf e])]
  | .block b => blockOf b
  | .ret e => ja ["return", exprOf e]
  | .cont => ja ["continue"]
partial def statementOf : Read.St → Json
  | .letS x t e => ja ["let", ja ["bind", false, x], opt tj t, opt exprOf e]
  | .letElse p e b => ja ["letElse", pat p, exprOf e, blockOf b]
  | .assign x e => ja ["set", ja ["path", strs [x]], exprOf e]
  | .run e => ja ["run", exprOf e]
partial def blockOf : Read.B → Json
  | .mk ss last =>
    let (ss, last) := match last, ss.getLast? with
      | none, some (.run e) => if blockLike e then (ss.dropLast, some e) else (ss, last)
      | _, _ => (ss, last)
    ja ["block", ja (ss.map statementOf), opt exprOf last]
end
def bodyOf (f : Read.Fn) : Json := if f.loop then ja ["block", ja [ja ["loop", blockOf f.body]], .null] else blockOf f.body

/-- How many changed functions there are of one, at most. -/
def most : Nat := 150
def line (id : String) (f : Read.Fn) (changed : Bool) : IO Unit := do
  let w := odd (.block f.ast)
  let expect := if w.isEmpty then "same" else if changed then "file" else "unexpected"
  emit ([("id", Json.str id), ("kind", "block"), ("text", "\n".intercalate f.ast.lines), ("tree", bodyOf f), ("expect", expect)] ++
    if w.isEmpty then [] else [("why", Json.str (", ".intercalate w.eraseDups))])

/-- The lines of some functions, and of what they call: how many. -/
def bodies (ids : Array (TSyntax `ident)) : TermElabM Nat := withoutModifyingEnv do
  let roots ← ids.toList.mapM fun i => realizeGlobalConstNoOverloadWithInfo i.raw
  let (st, _) ← HostTwin.translateWith (roots.head! ++ `bodiesRust) roots true
  let n ← IO.mkRef 0
  discard <| moduleText st roots fun _ name _ f => do
    line s!"{name}" f.fn false
    let all := Small.rustMutants f.fn
    let step := all.length / most + 1
    let some_ := (all.zipIdx.filter (·.2 % step == 0)).map (·.1)
    for (what, g) in some_ do line s!"{name}, {what}" g true
    n.modify (· + some_.length + 1)
  if (← n.get) < 10 * ids.size then throwError "only {← n.get} functions"
  n.get

/-- What the samples have none of: `_` for what a constructor holds, a value that several have, a method of two arguments, casts to each
size of number, and a variable whose type is said. -/
def more : List Read.Fn :=
  let x := RE.path ["x"]; let y := RE.path ["y"]
  let of (e : RE) : Read.Fn := ⟨"more", ["x", "y"], false, .mk [] (some e)⟩
  [of (.isMatch x [.tuple ["Some"] none]), of (.matchE x [([.tuple ["Some"] none], y), ([.wild], x)]), of (.ifLet (.tuple ["Some"] none) x (.mk [] (some y)) (some (.mk [] (some x)))),
    of (.un arcNew x), of (.tuple [.un arcNew (.tuple [x, y]), y]), of (.method x "set" [y, .int 1 none]), of (.method (.un arcNew x) "set" [.un "&" x, y, x])] ++
    ["u8", "u16", "u32", "u64"].map (fun t => of (.cast x t)) ++
    [⟨"more", ["x", "y"], false, .mk [.letS "z" (some (.app ["Option"] [.path ["Nat"]])) (some x), .letS "w" (some (.path ["u8"])) none] (some y)⟩]

syntax bodyGroup := "(" ident+ ")"
/-- All in one command: the last line says how many there were. -/
elab "#rust_bodies " groups:bodyGroup+ : command => do
  if (← IO.getEnv "PRINTER_BODIES").isNone then return
  let mut all := more.length
  for (f, i) in more.zipIdx do line s!"more {i}" f false
  for g in groups do
    let `(bodyGroup| ($ids*)) := g | throwUnsupportedSyntax
    all := all + (← liftTermElabM (bodies ids))
  done all

#rust_bodies
  (Examples.Cart.subtotal Examples.Cart.tierPct)
  (Examples.Paxos.step Examples.Paxos.simulate Examples.Paxos.Cluster.agrees)
  (Examples.Money.parse Examples.Money.format Examples.Money.convertCents Examples.Money.splitCharge Examples.Money.percentOf)
  (Examples.Semver.Version.parse Examples.Semver.Version.toString Examples.Semver.Range.parse Examples.Semver.satisfies)
  (Examples.Validators.luhnValid Examples.Validators.ibanValid Examples.Validators.frameValid Examples.Validators.parseInt64)
  (Examples.Consent.decideConsent Examples.Consent.stepPhase Examples.Consent.start Examples.Consent.resume)
  (Small.Samples.Raft.step Small.Samples.Raft.simulate Small.Samples.Raft.Cluster.logMatching)
  (Small.Samples.RaftKit.Audit.step Small.Samples.RaftKit.audit)
  (Small.Samples.ORSet.run Small.Samples.ORSet.State.elements)
  (Small.Test.nats Small.Test.ints Small.Test.u8 Small.Test.u64 Small.Test.strs Small.Test.arrs Small.Test.stock Small.Test.text Small.Test.splits Small.Test.checked Small.Test.narrow Small.Test.depth Small.Test.notes Small.Test.lists Small.Test.slices Small.Test.bigStock)
  (Small.Fixtures.Unions.cmdSize Small.Fixtures.Unions.cmdTotal Small.Fixtures.Lists.shifted Small.Fixtures.Lists.sumOpt)
  (Small.Fixtures.CallbacksOrder.andOrder Small.Fixtures.CallbacksOrder.foldrOrder Small.Fixtures.CallbacksOrder.recList Small.Fixtures.CallbacksOrder.matchOrder)

end PrinterTest.RustBodies
