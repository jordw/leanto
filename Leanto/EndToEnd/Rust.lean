import Leanto.EndToEnd
import Leanto.EndToEnd.RustPrims
import Leanto.Backend.Rust

/-!
# Proved end to end for Rust: the check (`rsE2eOk`)

`Correctness/EndToEnd/Rust.lean` proves what `rsE2eOk` guarantees. The inputs:
the trees the Rust backend printed functions from (`Rust.generateLog`'s
accepted trees) and the *plain* IR program `p` (`gen --validate` transcribes it).

A tree counts when `chkFn` accepts it against the function's *plain*
declaration and that declaration carries no ownership annotation (the tree
checks against the body unerased too: `rsCheckedOne`). `f` is proved end to
end when every function a call of `f` can reach has such a tree (no function
it reaches is printed by the older, unproved path), and every primitive their
bodies evaluate is one whose Rust runtime function is connected to its proof
(`rustLinked`, Leanto/EndToEnd/RustPrims.lean).
-/

namespace Leanto.EndToEnd

open Leanto.IR Leanto.Backend.Rust.Ast
open Lean (Name)

/-- `g`'s tree checks against its plain declaration (with and without the
ownership annotations erased, so there are none). -/
def rsCheckedOne (p : Eval.Program) (trees : Std.HashMap Name RFn) (g : Name) : Bool :=
  match p.fns[g]?, trees[g]? with
  | some dec, some rf => decide (rf.name = g) && chkFn rf dec && chkB rf.body dec.body
  | _, _ => false

/-- The trees the Rust semantics runs: the checked ones. -/
def rsRP (p : Eval.Program) (trees : Std.HashMap Name RFn) : Name → Option RFn :=
  fun g => if rsCheckedOne p trees g then trees[g]? else none

/-- **Rust, proved end to end** (links 2 to 4; link 1 is `gen --validate`'s proof):
every function a call of `f` reaches has a checked tree, and every primitive
they evaluate has its runtime link. -/
def rsE2eOk (p : Eval.Program) (trees : Std.HashMap Name RFn) (f : Name) : Bool :=
  rsCheckedOne p trees f && (reach p f).all (rsCheckedOne p trees) &&
    (primsOf p (reach p f)).all rustLinked

/-- For `gen`: links 2 to 4 for Rust of each function of `fns` (see `tsGaps`). -/
def rsGaps (trees : Array RFn) (log : Array String) (plain : Eval.Program) (fns : List Name) :
    List (Name × Option (Name × String)) :=
  let tm : Std.HashMap Name RFn := trees.foldl (fun m rf => m.insert rf.name rf) {}
  -- the tree builder's verdict, by function: `name<TAB>outcome<TAB>why`
  let outcome : Std.HashMap String String := log.foldl (init := {}) fun m l =>
    match l.splitOn "\t" with
    | n :: o :: _ => m.insert n o
    | _ => m
  fns.map fun f =>
    if rsE2eOk plain tm f then (f, none) else
    let r := reach plain f
    match r.find? (!rsCheckedOne plain tm ·) with
    | some bad =>
      let why := match outcome[bad.toString]?, plain.fns[bad]? with
        | _, none => "not in the plain IR"
        | some "refused", _ => "the tree builder does not take it"
        | some "rejected", _ => "the checker rejects its tree"
        | some "text", _ => "its tree prints other text than the printer's"
        | some "accepted", _ => "its tree does not check against its plain IR"
        | _, _ => "no tree (not printed by the Rust backend)"
      (f, some (bad, why))
    | none =>
      let op := (primsOf plain r).find? (!rustLinked ·)
      (f, some (f, s!"primitive {(op.map (·.name)).getD "?"}: its runtime function is not linked to a proof"))

end Leanto.EndToEnd
