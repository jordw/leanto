import Leanto.EndToEnd
import Leanto.EndToEnd.GoPrims
import Leanto.Backend.GoCheck

/-!
# Proved end to end for Go: the check (`goE2eOk`)

`Correctness/EndToEnd/Go.lean` proves what `goE2eOk` guarantees. The inputs:
the trees the Go backend printed every body from (`Go.generateAll`) and the
*plain* IR program `p` (`gen --validate` transcribes it).

A tree counts when `chkFn` accepts it against the function's *plain*
declaration, and no function literal in that declaration captures a variable
the function assigns (`capturesOk`: Go's closures share what they capture, the
IR's copy it). `f` is proved end to end when every function a call of `f` can
reach has such a tree, and every primitive their bodies evaluate is one whose
Go runtime function is connected to its proof (`goLinked`,
Leanto/EndToEnd/GoPrims.lean).
-/

namespace Leanto.EndToEnd

open Leanto.IR Leanto.Backend.Go.Ast
open Lean (Name)

/-- `g`'s tree checks against its plain declaration, whose closures capture
no assigned variable. -/
def goCheckedOne (p : Eval.Program) (trees : Std.HashMap Name GFn) (g : Name) : Bool :=
  match p.fns[g]?, trees[g]? with
  | some dec, some gf => decide (gf.name = g) && chkFn gf dec && capturesOk dec
  | _, _ => false

/-- The trees the Go semantics runs: the checked ones. -/
def goGP (p : Eval.Program) (trees : Std.HashMap Name GFn) : Name → Option GFn :=
  fun g => if goCheckedOne p trees g then trees[g]? else none

/-- **Go, proved end to end** (links 2 to 4; link 1 is `gen --validate`'s proof):
every function a call of `f` reaches has a checked tree, and every primitive
they evaluate has its runtime link. -/
def goE2eOk (p : Eval.Program) (trees : Std.HashMap Name GFn) (f : Name) : Bool :=
  goCheckedOne p trees f && (reach p f).all (goCheckedOne p trees) &&
    (primsOf p (reach p f)).all goLinked

/-- For `gen`: links 2 to 4 for Go of each function of `fns` (see `tsGaps`). -/
def goGaps (trees : Array GFn) (plain : Eval.Program) (fns : List Name) :
    List (Name × Option (Name × String)) :=
  let tm : Std.HashMap Name GFn := trees.foldl (fun m gf => m.insert gf.name gf) {}
  fns.map fun f =>
    if goE2eOk plain tm f then (f, none) else
    let r := reach plain f
    match r.find? (!goCheckedOne plain tm ·) with
    | some bad =>
      let why := match plain.fns[bad]?, tm[bad]? with
        | none, _ => "not in the plain IR"
        | _, none => "no tree (not printed by the Go backend)"
        | some dec, some gf =>
          if !chkFn gf dec then "its tree does not check against its plain IR"
          else "a function literal captures a variable the function assigns"
      (f, some (bad, why))
    | none =>
      let ops := (primsOf plain r).filter (!goLinked ·)
      let op := ops.head?
      let rest := ops.tail.map (·.name)
      -- the first one names the verdict (the bucket); every other one follows,
      -- so a coverage count can say which links would unblock a function
      (f, some (f, s!"primitive {(op.map (·.name)).getD "?"}: its runtime function is not linked to a proof" ++
        (if rest.isEmpty then "" else s!" (also unlinked: {", ".intercalate rest})")))

end Leanto.EndToEnd
