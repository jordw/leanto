import Leanto.EndToEnd
import Leanto.EndToEnd.PyPrims
import Leanto.Backend.PyCheck

/-!
# Proved end to end for Python: the check (`pyE2eOk`)

`Correctness/EndToEnd/Python.lean` proves what `pyE2eOk` guarantees. The
inputs: the trees the Python backend printed every body from
(`Python.generateAll`) and the *plain* IR program `p` (`gen --validate`
transcribes it).

A tree counts when `chkFn` accepts it against the function's *plain*
declaration (Leanto/Backend/PyCheck.lean), and its closures capture nothing
the function assigns, nor a loop's variable except as a default argument
(`capturesOk`: Python's closures read a variable when they run, the IR's
copy it when they are made). `f` is proved end to end when every function a
call of `f` can reach has such a tree, and every primitive their bodies
evaluate is one whose Python spelling is connected to its proof (`pyLinked`,
Leanto/EndToEnd/PyPrims.lean).
-/

namespace Leanto.EndToEnd

open Leanto.IR Leanto.Backend.Python.Ast
open Lean (Name)

/-- `g`'s tree checks against its plain declaration, and its closures are safe. -/
def pyCheckedOne (p : Eval.Program) (trees : Std.HashMap Name PFn) (g : Name) : Bool :=
  match p.fns[g]?, trees[g]? with
  | some dec, some pf => decide (pf.name = g) && chkFn (sigsOf p.fns) pf dec && capturesOk pf dec
  | _, _ => false

/-- The trees the Python semantics runs: the checked ones. -/
def pyGP (p : Eval.Program) (trees : Std.HashMap Name PFn) : Name → Option PFn :=
  fun g => if pyCheckedOne p trees g then trees[g]? else none

/-- **Python, proved end to end** (links 2 to 4; link 1 is `gen --validate`'s
proof): every function a call of `f` reaches has a checked tree, and every
primitive they evaluate has its link. -/
def pyE2eOk (p : Eval.Program) (trees : Std.HashMap Name PFn) (f : Name) : Bool :=
  pyCheckedOne p trees f && (reach p f).all (pyCheckedOne p trees) &&
    (primsOf p (reach p f)).all pyLinked

/-- For `gen`: links 2 to 4 for Python of each function of `fns` (see `goGaps`). -/
def pyGaps (trees : Array PFn) (plain : Eval.Program) (fns : List Name) :
    List (Name × Option (Name × String)) :=
  let tm : Std.HashMap Name PFn := trees.foldl (fun m pf => m.insert pf.name pf) {}
  fns.map fun f =>
    if pyE2eOk plain tm f then (f, none) else
    let r := reach plain f
    match r.find? (!pyCheckedOne plain tm ·) with
    | some bad =>
      let why := match plain.fns[bad]?, tm[bad]? with
        | none, _ => "not in the plain IR"
        | _, none => "no tree (not printed by the Python backend)"
        | some dec, some pf =>
          if !chkFn (sigsOf plain.fns) pf dec then "its tree does not check against its plain IR"
          else "a closure captures a variable the function assigns, or a loop's variable"
      (f, some (bad, why))
    | none =>
      let ops := (primsOf plain r).filter (!pyLinked ·)
      let op := ops.head?
      let rest := ops.tail.map (·.name)
      (f, some (f, s!"primitive {(op.map (·.name)).getD "?"}: its spelling is not linked to a proof" ++
        (if rest.isEmpty then "" else s!" (also unlinked: {", ".intercalate rest})")))

end Leanto.EndToEnd
