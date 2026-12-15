import Leanto.EndToEnd
import Leanto.EndToEnd.JavaPrims
import Leanto.Backend.JavaCheck

/-!
# Proved end to end for Java: the check (`jvE2eOk`)

`Correctness/EndToEnd/Java.lean` proves what `jvE2eOk` guarantees. The inputs:
the trees the Java backend printed function bodies from (`Java.generateLog`'s
trees: every body is printed from its tree, Leanto/Backend/JavaAst.lean, and a
body the tree cannot carry stops `gen`) and the *plain* IR program `p`
(`gen --validate` transcribes it).

A tree counts when `chkFn` accepts it against the function's *plain*
declaration (`jvCheckedOne`): a function a pass (ownership, in-place updates,
erased option boxes, renamed type variables) changed does not check, and is
reported in the `passes` bucket. `f` is proved end to end when every function a
call of `f` can reach has such a tree, and every primitive their bodies
evaluate is one whose Java runtime function is connected to its proof
(`javaLinked`, Leanto/EndToEnd/JavaPrims.lean).
-/

namespace Leanto.EndToEnd

open Leanto.IR Leanto.Backend.Java.Ast
open Lean (Name)

/-- `g`'s tree checks against its plain declaration. -/
def jvCheckedOne (p : Eval.Program) (trees : Std.HashMap Name JFn) (g : Name) : Bool :=
  match p.fns[g]?, trees[g]? with
  | some dec, some jf => decide (jf.name = g) && chkFn jf dec
  | _, _ => false

/-- The trees the Java semantics runs: the checked ones. -/
def jvRP (p : Eval.Program) (trees : Std.HashMap Name JFn) : Name → Option JFn :=
  fun g => if jvCheckedOne p trees g then trees[g]? else none

/-- **Java, proved end to end** (links 2 to 4; link 1 is `gen --validate`'s proof):
every function a call of `f` reaches has a checked tree, and every primitive
they evaluate has its runtime link. -/
def jvE2eOk (p : Eval.Program) (trees : Std.HashMap Name JFn) (f : Name) : Bool :=
  jvCheckedOne p trees f && (reach p f).all (jvCheckedOne p trees) &&
    (primsOf p (reach p f)).all javaLinked

/-- For `gen`: links 2 to 4 for Java of each function of `fns` (see `rsGaps`). -/
def jvGaps (trees : Array JFn) (plain : Eval.Program) (fns : List Name) :
    List (Name × Option (Name × String)) :=
  let tm : Std.HashMap Name JFn := trees.foldl (fun m jf => m.insert jf.name jf) {}
  fns.map fun f =>
    if jvE2eOk plain tm f then (f, none) else
    let r := reach plain f
    match r.find? (!jvCheckedOne plain tm ·) with
    | some bad =>
      let why := match plain.fns[bad]?, tm[bad]? with
        | none, _ => "not in the plain IR"
        | some _, none => "no tree (not printed by the Java backend)"
        | some _, some _ => "its tree does not check against its plain IR"
      (f, some (bad, why))
    | none =>
      let op := (primsOf plain r).find? (!javaLinked ·)
      (f, some (f, s!"primitive {(op.map (·.name)).getD "?"}: its runtime function is not linked to a proof"))

end Leanto.EndToEnd
