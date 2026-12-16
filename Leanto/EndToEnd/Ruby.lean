import Leanto.EndToEnd
import Leanto.EndToEnd.RubyPrims
import Leanto.Backend.RubyCheck

/-!
# Proved end to end for Ruby: the check (`rbE2eOk`)

`Correctness/EndToEnd/Ruby.lean` proves what `rbE2eOk` guarantees. The inputs:
the trees the Ruby backend printed function bodies from (`Ruby.generateLog`'s
trees: every body is printed from its tree, Leanto/Backend/RubyAst.lean, and a
body the tree cannot carry stops `gen`) and the *plain* IR program `p`
(`gen --validate` transcribes it).

A tree counts when `chkFn` accepts it against the function's *plain*
declaration, `bindsOk` proves each of its bindings the IR's (a value bound at a type as
it is or converted by `Rt.as_list`/`Rt.as_array`, proved: Correctness/Target/Ruby/Check.lean)
and `trustOk` holds of it (`rbCheckedOne`): `trustOk` checks what the Ruby semantics'
model assumes of a tree (Correctness/Target/Ruby/Sem.lean: its returns and closures only:
an implicit return only where a body ends, a lambda or block
captures no local it reassigns). A function a pass (ownership, in-place updates,
erased option boxes) changed does not check, and is reported. `f` is proved end
to end when every function a call of `f` can reach has such a tree, and every
primitive their bodies evaluate is one whose Ruby spelling is connected to its
proof (`rubyLinked`, Leanto/EndToEnd/RubyPrims.lean).
-/

namespace Leanto.EndToEnd

open Leanto.IR Leanto.Backend.Ruby.Ast
open Lean (Name)

/-- The plain program's return types and parameter types, for `bindsOk`. -/
def rbSig (p : Eval.Program) (g : Name) : Option Ty := (p.fns[g]?).map (·.ret)
def rbArgs (p : Eval.Program) (g : Name) : Option (List Ty) := (p.fns[g]?).map (·.params.map (·.2))

/-- `g`'s tree checks against its plain declaration. -/
def rbCheckedOne (p : Eval.Program) (trees : Std.HashMap Name RFn) (g : Name) : Bool :=
  match p.fns[g]?, trees[g]? with
  | some dec, some rf =>
    decide (rf.name = g) && chkFn rf dec && bindsOk (rbSig p) (rbArgs p) rf &&
      trustOk (rbSig p) (rbArgs p) rf dec
  | _, _ => false

/-- The trees the Ruby semantics runs: the checked ones. -/
def rbRP (p : Eval.Program) (trees : Std.HashMap Name RFn) : Name → Option RFn :=
  fun g => if rbCheckedOne p trees g then trees[g]? else none

/-- **Ruby, proved end to end** (links 2 to 4; link 1 is `gen --validate`'s proof):
every function a call of `f` reaches has a checked tree, and every primitive
they evaluate has its runtime link. -/
def rbE2eOk (p : Eval.Program) (trees : Std.HashMap Name RFn) (f : Name) : Bool :=
  rbCheckedOne p trees f && (reach p f).all (rbCheckedOne p trees) &&
    (primsOf p (reach p f)).all rubyLinked

/-- For `gen`: links 2 to 4 for Ruby of each function of `fns` (see `rsGaps`). -/
def rbGaps (trees : Array RFn) (plain : Eval.Program) (fns : List Name) :
    List (Name × Option (Name × String)) :=
  let tm : Std.HashMap Name RFn := trees.foldl (fun m rf => m.insert rf.name rf) {}
  fns.map fun f =>
    if rbE2eOk plain tm f then (f, none) else
    let r := reach plain f
    match r.find? (!rbCheckedOne plain tm ·) with
    | some bad =>
      let why := match plain.fns[bad]?, tm[bad]? with
        | none, _ => "not in the plain IR"
        | some _, none => "no tree (not printed by the Ruby backend)"
        | some d, some rf =>
          if !chkFn rf d then "its tree does not check against its plain IR"
          else if !bindsOk (rbSig plain) (rbArgs plain) rf then
            "a binding the check cannot prove the IR's (bindsOk: a value not known stable at its type, or a lambda's)"
          else "its tree breaks an assumption of the Ruby model (trustOk)"
      (f, some (bad, why))
    | none =>
      let op := (primsOf plain r).find? (!rubyLinked ·)
      (f, some (f, s!"primitive {(op.map (·.name)).getD "?"}: its runtime function is not linked to a proof"))

end Leanto.EndToEnd
