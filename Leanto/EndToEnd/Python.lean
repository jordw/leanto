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
declaration (Leanto/Backend/PyCheck.lean), its calls against the set of trees
that count (`pyOkSet`, the largest such set, as TypeScript's `tsOkSet`: a call's
result is then of its type's kind because the callee's tree was checked to
return one), and its closures capture nothing the function assigns, nor a
loop's variable except as a default argument (`capturesOk`: Python's closures
read a variable when they run, the IR's copy it when they are made). `f` is
proved end to end when every function a call of `f` can reach is in the set,
and every primitive their bodies evaluate is one whose Python spelling is
connected to its proof (`pyLinked`, Leanto/EndToEnd/PyPrims.lean).
-/

namespace Leanto.EndToEnd

open Leanto.IR Leanto.Backend.Python.Ast
open Lean (Name)

/-- The signatures of the functions of `S` (the calls a tree may make). -/
def pySig (p : Eval.Program) (S : Std.HashSet Name) : Name → Option (List Ty × Ty) :=
  fun g => if S.contains g then sigsOf p.fns g else none

/-- `g`'s tree checks against its plain declaration, its calls against `S`, and its
closures are safe. -/
def pyCheckedOne (p : Eval.Program) (trees : Std.HashMap Name PFn) (S : Std.HashSet Name) (g : Name) : Bool :=
  match p.fns[g]?, trees[g]? with
  | some dec, some pf => decide (pf.name = g) && chkFn (pySig p S) pf dec && capturesOk pf dec
  | _, _ => false

/-- The largest set of functions with trees, closed under calls, whose trees all check
(`pyCheckedOne`): from every function with a tree, remove what fails until nothing
does (at most one round per function), as `tsOkSet`. -/
def pyOkSet (p : Eval.Program) (trees : Std.HashMap Name PFn) : Std.HashSet Name := Id.run do
  let mut S : Std.HashSet Name := trees.fold (fun s g _ => s.insert g) {}
  for _ in [0:trees.size + 1] do
    let S' : Std.HashSet Name := S.fold (fun s g => if pyCheckedOne p trees S g then s.insert g else s) {}
    if S'.size == S.size then break
    S := S'
  return S

/-- The trees the Python semantics runs: those of the set. -/
def pyGP (trees : Std.HashMap Name PFn) (S : Std.HashSet Name) : Name → Option PFn :=
  fun g => if S.contains g then trees[g]? else none

/-- Every tree of the set checks (`pyCheckedOne`): what the theorem needs of the set. -/
def pyOkSetValid (p : Eval.Program) (trees : Std.HashMap Name PFn) (S : Std.HashSet Name) : Bool :=
  S.toList.all (pyCheckedOne p trees S)

/-- **Python, proved end to end** (links 2 to 4; link 1 is `gen --validate`'s
proof), given the set `S` (`pyOkSet`, whose every tree checks: `pyOkSetValid`): `f`
and every function a call of it reaches are in the set, and every primitive they
evaluate has its link. -/
def pyE2eOk (p : Eval.Program) (S : Std.HashSet Name) (f : Name) : Bool :=
  S.contains f && (reach p f).all S.contains && (primsOf p (reach p f)).all pyLinked

/-- For `gen`: links 2 to 4 for Python of each function of `fns` (see `tsGaps`). -/
def pyGaps (trees : Array PFn) (plain : Eval.Program) (fns : List Name) :
    List (Name × Option (Name × String)) :=
  let tm : Std.HashMap Name PFn := trees.foldl (fun m pf => m.insert pf.name pf) {}
  let S := pyOkSet plain tm
  let ok := pyOkSetValid plain tm S
  -- a function fails on its own (no tree, or a tree that does not check even with
  -- every call allowed), or only because it calls one that does
  let all : Std.HashSet Name := tm.fold (fun s g _ => s.insert g) {}
  let alone (g : Name) : Bool := pyCheckedOne plain tm all g
  fns.map fun f =>
    if ok && pyE2eOk plain S f then (f, none) else
    let r := reach plain f
    match r.find? (!S.contains ·) with
    | some _ =>
      let out := r.filter (!S.contains ·)
      let bad := (out.find? (!alone ·)).getD (out.headD f)
      let why := match plain.fns[bad]?, tm[bad]? with
        | none, _ => "not in the plain IR"
        | _, none => "no tree (not printed by the Python backend)"
        | some dec, some pf =>
          if !chkFn (pySig plain all) pf dec then "its tree does not check against its plain IR"
          else if !capturesOk pf dec then "a closure captures a variable the function assigns, or a loop's variable"
          else "it calls a function not proved"
      (f, some (bad, why))
    | none =>
      if !ok then (f, some (f, "a tree of the checked set does not check")) else
      let ops := (primsOf plain r).filter (!pyLinked ·)
      let op := ops.head?
      let rest := ops.tail.map (·.name)
      (f, some (f, s!"primitive {(op.map (·.name)).getD "?"}: its spelling is not linked to a proof" ++
        (if rest.isEmpty then "" else s!" (also unlinked: {", ".intercalate rest})")))

end Leanto.EndToEnd
