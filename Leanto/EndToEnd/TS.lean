import Leanto.EndToEnd
import Leanto.Backend.TS

/-!
# Proved end to end for TypeScript: the check (`tsE2eOk`)

`Correctness/EndToEnd/TS.lean` proves what `tsE2eOk` guarantees. The inputs:
the types the backend prints with (`ty`), the trees it printed functions from
(`trees`: the functions whose printed text is their tree's,
`Leanto.Backend.TS.treeLog`, verdict `tree`), and the *plain* IR program `p`
(`gen --validate` transcribes it).

The functions with a proof are a set `S` closed under calls: every one has a
tree that `chkFn` accepts against its plain declaration, with the calls it
makes checked against `S` itself (`tsOkSet`, the largest such set, by
removing what fails until nothing does). `f` is proved end to end when it is
in `S`, and `S` is checked (`tsE2eOk` checks it again, so the theorem needs
nothing about how `S` was found).
-/

namespace Leanto.EndToEnd

open Leanto.IR Leanto.Backend.TS.Ast Leanto.Backend.TS.Check
open Lean (Name)

/-- The kinds of a callee's parameters and result, read from its plain declaration. -/
def tsSig (p : Eval.Program) (g : Name) : Option (List Kind × Kind) :=
  (p.fns[g]?).map sigOf

/-- `g`'s tree checks against its plain declaration, its calls against `S`. -/
def tsCheckedOne (ty : Std.HashMap Name TypeDecl) (trees : Std.HashMap Name TFn)
    (p : Eval.Program) (S : List Name) (g : Name) : Bool :=
  match p.fns[g]?, trees[g]? with
  | some dec, some tf => chkFn { types := ty, ok := (S.contains ·), sig := tsSig p } tf dec
  | _, _ => false

/-- The largest set of functions with trees, closed under calls, whose trees all
check (`tsCheckedOne`): from every function with a tree, remove what fails until
nothing does (at most one round per function). -/
def tsOkSet (ty : Std.HashMap Name TypeDecl) (trees : Std.HashMap Name TFn) (p : Eval.Program) :
    List Name := Id.run do
  let mut S := trees.toList.map (·.1)
  for _ in [0:S.length + 1] do
    let S' := S.filter (tsCheckedOne ty trees p S)
    if S'.length == S.length then break
    S := S'
  return S

/-- **TypeScript, proved end to end** (links 2 to 4; link 1 is `gen --validate`'s
proof): `f` is in the set of checked trees, and every tree of that set checks
against its plain declaration, calls against the set. -/
def tsE2eOk (ty : Std.HashMap Name TypeDecl) (trees : Std.HashMap Name TFn)
    (p : Eval.Program) (f : Name) : Bool :=
  let S := tsOkSet ty trees p
  S.contains f && S.all (tsCheckedOne ty trees p S)

/-- For `gen`: links 2 to 4 for TypeScript of each function of `fns`, over the IR
the backend reads (`final`) and the plain program `plain`: `none` when they hold,
else the function at fault (`f` or one it calls) and the reason. -/
def tsGaps (final : Array Module) (plain : Eval.Program) (fns : List Name) :
    List (Name × Option (Name × String)) :=
  let log := Leanto.Backend.TS.treeLog final
  let verdict : Std.HashMap Name String := log.foldl (fun m (n, v, _, _) => m.insert n v) {}
  let trees : Std.HashMap Name TFn := log.foldl (init := {}) fun m (n, v, _, t) =>
    match v, t with
    | "tree", some tf => m.insert n tf
    | _, _ => m
  let ty : Std.HashMap Name TypeDecl := (Leanto.Backend.TS.renameTyVars final).foldl
    (fun m md => md.types.foldl (fun m t => m.insert t.name t) m) {}
  let S := tsOkSet ty trees plain
  let ok := S.all (tsCheckedOne ty trees plain S)
  -- a function fails on its own (no tree, or a tree that does not check even
  -- with every call allowed), or only because it calls one that does
  let alone (g : Name) : Bool := match plain.fns[g]?, trees[g]? with
    | some dec, some tf => chkFn { types := ty, ok := fun _ => true, sig := tsSig plain } tf dec
    | _, _ => false
  fns.map fun f =>
    if ok && S.contains f then (f, none) else
    let out := (reach plain f).filter (!S.contains ·)
    let bad := (out.find? (!alone ·)).getD f
    let why := match verdict[bad]?, plain.fns[bad]? with
      | _, none => "not in the plain IR"
      | none, _ => "no tree (not printed by the TypeScript backend)"
      | some "untranslated", _ => "the tree translator does not take it"
      | some "rejected", _ => "the checker rejects its tree"
      | some "text differs", _ => "its tree prints other text than the printer's"
      | some _, _ =>
        if !alone bad then "its tree does not check against its plain IR"
        else "it calls a function not proved"
    (f, some (bad, why))

end Leanto.EndToEnd
