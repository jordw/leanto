import Leanto.Attr
import Leanto.MetaLower.Driver

/-!
# Option A Frontend: public `Meta`/`Expr` → Core IR

Drop-in replacement candidate for `Leanto.Lower` (`--frontend meta` /
`LEANTO_FRONTEND=meta`), using zero `Lean.Compiler.LCNF` internals.
-/

namespace Leanto.MetaLower

open Lean Meta
open Leanto.Lower (reachableFns inlineSmallLib inlineEnumEq)

def lowerAll (_traits : Bool := false) : CoreM (Array IR.Module × Array LowerError) := MetaM.run' do
  let env ← getEnv
  let tagged := Leanto.exportedDecls env
  let go : M Unit := do
    lowerRoots tagged tagged.contains
    machinePass
  let (_, s) ← go.run {}
  let pubRoots := tagged.filter (Leanto.isPublic env)
  let s := { s with fns := inlineSmallLib (libraryModule env · == `Lean) s.fns }
  let closeTypes (s : State) (start : List Name) : NameSet := Id.run do
    let mut seen : NameSet := {}
    let mut todo := start
    while !todo.isEmpty do
      let n := todo.head!
      todo := todo.tail!
      if seen.contains n then continue
      if let some t := s.types[n]? then
        seen := seen.insert n
        todo := t.decl.fieldTys.flatMap IR.Ty.names ++ todo
    return seen
  let s := { s with fns := reachableFns pubRoots.contains s.fns }
  let keptTypes := closeTypes s (pubRoots.toList ++ s.fns.toList.flatMap IR.FnDecl.names)
  let publicFns : NameSet := s.fns.foldl (init := {}) fun acc f =>
    if pubRoots.contains f.name then acc.insert f.name else acc
  let publicTypes := closeTypes s (pubRoots.toList ++
    (s.fns.filter (publicFns.contains ·.name)).toList.flatMap IR.FnDecl.sigNames)
  let lib := libraryModule env
  let modIdx (n : Name) : Nat := (env.getModuleIdxFor? n).map (·.toNat) |>.getD 0
  let line (n : Name) : CoreM Nat := do
    let n := match n with
      | .str p s => if (s == "loop" || s == "rec") && (env.find? n).isNone then p else n
      | n => n
    return (← findDeclarationRanges? n).map (·.range.pos.line) |>.getD 0
  let key (n : Name) : CoreM (Nat × Nat) := do
    return (if lib n == `Lean then modIdx n else 0, ← line n)
  let before (a b : (Nat × Nat) × Name) : Bool :=
    a.1.1 < b.1.1 || (a.1.1 == b.1.1 && (a.1.2 < b.1.2 || (a.1.2 == b.1.2 && Name.lt a.2 b.2)))
  let types ← (s.typeOrder.filter keptTypes.contains).mapM fun n => return (← key n, n)
  let types := types.qsort before |>.filterMap fun (_, n) => s.types[n]?.map (·.decl)
  let fns ← s.fns.mapM fun f => return ((← key f.name, f.name), f)
  let fns := fns.qsort (fun a b => before a.1 b.1) |>.map (·.2)
  let s := { s with fns }
  let modOf (n : Name) : Name := lib n
  let mods := (types.map (modOf ·.name) ++ s.fns.map (modOf ·.name)).toList.eraseDups
  let mods := mods.toArray.qsort Name.lt
  let hidden (n : Name) : Bool := !publicFns.contains n && !publicTypes.contains n
  let mut users : Std.HashMap Name (List Name) := {}
  for (m, refs) in (types.map fun d => (modOf d.name, d.fieldTys.flatMap IR.Ty.names)) ++
      (s.fns.map fun f => (modOf f.name, f.names)) do
    for r in refs.eraseDups do
      if hidden r && modOf r != m && (keptTypes.contains r || publicFns.contains r || s.fns.any (·.name == r)) then
        let us := users.getD r []
        if !us.contains m then users := users.insert r (us ++ [m])
  let modules := mods.map fun m =>
    let mtypes := (types.filter (modOf ·.name == m)).toList
    let mfns := (s.fns.filter (modOf ·.name == m)).toList
    let names := mtypes.map (·.name) ++ mfns.map (·.name)
    let hid := names.filter hidden
    { name := m, types := mtypes, fns := mfns, hidden := hid,
      shared := hid.filterMap fun n => (users[n]?).map (n, ·),
      classes := mtypes.filterMap fun d => if isClass env d.name then some d.name else none,
      invariants := (mtypes.filter (!hidden ·.name)).flatMap fun d => (s.types[d.name]?.map (·.invariants)).getD [] : IR.Module }
  let errors ← s.errors.mapM fun e => do
    if e.loc.isSome then return e else return { e with loc := (← sourceLoc? e.decl) }
  return (modules, errors)

end Leanto.MetaLower
