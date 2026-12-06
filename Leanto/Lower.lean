import Leanto.Attr
import Leanto.Lower.PrimTable
import Leanto.Lower.Prims
import Leanto.Lower.Basic
import Leanto.Lower.Types
import Leanto.Lower.Fn
import Leanto.Lower.Const
import Leanto.Lower.Code
import Leanto.Lower.Insts
import Leanto.Lower.Inline
import Leanto.Lower.Driver

/-!
# LCNF → Core IR

Lowers the `early` LCNF of `Leanto.Lcnf` (docs/design.md §3.1, docs/findings.md) to `Leanto.IR`.
Starting from the `@[leanto]` declarations, it follows calls into other user
functions and the types they mention, so the result is closed apart from the
runtime primitives in `prims`.

Anything outside the supported subset is an error located at the declaration
that contains it (`LowerError`). All errors are collected, not just the first.

This file is the entry point, `lowerAll`; the rest is in Leanto/Lower/, all
in namespace `Leanto.Lower`, each file importing the ones before it:
* `PrimTable`: the library functions that are runtime primitives (beside
  the rest, imported by `Const`)
* `Prims`: `HashMap` checks, typed and boxed primitives, rejected types
* `Basic`: errors, the lowering state `M`, names
* `Types`: `lowerTy`, instance and `BEq` analysis, what decoders check
* `Fn`: the state of lowering one function (`FnM`), variables, `instCall?`
* `Const`: calls of constants (`lowerConst`, `applyConst`, `tablePrim`)
* `Code`: `lowerCode`, `lowerLetValue`, `lowerCases`
* `Insts`: instance arguments of typed primitives, loop indices (beside `Code`)
* `Driver`: `lowerFnAt`, `lowerFn`, the queue (`lowerRoots`), `machinePass`,
  `libraryModule`, Rust's host traits
* `Inline`: IR-to-IR passes (reachability, `enum_eq`, small library
  functions inlined); it imports only `Leanto.IR`
-/

namespace Leanto.Lower

open Lean Compiler LCNF
open Leanto.IR (Ty Stmt Arm Field Ctor TypeDecl FnDecl SourceLoc Refine Invariant)

/-- Lower every `@[leanto]` declaration of `env` and everything it uses,
grouped by the Lean module that defines it (modules sorted by name). -/
def lowerAll (traits : Bool := false) : CoreM (Array IR.Module × Array LowerError) := do
  let env ← getEnv
  let tagged := Leanto.exportedDecls env
  let go : M (List (Name × String × Option Name)) := do
    lowerRoots tagged tagged.contains
    -- (Rust) the instances host traits follow, for the user types lowered
    -- so far and any their instances add
    let mut done : NameSet := {}
    let mut impls := []
    while true do
      let todo := (← get).typeOrder.toList.filter (!done.contains ·)
      if todo.isEmpty || !traits then break
      done := todo.foldl (·.insert ·) done
      impls := impls ++ (← traitImpls todo tagged.contains)
    -- tree and mutual recursion off the host stack (Leanto/Machine.lean),
    -- over everything lowered, the instances above included
    machinePass
    return impls
  let (impls, s) ← go.run {}
  let ((), s) ← lowerChecks.run s
  -- calls of a function that is just `a == b` on an enum-like inductive (a
  -- derived `BEq`): the comparison itself, where it is used
  let eqFns : NameSet := s.fns.foldl (init := {}) fun acc f =>
    match f.params, f.body with
    | [(p, _), (q, _)], [.return_ (.prim "enum_eq" [.var p', .var q'])] =>
      if p == p' && q == q' then acc.insert f.name else acc
    | _, _ => acc
  let s := if eqFns.isEmpty then s else
    { s with fns := s.fns.map fun f => { f with body := IR.mapExprs (inlineEnumEq eqFns) f.body } }
  -- only the functions the public ones reach: `@[leanto private]` ones that
  -- nothing uses, and helpers a rewrite made unused (`ctorIdx` behind a
  -- comparison that is now `===`), are dropped
  let pubRoots := tagged.filter (Leanto.isPublic env)
  let s := { s with fns := inlineSmallLib (libraryModule env · == `Lean) s.fns }
  let allFns := s.fns
  -- and the types those functions and the public types name, with the types
  -- of their fields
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
  let keptOf (s : State) := closeTypes s (pubRoots.toList ++ s.fns.toList.flatMap IR.FnDecl.names)
  -- the instances the host traits of the types kept call (Rust) are kept too
  let kept0 := keptOf { s with fns := reachableFns pubRoots.contains s.fns }
  let impls := impls.filter (kept0.contains ·.1)
  let implFns : NameSet := impls.foldl (init := {}) fun acc (_, _, f) => match f with
    | some f => acc.insert f
    | none => acc
  let s := { s with fns := reachableFns (fun n => pubRoots.contains n || implFns.contains n) s.fns }
  let keptTypes := keptOf s
  -- what host code sees: the public declarations and the types their
  -- signatures name, with their field types
  let publicFns : NameSet := s.fns.foldl (init := {}) fun acc f =>
    if pubRoots.contains f.name then acc.insert f.name else acc
  let publicTypes := closeTypes s (pubRoots.toList ++
    (s.fns.filter (publicFns.contains ·.name)).toList.flatMap IR.FnDecl.sigNames)
  -- the functions deciding the invariants of the types that get a codec
  -- (public, not a class), for their decoders, with what they call and the
  -- types they name
  let checkFns : NameSet := publicTypes.foldl (init := {}) fun acc n =>
    if isClass env n then acc else
    ((s.types[n]?.map (·.invariants)).getD []).foldl (init := acc) fun acc i =>
      match i.check with | .ok (f, _) => acc.insert f | .error _ => acc
  let s := if checkFns.isEmpty then s else
    { s with fns := reachableFns (fun n => pubRoots.contains n || implFns.contains n || checkFns.contains n) allFns }
  let keptTypes := if checkFns.isEmpty then keptTypes else
    closeTypes s (pubRoots.toList ++ s.fns.toList.flatMap IR.FnDecl.names)
  -- source order within each module; Lean's library (`Init`, `Std`, …) is one
  -- module, `Lean`, in the order Lean imports it (dependencies first)
  let lib := libraryModule env
  let modIdx (n : Name) : Nat := (env.getModuleIdxFor? n).map (·.toNat) |>.getD 0
  let line (n : Name) : CoreM Nat := do
    -- `f.loop` and `f.rec` (Leanto/Machine.lean): after `f`
    let n := match n with
      | .str p s => if (s == "loop" || s == "rec") && (env.find? n).isNone then p else n
      | n => n
    return (← findDeclarationRanges? n).map (·.range.pos.line) |>.getD 0
  let key (n : Name) : CoreM (Nat × Nat) := do
    return (if lib n == `Lean then modIdx n else 0, ← line n)
  let before (a b : (Nat × Nat) × Name) : Bool :=
    a.1.1 < b.1.1 || (a.1.1 == b.1.1 && (a.1.2 < b.1.2 || (a.1.2 == b.1.2 && Name.lt a.2 b.2)))
  let types ← (s.typeOrder.filter keptTypes.contains).mapM fun n => return (← key n, n)
  -- ties (several declarations from one line, e.g. `deriving`) by name, so the
  -- order does not depend on what else is being generated
  let types := types.qsort before |>.filterMap fun (_, n) => s.types[n]?.map (·.decl)
  let fns ← s.fns.mapM fun f => return ((← key f.name, f.name), f)
  let fns := fns.qsort (fun a b => before a.1 b.1) |>.map (·.2)
  let s := { s with fns }
  let modOf (n : Name) : Name := lib n
  let mods := (types.map (modOf ·.name) ++ s.fns.map (modOf ·.name)).toList.eraseDups
  let mods := mods.toArray.qsort Name.lt
  let hidden (n : Name) : Bool := !publicFns.contains n && !publicTypes.contains n
  -- the hidden declarations each module uses from another one
  let mut users : Std.HashMap Name (List Name) := {}
  for (m, refs) in (types.map fun d => (modOf d.name, d.fieldTys.flatMap IR.Ty.names)) ++
      (s.fns.map fun f => (modOf f.name, f.names)) do
    for r in refs.eraseDups do
      if hidden r && modOf r != m && (keptTypes.contains r || publicFns.contains r || s.fns.any (·.name == r)) then
        let us := users.getD r []
        if !us.contains m then users := users.insert r (us ++ [m])
  -- a module that uses a hidden type sees its fields, and one that calls a
  -- hidden function its signature: those types are shared with it too
  let typeDecls : Std.HashMap Name IR.TypeDecl := types.foldl (fun acc d => acc.insert d.name d) {}
  let fnDecls : Std.HashMap Name IR.FnDecl := s.fns.foldl (fun acc f => acc.insert f.name f) {}
  let mut changed := true
  while changed do
    changed := false
    for (r, us) in users.toList do
      let inner := match typeDecls[r]?, fnDecls[r]? with
        | some d, _ => d.fieldTys.flatMap IR.Ty.names
        | none, some f => f.sigNames
        | none, none => []
      for t in inner.eraseDups do
        if hidden t && keptTypes.contains t then
          let cur := users.getD t []
          let add := us.filter fun u => u != modOf t && !cur.contains u
          if !add.isEmpty then
            users := users.insert t (cur ++ add)
            changed := true
  let modules := mods.map fun m =>
    let mtypes := (types.filter (modOf ·.name == m)).toList
    let mfns := (s.fns.filter (modOf ·.name == m)).toList
    let names := mtypes.map (·.name) ++ mfns.map (·.name)
    let hid := names.filter hidden
    { name := m, types := mtypes, fns := mfns, hidden := hid,
      shared := hid.filterMap fun n => (users[n]?).map (n, ·),
      classes := mtypes.filterMap fun d => if isClass env d.name then some d.name else none
      invariants := (mtypes.filter (!hidden ·.name)).flatMap fun d => (s.types[d.name]?.map (·.invariants)).getD []
      traitImpls := impls.filter (modOf ·.1 == m) : IR.Module }
  let errors ← s.errors.mapM fun e => do
    if e.loc.isSome then return e else return { e with loc := (← sourceLoc? e.decl) }
  -- the docstrings of types, constructors and fields (a copy at nullable
  -- arguments, `T._boxed.<shape>`, has its type's)
  let modules ← modules.mapM fun m => do
    let mut docs := []
    for d in m.types do
      let lean := match d.name with
        | .str (.str t "_boxed") _ => t
        | n => n
      let members : List String := match d with
        | .struct _ _ fs => fs.map fun f => if f.key.isEmpty then f.name else f.key
        | .union _ _ cs => cs.map (·.jsonTag)
        | .enum _ cs ts => cs.map (IR.enumTag cs ts)
      for (key, n) in (d.name, lean) :: members.map fun c => (d.name ++ .mkSimple c, lean ++ .mkSimple c) do
        if let some doc ← findDocString? env n then docs := docs ++ [(key, doc)]
    return { m with docs }
  return (modules, errors)

end Leanto.Lower
