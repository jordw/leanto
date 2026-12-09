import Lean
import Leanto.IR
import Leanto.Backend.Common

/-!
# Type parameters renamed apart

`leanto gen` renames, for every language, type parameters that would print
like each other or like a type they see (TS audit #11). Here rather than in
the TypeScript backend, which first needed it, so that every language's
command can run it without building that backend.
-/

namespace Leanto.Backend.TyVars

open Lean (Name)
open Leanto.IR
open Leanto.Backend.Common (typeVar typeIdents)

/-- `t` with type variables renamed by `sub`. -/
partial def substVars (sub : List (String × String)) : Ty → Ty
  | .var v => .var ((sub.lookup v).getD v)
  | .named n as => .named n (as.map (substVars sub))
  | .fn as r => .fn (as.map (substVars sub)) (substVars sub r)
  | .list t => .list (substVars sub t)
  | .array t => .array (substVars sub t)
  | .option t => .option (substVars sub t)
  | .except a b => .except (substVars sub a) (substVars sub b)
  | .prod a b => .prod (substVars sub a) (substVars sub b)
  | .map a b => .map (substVars sub a) (substVars sub b)
  | .tmap a b => .tmap (substVars sub a) (substVars sub b)
  | t => t

/-- Renamings of type parameters `ps` whose TS names (`typeVar`) collide with
each other (`{a A}` are both `A`) or with a type in `taken` (`t` is `T`, a
module's own `structure T`): `T2`, `T3`, … -/
def tyVarRenames (taken : Std.HashSet String) (ps : List String) : List (String × String) := Id.run do
  let mut used := taken
  let mut out := #[]
  for p in ps do
    let mut q := p
    let mut k := 2
    while used.contains (typeVar q) do
      q := s!"{p}{k}"
      k := k + 1
    used := used.insert (typeVar q)
    if q != p then out := out.push (p, q)
  return out.toList

/-- Every declaration with its type parameters clear of each other and of
the types it can see (TS audit #11): those of its module and those it names. -/
def renameTyVars (mods : Array Module) : Array Module :=
  let ids := typeIdents mods
  mods.map fun m =>
    let own : List String := m.types.filterMap (ids[·.name]?)
    let seen (ns : List Name) : Std.HashSet String := Std.HashSet.ofList (own ++ ns.filterMap (ids[·]?))
    { m with
      types := m.types.map fun d =>
        match d with
        | .struct n ps fs =>
          let sub := tyVarRenames (seen (fs.flatMap (·.ty.names))) ps
          if sub.isEmpty then d else
          .struct n (ps.map fun p => (sub.lookup p).getD p) (fs.map fun f => { f with ty := substVars sub f.ty })
        | .union n ps cs =>
          let sub := tyVarRenames (seen (cs.flatMap (·.fields.flatMap (·.ty.names)))) ps
          if sub.isEmpty then d else
          .union n (ps.map fun p => (sub.lookup p).getD p)
            (cs.map fun c => { c with fields := c.fields.map fun f => { f with ty := substVars sub f.ty } })
        | d => d
      fns := m.fns.map fun f =>
        let sub := tyVarRenames (seen f.names) f.typeParams
        if sub.isEmpty then f else
        { f with typeParams := f.typeParams.map fun p => (sub.lookup p).getD p,
                 params := f.params.map fun (n, t) => (n, substVars sub t),
                 ret := substVars sub f.ret, body := IR.mapTysBlock (substVars sub) f.body } }

end Leanto.Backend.TyVars
