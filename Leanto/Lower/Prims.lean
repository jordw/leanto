import Lean
import Leanto.IR
import Leanto.Bounded
import Leanto.Impl
import Leanto.Json

/-!
# Lowering: map, typed and boxed primitives

The checks on `Std.HashMap`/`HashSet` operations whose results would depend
on the hash table's layout, the primitives typed by their instance argument
(`typedPrims`) or with a `_boxed` variant, and the types lowering rejects.
The plain library-function-to-primitive tables are in `PrimTable`. Part of
`Leanto.Lower` (Leanto/Lower.lean).
-/

namespace Leanto.Lower

open Lean Compiler LCNF
open Leanto.IR (Ty Stmt Arm Field Ctor TypeDecl FnDecl SourceLoc Refine Invariant)

/-! ### `Std.HashMap`

A `Std.HashMap` with a key of a builtin type is a native map (`ReadonlyMap`
in TS), whose keys compare by value. Its `BEq`/`Hashable` instance arguments
are dropped. Operations whose result depends on the order of the entries
(`toList`, `fold`, `keys`, iteration) are rejected: that order comes from
Lean's bucket layout and hash functions, which the generated code does not
reproduce. -/

/-- Key types of a native map. -/
def mapKeyTypes : List Name := [``Nat, ``Int, ``String, ``Char, ``Bool, ``UInt8, ``UInt16, ``UInt32, ``UInt64,
  ``Leanto.Nat53, ``Leanto.Int53]

/-- Can values of `k` be keys of a native map? The builtin key types, and
pairs, structures and enums built from them: every target compares those by
value (TS through `rt.ValueMap`, Rust through derived `Ord`). The map's
`BEq` must then be structural equality, as `deriving BEq` gives (and `Hashable`
is not used). -/
partial def isValueKey (env : Environment) (k : Expr) (fuel : Nat := 8) : Bool :=
  match fuel, k.getAppFn.constName? with
  | 0, _ | _, none => false
  | fuel + 1, some n =>
    if mapKeyTypes.contains n then true
    else if n == ``Prod then k.getAppArgs.all (isValueKey env · fuel)
    else match env.find? n with
      | some (.inductInfo iv) =>
        !iv.isRec && iv.numIndices == 0 && iv.numParams == 0 && !iv.ctors.isEmpty &&
        iv.ctors.all fun c => match env.find? c with
          | some (.ctorInfo cv) =>
            -- an enum constructor, or the one constructor of a structure
            cv.numFields == 0 || (iv.ctors.length == 1 &&
              (fieldTypes cv.type).all (isValueKey env · fuel))
          | _ => false
      -- an abbreviation (`abbrev ReplicaId := Nat`)
      | some (.defnInfo dv) => k.getAppArgs.isEmpty && isValueKey env dv.value fuel
      | _ => false
where
  fieldTypes : Expr → List Expr
    | .forallE _ d b _ => if b.hasLooseBVars then [mkConst `«dependent»] else d :: fieldTypes b
    | _ => []

/-- `Std.HashMap` operations with a native primitive. -/
def mapPrims : List (Name × String) := [
  (``Std.HashMap.insert, "map_insert"), (``Std.HashMap.get?, "map_get"),
  (``Std.HashMap.getD, "map_get_d"), (``Std.HashMap.contains, "map_contains"),
  (``Std.HashMap.erase, "map_erase"), (``Std.HashMap.size, "map_size"),
  (``Std.HashMap.isEmpty, "map_is_empty"), (``Std.HashMap.insertIfNew, "map_insert_if_new"),
  (``Std.HashMap.alter, "map_alter"), (``Std.HashMap.modify, "map_modify"),
  -- order-independent bulk operations (`∪` keeps `m₂`'s value, `∩` and `\`
  -- keep `m₁`'s entries; `ofList`/`insertMany` keep the last value)
  (``Std.HashMap.union, "map_union"), (``Std.HashMap.inter, "map_inter"),
  (``Std.HashMap.diff, "map_diff"), (``Std.HashMap.filter, "map_filter"),
  (``Std.HashMap.all, "map_all"), (``Std.HashMap.any, "map_any"),
  (``Std.HashMap.ofList, "map_of_list"), (``Std.HashMap.ofArray, "map_of_list"),
  (``Std.HashMap.insertMany, "map_insert_many"),
  -- what the `GetElem?` and `Membership` instances (`m[k]?`, `m[k]`, `k ∈ m`)
  -- inline to; their map argument is the map itself, seen through
  -- `HashMap.inner`, `DHashMap.inner` and a `Subtype`
  (``Std.DHashMap.Internal.Raw₀.Const.get?, "map_get"),
  (``Std.DHashMap.Internal.Raw₀.Const.get, "map_get_present"),
  (``Std.DHashMap.Internal.Raw₀.Const.getD, "map_get_d"),
  (``Std.DHashMap.Internal.Raw₀.contains, "map_contains"),
  -- what `HashSet.insert`/`erase` and `HashMap.insert` inline to in a do-block
  (``Std.DHashMap.Internal.Raw₀.insertIfNew, "map_insert_if_new"),
  (``Std.DHashMap.Internal.Raw₀.insert, "map_insert"), (``Std.DHashMap.Internal.Raw₀.erase, "map_erase")]

/-- `Std.HashSet α` is a map from `α` to `Unit` (`Ty.map α .unit`): its
operations that do not depend on the order of the elements map onto the map
primitives, `(set operation, map primitive, takes an element to insert)`. -/
def setPrims : List (Name × String × Bool) := [
  (``Std.HashSet.insert, "map_insert", true), (``Std.HashSet.contains, "map_contains", false),
  (``Std.HashSet.erase, "map_erase", false), (``Std.HashSet.size, "map_size", false),
  (``Std.HashSet.isEmpty, "map_is_empty", false),
  (``Std.HashSet.emptyWithCapacity, "map_empty", false),
  (``Std.HashSet.union, "map_union", false), (``Std.HashSet.inter, "map_inter", false),
  (``Std.HashSet.diff, "map_diff", false), (``Std.HashSet.filter, "set_filter", false),
  (``Std.HashSet.all, "set_all", false), (``Std.HashSet.any, "set_any", false),
  (``Std.HashSet.beq, "set_eq", false), (``Std.HashSet.ofList, "set_of_list", false),
  (``Std.HashSet.ofArray, "set_of_list", false), (``Std.HashSet.insertMany, "set_insert_many", false)]

/-- Bulk insertions whose collection argument may be an `Array` (`ofArray`,
`insertMany` at `ρ := Array _`): the primitives take a list, so the array
is converted (a no-op in the targets where both are the same). -/
def arrayArgOps : List String := ["map_of_list", "map_insert_many", "set_of_list", "set_insert_many"]

/-- The collection type of an `insertMany` call, when it is neither a `List`
nor an `Array` (inserting from another table depends on its order). -/
def badCollection? (n : Name) (args : Array (Arg .pure)) : Option Expr :=
  let rho := if n == ``Std.HashSet.insertMany then args[3]?
    else if n == ``Std.HashMap.insertMany then args[4]? else none
  match rho with
  | some (Arg.type t _) => if t.isAppOf ``List || t.isAppOf ``Array then none else some t
  | _ => none

/-- `xs` as a list when the call has an `Array` collection argument. -/
def listOfCollection (n : Name) (args : Array (Arg .pure)) (vs : List IR.Expr) : List IR.Expr :=
  -- `ρ` of `HashSet.insertMany α _ _ ρ` and `HashMap.insertMany α β _ _ ρ`
  let rho := if n == ``Std.HashSet.insertMany then args[3]?
    else if n == ``Std.HashMap.insertMany then args[4]? else none
  let isArray := n == ``Std.HashMap.ofArray || n == ``Std.HashSet.ofArray ||
    (match rho with | some (Arg.type t _) => t.isAppOf ``Array | _ => false)
  if isArray then
    match vs.reverse with
    | xs :: rest => (IR.Expr.prim "array_to_list" [xs] :: rest).reverse
    | [] => vs
  else vs

/-- `Std.HashSet` operations rejected because their result depends on the
order of the elements. -/
def setOrdered : List Name := [``Std.HashSet.toList, ``Std.HashSet.toArray, ``Std.HashSet.fold,
  ``Std.HashSet.foldM, ``Std.HashSet.forM, ``Std.HashSet.forIn, ``Std.HashSet.partition]

/-- `Std.HashMap` operations rejected because their result depends on the
order of the entries. -/
def mapOrdered : List Name := [``Std.HashMap.toList, ``Std.HashMap.toArray, ``Std.HashMap.fold,
  ``Std.HashMap.foldM, ``Std.HashMap.keys, ``Std.HashMap.keysArray, ``Std.HashMap.values,
  ``Std.HashMap.valuesArray, ``Std.HashMap.forM, ``Std.HashMap.forIn, ``Std.HashMap.partition]

/-- Iteration over a table in Lean's order, as primitives that list the
entries in the host's order. Allowed only where the order cannot matter:
see `orderFreeLets`. -/
def iterOps : List (Name × String) := [
  (``Std.HashSet.toList, "map_keys"), (``Std.HashMap.keys, "map_keys"),
  (``Std.HashMap.toList, "map_to_list"), (``Std.HashMap.values, "map_values")]

/-- List functions whose result, taken as a multiset, does not depend on the
order of the input list's elements, with the position of that list among
their arguments (type arguments included). -/
def orderBlindMaps : List (Name × Nat) := [(``List.map, 3), (``List.mapTR, 3), (``List.filter, 2),
  (``List.filterTR, 2), (``List.filterMap, 3), (``List.filterMapTR, 3)]

/-- Consumers whose result does not depend on the order of the list at the
given argument position (type arguments included). Only that position: the
element of `List.contains`/`elem` is compared with `==`, which for a list
depends on its order (`xss.contains s.toList`). -/
def orderBlindSinks : List (Name × Nat) := [(``Std.HashSet.ofList, 3), (``Std.HashSet.insertMany, 6),
  (``List.length, 1), (``List.lengthTR, 1), (``List.any, 1), (``List.all, 1), (``List.contains, 2), (``List.elem, 3),
  (``List.isEmpty, 1)]

/-- The `let`s of `iterOps` in `code` whose result only flows, through the
list argument of `orderBlindMaps`, into the list argument of
`orderBlindSinks` (as data, not as a function): those can list the entries in
any order. `HashSet.ofList (s.toList.map f)` is allowed; `s.toList`
returned, matched on, folded or compared (`xss.contains s.toList`) is not. -/
partial def orderFreeLets (code : Code .pure) : Std.HashSet FVarId := Id.run do
  -- every `let x := c args`, and every variable used other than as an argument of one
  let mut lets : Array (FVarId × Name × Array (Option FVarId)) := #[]
  let mut other : Std.HashSet FVarId := {}
  let mut todo : List (Code .pure) := [code]
  while !todo.isEmpty do
    let c := todo.head!
    todo := todo.tail
    match c with
    | .let decl k =>
      match decl.value with
      | .const n _ args _ =>
        lets := lets.push (decl.fvarId, n, args.map fun | .fvar x => some x | _ => none)
      | .fvar f args =>
        other := (args.filterMap fun | .fvar x => some x | _ => none).foldl (·.insert ·) (other.insert f)
      | .proj _ _ x _ => other := other.insert x
      | _ => pure ()
      todo := k :: todo
    | .fun decl k | .jp decl k => todo := decl.value :: k :: todo
    | .jmp _ args => other := (args.filterMap fun | .fvar x => some x | _ => none).foldl (·.insert ·) other
    | .cases cs =>
      other := other.insert cs.discr
      todo := cs.alts.toList.map (·.getCode) ++ todo
    | .return x => other := other.insert x
    | _ => pure ()
  -- the roots, and the variables derived from each through `orderBlindMaps`
  let mut root : Std.HashMap FVarId FVarId := {}
  for (x, n, _) in lets do
    if (iterOps.lookup n).isSome then root := root.insert x x
  let mut changed := true
  while changed do
    changed := false
    for (x, n, args) in lets do
      if let some i := orderBlindMaps.lookup n then
        if !root.contains x then
          if let some r := (args[i]?.join).bind (root[·]?) then
            root := root.insert x r
            changed := true
  -- a root fails when anything derived from it is used another way
  let mut bad : Std.HashSet FVarId := {}
  for (x, r) in root.toList do
    if other.contains x then bad := bad.insert r
  for (_, n, args) in lets do
    let ok := (orderBlindMaps.lookup n).orElse fun _ => orderBlindSinks.lookup n
    for a in args, i in [0:args.size] do
      if let some r := a.bind (root[·]?) then
        unless ok == some i do bad := bad.insert r
  return root.fold (init := {}) fun acc x r => if x == r && !bad.contains r then acc.insert x else acc

/-- Types that only exist inside Lean's hash table implementation. A `let` of
one of them feeds `Std.HashMap.mk`, which only appears where `{}` (or
`emptyWithCapacity`) was inlined: the whole construction is the empty map. -/
def isHashMapInternal (ty : Expr) : Bool :=
  (ty.find? fun e => match e.constName? with
    | some n => (`Std.DHashMap).isPrefixOf n
    | none => false).isSome

/-- A `Std.HashMap`/`HashSet` operation or hash table internal: all of them
drop their instance arguments, or are rejected with an error naming them. -/
def isHashOp (n : Name) : Bool :=
  (`Std.HashMap).isPrefixOf n || (`Std.HashSet).isPrefixOf n || (`Std.DHashMap).isPrefixOf n

/-- The key and value types of a hash table internal type (`DHashMap.Raw α
fun _ => β`, a `Subtype` of one). -/
partial def internalMapArgs? (ty : Expr) : Option (Expr × Expr) := do
  let as := ty.getAppArgs
  let n ← ty.getAppFn.constName?
  if n == ``Subtype then return ← internalMapArgs? (← as[0]?)
  guard ((`Std.DHashMap).isPrefixOf n && as.size ≥ 2)
  match as[1]! with
  | .lam _ _ b _ => if b.hasLooseBVars then none else some (as[0]!, b)
  | _ => none

/-- Library functions with a type class argument that map to a primitive when
instantiated at one of the given builtin types. Their instance arguments are
dropped. -/
def typedPrims : List (Name × List Name × String) := [
  (``List.sum, [``Nat, ``Int], "list_sum"),
  (``List.contains, [``Nat, ``Int, ``String, ``Char, ``Bool], "list_contains"),
  (``Array.contains, [``Nat, ``Int, ``String, ``Char, ``Bool], "list_contains"),
  (``List.elem, [``Nat, ``Int, ``String, ``Char, ``Bool], "list_elem")
] ++ mapPrims.map fun (n, op) => (n, [], op)  -- `[]`: any value key (`isValueKey`)

/-- The typed primitive for `n` applied to `args`, if any. -/
def typedPrimOf? (env : Environment) (n : Name) (args : Array (Arg .pure)) : Option String := do
  let (_, tys, op) ← typedPrims.find? (·.1 == n)
  let .type t _ ← args[0]? | none
  if tys.isEmpty then return ← if isValueKey env t then some op else none
  let some c := t.constName? | none
  if tys.contains c then some op else none

/-- Primitives with a `_boxed` variant, for when their type wraps a nullable
type argument in `Option` (IR.lean, "Nested `Option`"). `Option.map` has
`option_map_boxed_in`/`_out`/`_both` instead. -/
def boxedPrims : List String :=
  ["list_find", "list_head", "list_last", "option_get_d", "list_filter_map", "map_get", "map_alter"]

/-- Primitives that only compare an `Option` with `none`, which is `null` boxed
or not. -/
def boxAgnosticPrims : List String := ["option_is_some", "option_is_none"]

/-- The binders (0 = outermost) that `e` wraps in `Option` directly
(`Option α`). `depth` counts the binders above `e`. -/
partial def optionBVars (e : Expr) (depth : Nat := 0) (acc : List Nat := []) : List Nat :=
  match e with
  | .app (.const ``Option _) (.bvar k) => if k < depth then (depth - 1 - k) :: acc else acc
  | .app f a => optionBVars a depth (optionBVars f depth acc)
  | .forallE _ d b _ | .lam _ d b _ => optionBVars b (depth + 1) (optionBVars d depth acc)
  | .mdata _ e => optionBVars e depth acc
  | _ => acc

/-- Effectful types, rejected in exported code (§3.6). -/
def effectTypes : List Name :=
  [``IO.RealWorld, ``EStateM, ``EIO, ``BaseIO, ``ST, ``Task, ``IO.Ref, ``ST.Ref]

/-- Runtime-internal types that only Lean's own fast paths use. -/
def internalTypes : List Name := [``FloatArray, ``Thunk]

end Leanto.Lower
