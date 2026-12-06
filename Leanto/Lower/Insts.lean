import Leanto.Lower.Const

/-!
# Lowering: instance arguments and loop indices

The instance arguments of typed primitives a function's code may drop
(`scanInsts`), and the variables that are loop indices. Part of
`Leanto.Lower` (Leanto/Lower.lean).
-/

namespace Leanto.Lower

open Lean Compiler LCNF
open Leanto.IR (Ty Stmt Arm Field Ctor TypeDecl FnDecl SourceLoc Refine Invariant)

/-! ## Instance arguments of typed primitives

Instance arguments are built by `let`s before the call that uses them
(`let i := instOfNatNat 0; let z := Zero.ofOfNat0 Nat i; List.sum Nat … z xs`).
When every use of such a `let` is an instance argument of a typed primitive,
or another such `let`, it is dropped: some (`OfNat Nat n`) have no runtime
type at all. -/

structure InstScan where
  /-- `let`s whose type is a type class or a hash map internal, with the
  variables their value uses. -/
  classLets : Std.HashMap FVarId (Array FVarId) := {}
  /-- The type class ones. -/
  instLets : Std.HashSet FVarId := {}
  /-- Variables used other than as droppable instance arguments. -/
  uses : Std.HashSet FVarId := {}

partial def scanInsts (c : Code .pure) : StateRefT InstScan CoreM Unit := do
  let fvarsOf (args : Array (Arg .pure)) : Array FVarId :=
    args.filterMap fun | .fvar id => some id | _ => none
  let use (ids : Array FVarId) : StateRefT InstScan CoreM Unit :=
    modify fun s => { s with uses := ids.foldl (·.insert ·) s.uses }
  match c with
  | .let decl k =>
    let deps : Array FVarId := match decl.value with
      | .const _ _ args _ => fvarsOf args
      | .fvar f args => #[f] ++ fvarsOf args
      | .proj _ _ s _ => #[s]
      | _ => #[]
    let isInst := (← isClass? decl.type).isSome
    -- a builtin `BEq` read out of an order package: built natively, so the
    -- package is not needed
    let deps := if (nativeBEq? decl.type).isSome && ofOrderPackage decl.value then #[] else deps
    -- a fresh table (`Raw.mk 0 (Array.replicate …)`) needs none of its
    -- arguments; the wrappers around a table need it but not their instances
    let insts := (← get).instLets
    let deps := match decl.value with
      | .const ``Std.DHashMap.Raw.mk .. => #[]
      | .const n .. => if isHashOp n then deps.filter (!insts.contains ·) else deps
      | _ => deps
    -- the searchers and iterators a string pattern brings (`String.contains`
    -- with a `String`), kept only if something other than such a call uses them
    let patternMachinery := (decl.type.find? fun e => match e.constName? with
      | some c => c == ``Std.Iterator || c == ``Std.IteratorLoop || (`String.Slice.Pattern).isPrefixOf c
      | none => false).isSome
    -- a search or split (`String.find? s pat`) is a value, though its type
    -- (a split's iterator) mentions the machinery
    let isSearch := match decl.value with
      | .const n .. => (stringSearchFn? n).isSome
      | _ => false
    if isInst || isHashMapInternal decl.type || (patternMachinery && !isSearch) then
      modify fun s => { s with classLets := s.classLets.insert decl.fvarId deps,
                               instLets := if isInst then s.instLets.insert decl.fvarId else s.instLets }
    else
      match decl.value with
      | .const n _ args _ =>
        -- (every `Std.HashMap`/`HashSet` operation drops them, or is rejected
        -- with an error that names it)
        if let some (_, si, pi, ri) := stringPatternFn? n then
          -- the pattern's instances and iterators are not uses
          use (fvarsOf (([si, pi] ++ ri.toList).toArray.filterMap (args[·]?)))
        else if let some (_, _, pos) := stringSearchFn? n then
          use (fvarsOf (pos.toArray.filterMap (args[·]?)))
        else if splitIterOp? n args then
          -- `(s.split p).toList`: the iterator, not its instance
          use (fvarsOf ((args[3]?).toArray))
        else if (typedPrimOf? (← getEnv) n args).isSome || isHashOp n then
          -- instance arguments are not uses; the others are
          let insts := (← get).instLets
          use (deps.filter (!insts.contains ·))
        else use deps
      | _ => use deps
    scanInsts k
  | .fun decl k _ =>
    -- a local function is needed if something uses it (then so is what its
    -- body uses): the iterators a string pattern brings may be dropped
    let outer := (← get).uses
    modify fun s => { s with uses := {} }
    scanInsts decl.value
    let inner := (← get).uses
    modify fun s => { s with uses := outer,
                             classLets := s.classLets.insert decl.fvarId inner.toArray }
    scanInsts k
  | .jp decl k => scanInsts decl.value; scanInsts k
  | .jmp f args => use (#[f] ++ fvarsOf args)
  | .cases cs =>
    use #[cs.discr]
    for alt in cs.alts do scanInsts alt.getCode
  | .return x => use #[x]
  | _ => pure ()

/-- The values of the `let`s of `BEq` instances in `code`, with the instances
they use substituted (`instBEqProd α β _x.1 _x.2`): `tablePrim` checks the
instance a map operation is actually given (a local one, too). -/
partial def beqLets (code : Code .pure) : Std.HashMap FVarId Expr := Id.run do
  let mut m : Std.HashMap FVarId Expr := {}
  let mut todo := [code]
  while !todo.isEmpty do
    let c := todo.head!
    todo := todo.tail
    match c with
    | .let decl k =>
      if decl.type.isAppOf ``BEq then
        let v := decl.value.toExpr.replace fun e => if e.isFVar then m[e.fvarId!]? else none
        m := m.insert decl.fvarId v
      todo := k :: todo
    | .fun decl k | .jp decl k => todo := decl.value :: k :: todo
    | .cases cs => todo := cs.alts.toList.map (·.getCode) ++ todo
    | _ => pure ()
  return m

/-- Instance `let`s of `code` that can be dropped. -/
def droppableInsts (code : Code .pure) : CoreM (Std.HashSet FVarId) := do
  let ((), s) ← (scanInsts code).run {}
  -- a class `let` that is needed makes its dependencies needed
  let mut needed := s.uses
  let mut changed := true
  while changed do
    changed := false
    for (v, deps) in s.classLets.toList do
      if needed.contains v then
        for d in deps do
          unless needed.contains d do
            needed := needed.insert d
            changed := true
  return s.classLets.fold (init := {}) fun acc v _ => if needed.contains v then acc else acc.insert v

/-- What `loopIndexVars` gathers from a function's code. -/
structure IdxScan where
  /-- The `USize` variables, but literals and `xs.usize`s (`shared`). -/
  usize : Std.HashSet FVarId := {}
  /-- Pairs of them that must have the same type. -/
  edges : Array (FVarId × FVarId) := #[]
  /-- Those passed as a loop's size or index. -/
  seeds : Array FVarId := #[]
  jps : Std.HashMap FVarId (Array (Param .pure)) := {}
  /-- The `let`s of a `USize` literal or of `xs.usize`. -/
  shared : Std.HashSet FVarId := {}
  /-- Every constant applied, with its arguments. -/
  calls : Array (Name × Array (Arg .pure)) := #[]
  /-- Variables used other than as a constant's argument or by a jump. -/
  other : Std.HashSet FVarId := {}

/-- The `USize` variables of a function that are the size and index of a
`for` loop over an array, which leanto keeps as `Nat`s (`FnState.natIdx`): the
parameters `sz` and `i` of `Array.forIn'Unsafe.loop` (the two before its
last, `b`), what is passed for them, and what is computed from them with
`USize` operations (`i + 1`, `i < sz`). The loop then reads the array with
a `Nat` index, as it did before `USize` was a `UInt64`; every other `USize`
(the user's) is a `UInt64`. Lean's compiler may share a literal or an
`xs.usize` between a loop and the user's code (`0` as the index and as a
`USize` loop state): a literal is one only where all its uses are the
loop's, else a `UInt64` (`FnState.usizeLits`, `usizeArrs` give the `Nat`
where the loop wants one). A loop index used as anything else is an
internal error, never a silent mismatch of the two types. `src` is the
function's Lean name. -/
partial def loopIndexVars (src : Name) (params : Array (Param .pure)) (code : Code .pure) :
    CoreM (Std.HashSet FVarId) := do
  let isUSize (e : Expr) : Bool := e.isConstOf ``USize
  let isIdxPos (size k : Nat) : Bool := size ≥ 3 && (k + 3 == size || k + 2 == size)
  let fvarsOf (args : Array (Arg .pure)) : List FVarId :=
    args.toList.filterMap fun | .fvar id => some id | _ => none
  let addPs (ps : Array (Param .pure)) : StateM IdxScan Unit := do
    let u := ps.foldl (init := (← get).usize) fun u p => if isUSize p.type then u.insert p.fvarId else u
    modify fun st => { st with usize := u }
  let rec scan (c : Code .pure) : StateM IdxScan Unit := do
    match c with
    | .let decl k =>
      let shared := (decl.value matches .lit (.usize _)) || (decl.value matches .const ``Array.usize ..)
      if shared then modify fun st => { st with shared := st.shared.insert decl.fvarId }
      else if isUSize decl.type then modify fun st => { st with usize := st.usize.insert decl.fvarId }
      let u := (← get).usize
      match decl.value with
      | .const n _ args _ =>
        modify fun st => { st with calls := st.calls.push (n, args) }
        if trustedUnsafe n then
          let ids := args.toList.zipIdx.filterMap fun (a, k) => match a with
            | .fvar id => if isIdxPos args.size k && u.contains id then some id else none
            | _ => none
          modify fun st => { st with seeds := st.seeds ++ ids.toArray }
        else if n.getRoot == `USize || n == ``instDecidableEqUSize then
          let vs := (fvarsOf args).filter u.contains ++ (if u.contains decl.fvarId then [decl.fvarId] else [])
          modify fun st => { st with edges := st.edges ++ (vs.zip (vs.drop 1)).toArray }
      | .fvar f args =>
        modify fun st => { st with other := (fvarsOf args).foldl (·.insert ·) (st.other.insert f) }
        if args.isEmpty && u.contains f && u.contains decl.fvarId then
          modify fun st => { st with edges := st.edges.push (f, decl.fvarId) }
      | .proj _ _ s _ => modify fun st => { st with other := st.other.insert s }
      | _ => pure ()
      scan k
    | .fun decl k => addPs decl.params; scan decl.value; scan k
    | .jp decl k =>
      addPs decl.params
      modify fun st => { st with jps := st.jps.insert decl.fvarId decl.params }
      scan decl.value; scan k
    | .jmp f args =>
      let st ← get
      for (p, a) in ((st.jps[f]?).getD #[]).toList.zip args.toList do
        if let .fvar id := a then
          if st.usize.contains p.fvarId && (st.usize.contains id || st.shared.contains id) then
            modify fun st => { st with edges := st.edges.push (p.fvarId, id) }
          else modify fun st => { st with other := st.other.insert id }
    | .cases cs =>
      modify fun st => { st with other := st.other.insert cs.discr }
      for alt in cs.alts do
        if let .alt _ ps _ := alt then addPs ps
        scan alt.getCode
    | .return id => modify fun st => { st with other := st.other.insert id }
    | _ => pure ()
  let ((), st) := (do addPs params; scan code : StateM IdxScan Unit).run {}
  let mut seeds := st.seeds
  if trustedUnsafe src then
    for (p, k) in params.toList.zipIdx do
      if isIdxPos params.size k then
        unless isUSize p.type do throwError "internal: `{src}` has no `USize` index"
        seeds := seeds.push p.fvarId
  if seeds.isEmpty && !st.calls.any (trustedUnsafe ·.1) then return {}
  let mut adj : Std.HashMap FVarId (Array FVarId) := {}
  for (a, b) in st.edges do
    adj := adj.insert a (((adj[a]?).getD #[]).push b) |>.insert b (((adj[b]?).getD #[]).push a)
  let mut idx : Std.HashSet FVarId := {}
  let mut todo := seeds
  while h : todo.size > 0 do
    let x := todo[todo.size - 1]
    todo := todo.pop
    if idx.contains x then continue
    idx := idx.insert x
    todo := todo ++ (adj[x]?).getD #[]
  -- each use of a variable, as the loop's (`true`) or not
  let mut uses : Array (FVarId × Bool) := #[]
  for (n, args) in st.calls do
    let onIdx := args.any fun | .fvar id => idx.contains id | _ => false
    for (a, k) in args.toList.zipIdx do
      if let .fvar id := a then
        let loop := if trustedUnsafe n then isIdxPos args.size k
          else onIdx && (n == ``Array.uget || n == ``USize.toNat || (loopIndexOps.lookup n).isSome)
        uses := uses.push (id, loop)
  for id in st.other do uses := uses.push (id, false)
  -- a shared `let` used only by the loop is the loop's
  let mut notLoop : Std.HashSet FVarId := {}
  for (id, loop) in uses do
    if !loop then notLoop := notLoop.insert id
  for id in st.shared do
    if !notLoop.contains id && uses.any (·.1 == id) then idx := idx.insert id
  -- every use of an index is one of the loop's own
  for (id, loop) in uses do
    if idx.contains id && !loop then
      throwError "internal: the index of a `for` loop over an array (a `USize`) is used as a value in `{src}`"
  return idx

/-- Whether `code` uses one of Lean's iterators (`Std.Iter`) other than
as the pieces of a `split` taken as a list (`(s.split p).toList`): a `for`
loop or fold over `s.split p` (which Lean inlines to the iterator's
internals), `(s.split p).map f`, `s.positions`, `s.chars`. -/
partial def usesIterator (code : Code .pure) : Bool :=
  let internal (n : Name) : Bool :=
    ((`String.Slice.SplitIterator).isPrefixOf n || (`String.Slice.SplitInclusiveIterator).isPrefixOf n) &&
      !(n.getString!.startsWith "inst")
  let iterTy (e : Expr) : Bool :=
    e.getAppFn.isConstOf ``Std.Iter || e.getAppFn.isConstOf ``Std.IterM
  match code with
  | .let decl k =>
    let bad := match decl.value with
      | .const n _ args _ =>
        internal n || (iterTy decl.type && (stringSearchFn? n).isNone) ||
          ((n == ``Std.Iter.toList || n == ``Std.Iter.toArray) && !splitIterOp? n args)
      | _ => iterTy decl.type
    bad || usesIterator k
  | .fun decl k | .jp decl k => usesIterator decl.value || usesIterator k
  | .cases cs => cs.alts.any (usesIterator ·.getCode)
  | _ => false

end Leanto.Lower
