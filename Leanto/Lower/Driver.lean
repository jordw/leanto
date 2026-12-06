import Leanto.Lower.Code
import Leanto.Lower.Insts
import Leanto.Lcnf
import Leanto.IR.Simplify
import Leanto.Unrecurse
import Leanto.Machine

/-!
# Lowering: functions, the queue and the passes after

Lowering one function (`lowerFnAt`, `lowerFn`), what lowered code depends on
(trusted and implemented-by checks), the queue of functions to lower
(`lowerRoots`), the passes over the lowered functions (`machinePass`), the
module a declaration goes to, and Rust's host traits. Part of `Leanto.Lower`
(Leanto/Lower.lean), whose `lowerAll` runs it all.
-/

namespace Leanto.Lower

open Lean Compiler LCNF
open Leanto.IR (Ty Stmt Arm Field Ctor TypeDecl FnDecl SourceLoc Refine Invariant)

/-- What leanto says of a `partial def`, with the rewrites that make it a
definition Lean (and leanto) can use. -/
def partialMsg : String :=
  "`partial` (and `opaque`) definitions are not supported: Lean proves nothing about them, so no spec can hold of them. " ++
  "Recurse on a smaller argument (`xs` of `x :: xs`, `n` of `n + 1`: structural recursion); " ++
  "or keep the recursion and say what decreases, `termination_by <measure>` after the body " ++
  "(and `decreasing_by omega` or `decreasing_by simp_wf; omega` if Lean cannot see it decrease); " ++
  "or add a fuel parameter (`fuel : Nat`, one less on each call, a default result at `0`) " ++
  "and pass a bound from the caller"

/-- Lower one function from LCNF at `stage`. -/
def lowerFnAt (stage : Leanto.Lcnf.Stage) (n : Name) (exported : Bool)
    (inst : Option (Name × Array (Option Expr)) := none) : M FnDecl := do
  let src := match inst with | some (b, _) => b | none => n
  -- a `partial def f` is an `opaque f`, run by the unsafe `f._unsafe_rec`
  -- (every recursive definition has one, opaque or not). While `@[leanto]`
  -- is applied to it (the check at build time), `f._unsafe_rec` does not
  -- exist yet and `f`'s stored code is not the unsafe one: an opaque of the
  -- file being elaborated is a `partial def` (or an `opaque`, as unprovable)
  let env ← getEnv
  let partialDef := match env.find? src with
    | some (.opaqueInfo _) => (env.getModuleIdxFor? src).isNone || env.contains (src.str "_unsafe_rec")
    | _ => false
  if partialDef && !trustedUnsafe src then
    throwError partialMsg
  -- noncomputable library defs (`and`, `not`) need their `@[csimp]` replacement
  let native := (prims ++ intPrims ++ uintPrims).foldl (init := ({} : NameSet)) fun s (p, _) =>
    if isNoncomputable env p then s else s.insert p
  let some decl ← CompilerM.run (Leanto.Lcnf.getDecl? stage src native) | throwError "no LCNF for `{src}`"
  let .code code := decl.value | throwError "`{n}` is implemented natively (`@[extern]`); not supported"
  if decl.safe == false && !trustedUnsafe src then
    throwError "`unsafe` definitions are not supported: Lean does not check them, and proofs cannot see into them. Write it as an ordinary (safe) definition"
  let dropped ← droppableInsts code
  let natIdx ← loopIndexVars src decl.params code
  if usesIterator code then
    throwError "Lean's iterators (`Std.Iter`: `s.split p` in a `for` loop or a fold, `(s.split p).map f`, `s.positions`, `s.chars`, …) are not supported, except the pieces of a split as a list: take `(s.split p).toList` (or `toArray`) and loop over that, or `s.toList` for the characters"
  -- `plain`: no `Unrecurse` (and run with `noLoop`, no loops at all)
  let go (plain := false) : FnM (FnDecl × Std.HashMap String Ty) := do
    modify fun s => { s with erased := dropped.fold (·.insert ·) s.erased, orderFree := orderFreeLets code,
                             beqVals := beqLets code, natIdx }
    -- every hash table's keys, before anything else can fail (W1)
    checkTableKeys code
    -- an instance at types that mention its callers' type parameters
    -- (`instCall?`): those are type parameters of its own
    let mut extra := #[]
    let mut xtps := #[]
    if inst.isSome then
      for nm in ((← getThe State).instVars.find? n).getD #[] do
        let id ← mkFreshFVarId
        let x ← fresh nm
        modify fun s => { s with tyVars := s.tyVars.insert id x, tyVarNames := s.tyVarNames.insert id nm }
        extra := extra.push (Expr.fvar id)
        xtps := xtps.push x
    let key := ((inst.map (·.2)).getD #[]).map (·.map (·.instantiateRev extra))
    -- (an instance's parameters are its own, not a definition's `fun`s)
    let unnamed ← unnamedParams src
    let unnamed := if inst.isNone && decl.params.size == unnamed.size then unnamed else #[]
    let (tps, vps) ← lowerParams decl.params key unnamed
    let ret ← ty (← LCNF.instantiateForall decl.type (decl.params.map (mkFVar ·.fvarId)))
    let body ← withReader (fun c => { c with selfParams := vps.map (·.1) }) (lowerCode code)
    let st ← get
    let body := Leanto.IR.inlineTemps st.temps (Leanto.IR.simpBool (Leanto.IR.inlineTemps st.temps body))
    let body := Leanto.IR.dropDead (Leanto.IR.mapExprs Leanto.IR.dropUnitStoresE body)
    let body := if st.loops then Leanto.IR.cursorize vps st.used [Stmt.loop body] else body
    let doc ← Lean.findDocString? (← getEnv) n
    let requires ← if exported then erasedRequirements n else pure []
    let curried ← if exported && inst.isNone then curriedArity n else pure 0
    let f : FnDecl := { name := n, typeParams := tps ++ xtps.toList, params := vps, ret, body, source := ← sourceLoc? n, exported, doc, requires,
                        curried := min curried vps.length }
    -- non-tail self recursion: a loop with explicit stacks (Leanto/Unrecurse.lean)
    let tys := st.names.fold (init := ({} : Std.HashMap String Ty)) fun m id v =>
      match st.tys[id]? with | some t => m.insert v t | none => m
    if plain then return (f, tys)
    return ((Leanto.IR.unrecurse f tys).getD f, tys)
  let (f, tys) ← go.run { self := n, selfParams := [] } |>.run' {}
  -- A loop rebinds its parameters, so a lambda that captures one would see
  -- later values: keep such functions recursive.
  let captured := Leanto.IR.lambdaRefsBlock false {} f.body
  let (f, tys) ← if f.params.any (captured.contains ·.1) && f.body.any (· matches .loop _ | .var_ ..) then
    go.run { self := n, selfParams := [], noLoop := true } |>.run' {}
  -- Tail calls became a loop but other self calls remain (`if p x then x ::
  -- f xs else f xs`): lower it without the loop and let `Unrecurse` turn
  -- both kinds of call into one loop.
  else if f.body.any (· matches .loop _) && (Leanto.IR.selfCallsBlock n f.body).getD 0 > 0 then
    let (g, gtys) ← go.run { self := n, selfParams := [], noLoop := true } |>.run' {}
    -- keep it if `Unrecurse` took all of its self calls, else the first form
    pure <| if (Leanto.IR.selfCallsBlock n g.body).getD 1 == 0 then (g, gtys) else (f, tys)
  else
    pure (f, tys)
  -- the form without loops, for tree and mutual recursion (Leanto/Machine.lean)
  let plain ← if Leanto.IR.hasLoop f.body then
      go (plain := true) |>.run { self := n, selfParams := [], noLoop := true } |>.run' {}
    else pure (f, tys)
  modify fun s => { s with plain := s.plain.insert n (plain.1.body, plain.2) }
  return f

/-- An order-dependent `HashMap`/`HashSet` operation that the source of `n`
(for a compiler specialisation `f._at_.g.spec_N`: of `g`) calls. -/
def orderedOpIn? (n : Name) : CoreM (Option Name) := do
  let some v := ((← getEnv).find? ((specTarget? n).getD n)).bind (·.value?) | return none
  return v.getUsedConstants.find? fun c => mapOrdered.contains c || setOrdered.contains c

/-- When `n` fails to lower and calls an order-dependent map or set operation,
that operation is the reason, whatever internal shape it inlined to. -/
def orderedOpError (n : Name) (e : Exception) : M α := do
  let already := ((← e.toMessageData.toString).splitOn "depends on the order").length > 1
  if let some op ← orderedOpIn? n then
    if already then throw e
    throwError "`{op}` is not supported: its result depends on the order of the entries, which comes from Lean's hash table layout (not reproduced by the generated code). Keep a list of the keys alongside the map or set instead"
  throw e

/-- Does the source of `n` take a `Subarray` (`arr[a:b]`), which loops
iterate through `Std.Iter`? -/
def usesSubarray (n : Name) : CoreM Bool := do
  let some v := ((← getEnv).find? ((specTarget? n).getD n)).bind (·.value?) | return false
  return v.getUsedConstants.contains ``Array.toSubarray

/-- The user (non-`Init`/`Std`/`Lean`) declarations with `@[implemented_by
g]`, by `g`. -/
def userImplementedBy (env : Environment) : Std.HashMap Name Name := Id.run do
  let mut m := {}
  for i in [0:env.header.moduleNames.size] do
    let root := env.header.moduleNames[i]!.getRoot
    if root == `Init || root == `Std || root == `Lean || root == `Lake then continue
    for (f, g) in Compiler.implementedByAttr.ext.getModuleEntries env i do
      m := m.insert g f
  for (f, g) in (Compiler.implementedByAttr.ext.getState env).2 do
    m := m.insert g f
  return m

/-- The functions an IR body calls. -/
partial def irCalls (b : List Stmt) : Std.HashSet Name :=
  let rec e (acc : Std.HashSet Name) : IR.Expr → Std.HashSet Name
    | .call f as => as.foldl e (acc.insert f)
    | .prim _ as => as.foldl e acc
    | .apply f as => as.foldl e (e acc f)
    | .field x _ => e acc x
    | .construct _ _ as => as.foldl (fun a (_, x) => e a x) acc
    | .lambda _ _ b => blk acc b
    | .var _ | .lit _ => acc
  , blk (acc : Std.HashSet Name) (b : List Stmt) : Std.HashSet Name := b.foldl (init := acc) fun acc st =>
    match st with
    | .let_ _ _ x | .var_ _ _ x | .return_ x => e acc x
    | .assign ts => ts.foldl (fun a (_, x) => e a x) acc
    | .match_ x _ arms d =>
      let acc := arms.foldl (fun a arm => match arm with | .mk _ _ b => blk a b) (e acc x)
      match d with | some b => blk acc b | none => acc
    | .if_ c t f => blk (blk (e acc c) t) f
    | .loop b => blk acc b
    | .declare .. | .continue_ | .unreachable_ => acc
  blk {} b

/-- The stored LCNF is taken after `@[implemented_by]` replacement: a call
of a user `f` with `@[implemented_by g]` there is already a call of `g`,
whose behaviour Lean does not check against `f`'s (docs/design.md §3.6).
Reject it rather than translate `g` silently. Library ones (`Init`, `Std`)
are trusted, like the rest of the library's compiled code. -/
def checkStoredImplementedBy (f : FnDecl) : M FnDecl := do
  let targets := userImplementedBy (← getEnv)
  for g in irCalls f.body do
    if let some src := targets[g]? then
      throwError "`{src}` has `@[implemented_by {g}]`, which leanto does not support: Lean's stored code for `{f.name}` (used for do-blocks) already calls `{g}` instead of `{src}`, and nothing checks that the two agree. Remove the attribute, or keep the call out of exported code"
  return f

/-! ## What lowered code depends on

leanto lowers a function from its LCNF, which Lean computes from the
kernel definition; three things can make that code differ from the
definition that proofs are about, or make the definition itself unsound,
and all three are rejected before any LCNF is taken (docs/design.md §3.6):

* a `sorry` (`sorryAx`) anywhere in the definition or the declarations it
  uses, proofs included: `Nat53.mk (max53 + 1) (by sorry)` lowers to a
  value its type rules out;
* a user declaration with `@[implemented_by g]` reached by code (not by
  proofs): Lean runs `g`, proofs are about the declaration, and the stored
  LCNF may have `g` inlined where no call names it;
* a function replaced by a user `@[csimp]` lemma whose proof uses `sorryAx`
  or an axiom beyond the standard three: LCNF has the replacement.

Library declarations (`Init`, `Std`, `Lean`) are trusted and not walked:
none of them can use a user declaration. Kernel definitions are not
recursive (recursion is compiled to recursors or `WellFounded.fix`), so the
walk over what each one uses terminates and its answers can be cached. -/

/-- The user `@[csimp]` lemmas whose proof uses `sorryAx` or a non-standard
axiom: the function each replaces ↦ the lemma. -/
def badCSimps : M (NameMap Name) := do
  if let some m := (← get).badCSimp then return m
  let env ← getEnv
  let mut m : NameMap Name := {}
  for (f, e) in (Compiler.CSimp.ext.getState env).map.toList do
    if isUserModule env e.thmName then
      let axs ← collectAxioms e.thmName
      if axs.any (· ∉ [``propext, ``Classical.choice, ``Quot.sound]) then
        m := m.insert f e.thmName
  modify fun s => { s with badCSimp := some m }
  return m

/-- A replacement Lean generates itself (`T.ctorIdx` is implemented by
`T.ctorIdx._impl` for every inductive `T`): Lean's code, trusted like the
library's. A user's own `@[implemented_by g]` names a declaration they wrote. -/
def leanGenerated (g : Name) : Bool :=
  match g with
  | .str _ s => s.startsWith "_"
  | _ => true

/-- `taint` of `c` (see `Taint`), walking the user declarations it uses. -/
partial def taintOf (c : Name) : M Taint := do
  if let some t := (← get).taint[c]? then return t
  let env ← getEnv
  let bad ← badCSimps
  let mut t : Taint := {}
  if c == ``sorryAx then t := { sorry? := some [] }
  if let some lem := bad.find? c then t := { t with csimp? := some [lem] }
  if isUserModule env c then
    if let some g := Compiler.implementedByAttr.getParam? env c then
      if !leanGenerated g then t := { t with impl? := some [] }
    if let some ci := env.find? c then
      -- proofs are erased: only `sorry` matters in a theorem
      let code := !(ci matches .thmInfo _)
      let deps := ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
      for d in deps do
        if d == c then continue
        let td ← taintOf d
        if t.sorry?.isNone then t := { t with sorry? := td.sorry?.map (d :: ·) }
        if code then
          if t.impl?.isNone then t := { t with impl? := td.impl?.map (d :: ·) }
          if t.csimp?.isNone then t := { t with csimp? := td.csimp?.map (d :: ·) }
  modify fun s => { s with taint := s.taint.insert c t }
  return t

/-- Reject `n` (before taking its LCNF) when its definition depends on
`sorryAx`, reaches a user `@[implemented_by]`, or uses a function replaced
by an unproved user `@[csimp]` lemma. -/
def checkTrusted (n : Name) : M Unit := do
  let env ← getEnv
  let src := (specTarget? n).getD n
  let some ci := env.find? src | return
  let chain (p : List Name) : String :=
    if p.isEmpty then "" else s!" (through {", ".intercalate (p.map (s!"`{·}`"))})"
  if isUserModule env src then
    let t ← taintOf src
    if let some p := t.sorry? then
      throwError "`{src}` depends on `sorryAx`{chain p.dropLast}: a `sorry`, even in a proof, is not supported in exported code and its dependencies (the generated code would compute values that the types rule out). Prove it, or keep it out of exported code"
    if let some p := t.impl? then
      let f := p.getLast?.getD src
      let g := (Compiler.implementedByAttr.getParam? env f).getD .anonymous
      throwError "`{f}` has `@[implemented_by {g}]`{chain p.dropLast}, which leanto does not support: Lean runs `{g}`, proofs are about `{f}`, and nothing checks that the two agree (Lean's stored code may even have `{g}` inlined). Remove the attribute, or keep `{f}` out of exported code"
    if let some p := t.csimp? then
      let lem := p.getLast?.getD .anonymous
      let rest := p.dropLast
      throwError "`{rest.getLast?.getD src}` is replaced in compiled code by the `@[csimp]` lemma `{lem}`, whose proof uses `sorryAx` or a non-standard axiom{chain rest.dropLast}: the replacement is not known to agree with the definition. Prove the lemma with the standard axioms, or remove `@[csimp]`"
  else
    -- library code: only the user `@[csimp]` replacements in its body
    let bad ← badCSimps
    for d in ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[] do
      if let some lem := bad.find? d then
        throwError "`{d}` is replaced in compiled code by the `@[csimp]` lemma `{lem}`, whose proof uses `sorryAx` or a non-standard axiom: the replacement is not known to agree with the definition. Prove the lemma with the standard axioms, or remove `@[csimp]`"

/-- Lower one function. The `early` LCNF keeps calls readable; when it fails
to lower (do-blocks: monad dictionaries over `Type → Type`), fall back to the
LCNF Lean stored after its own inlining and specialisation, where `bind`,
`pure` and `forIn` are gone. Compiler specialisations exist only there. -/
def lowerFn (n : Name) (exported : Bool) : M FnDecl := do
  let inst := (← get).insts.find? n
  let src := match inst with | some (b, _) => b | none => n
  checkTrusted src
  if ((← getEnv).find? src).isNone then
    let saved ← get
    try return ← checkStoredImplementedBy (← lowerFnAt .stored n exported inst)
    catch e => set saved; orderedOpError n e
  let saved ← get
  try lowerFnAt .early n exported inst
  catch e =>
    set saved
    -- (a map key whose `BEq` is not equality by value: the stored LCNF hides
    -- the instance in specialisations, so it would not see it)
    if ← isKeyBEqError e then throw e
    try checkStoredImplementedBy (← lowerFnAt .stored n exported inst)
    catch e2 =>
      set saved
      -- the early LCNF still has monad and order instances (`Id.instMonad`,
      -- `instLinearOrderPackage`), which do not lower; the stored one's error
      -- then names the operation that actually blocks
      if ← usesSubarray n then
        throwError "`for` over a `Subarray` (`arr[a:b]`) is not supported yet: loop over `arr.extract a b` instead"
      let m ← e.toMessageData.toString
      let m2 ← e2.toMessageData.toString
      -- (`checkStoredImplementedBy`: the reason, whatever the early LCNF said)
      if (m2.splitOn "@[implemented_by").length > 1 then throw e2
      if (m.splitOn "types as values").length > 1 && (m2.splitOn "types as values").length == 1 then
        orderedOpError n e2
      -- a library function written over a monad (`Array.filterMap`,
      -- `partition`, `zipWith`: `Id.instMonad`): name the way around it
      let env ← getEnv
      let lib := (src.getRoot == `Array || src.getRoot == `List) && !isUserModule env src
      if lib && (m.splitOn "Id.instMonad").length > 1 && (m2.splitOn "types as values").length > 1 then
        let fn := src.componentsRev.headD .anonymous
        throwError "`{src}` is not supported yet: Lean's library writes it over a monad (`Id`), which leanto does not translate. Use the `List` version, which costs nothing (a `List` and an `Array` are the same value in generated code): `xs.toList.{fn} …` (and `.toArray` on an array result), or write it with `foldl`, `any`/`all`, `findIdx?`, `find?` or a `for` loop (docs/limitations.md)"
      orderedOpError n e

/-- The module that defines `n`. -/
partial def moduleOf (env : Environment) (n : Name) : Name :=
  match n with
  -- `f.loop` and `f.rec` (Leanto/Machine.lean) are where `f` is
  | .str p s =>
    if (s == "loop" || s == "rec") && (env.find? n).isNone then moduleOf env p else byName
  | _ => byName
where
  byName : Name :=
    match specTarget? n with
    | some g => moduleOf env g
    | none =>
      match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none =>
        -- a function leanto added (`ctorChecks`: `T.<field>_ok`): its type's
        match n with
        | .str p _ => if !p.isAnonymous && (env.getModuleIdxFor? p).isSome then moduleOf env p else env.mainModule
        | _ => env.mainModule

/-- An error's message on one line per paragraph (no wrapping at 120 columns). -/
def errorText (e : Exception) : CoreM String := do
  return (← e.toMessageData.format).pretty 100000

/-- Lower the queued functions from index `start` on (and what they queue). -/
def drainQueue (start : Nat) (exported : Name → Bool) : M Unit := do
  let env ← getEnv
  let mut i := start
  while i < (← get).fnQueue.size do
    let n := (← get).fnQueue[i]!
    i := i + 1
    try
      let f ← lowerFn n (exported n)
      modify fun s => { s with fns := s.fns.push f }
    catch e =>
      let msg ← errorText e
      -- inside library code, point at the user declaration that needed it
      let mut via := #[]
      let mut cur := n
      while !isUserModule env cur do
        let some u := (← get).usedBy.find? cur | break
        via := via.push u
        cur := u
      let loc ← sourceLoc? cur
      modify fun s => { s with errors := s.errors.push { decl := n, msg, loc, via := via.toList } }

/-- Lower `roots` (types and functions) and every function they reach, collecting
errors in the state. Functions already in `fnSeen` are skipped. -/
def lowerRoots (roots : Array Name) (exported : Name → Bool) : M Unit := do
  let env ← getEnv
  -- (only what these roots queue: an earlier call lowered the rest)
  let start := (← get).fnQueue.size
  for n in roots do
    match env.find? n with
    | some (.inductInfo _) =>
      try lowerTy.ensureType n
      catch e =>
        let msg ← errorText e
        modify fun s => { s with errors := s.errors.push { decl := n, msg, loc := none } }
    | _ => ensureFn n
  drainQueue start exported

/-- Lower the functions deciding the invariants of the lowered types
(`ctorChecks`). One that cannot be lowered is no error of the program: its
type's codec cannot check it (`IR.codecErrors`), and nothing it queued is kept. -/
def lowerChecks : M Unit := do
  for n in (← get).typeOrder do
    let some info := (← get).types[n]? | continue
    if info.invariants.isEmpty then continue
    let mut invs := []
    for inv in info.invariants do
      let .ok (f, _) := inv.check | invs := invs ++ [inv]; continue
      let saved ← get
      ensureFn f
      drainQueue saved.fnQueue.size (fun _ => false)
      if let some e := (← get).errors[saved.errors.size]? then
        set saved
        invs := invs ++ [{ inv with check := .error s!"leanto cannot translate `decide` of it: {e.msg}" }]
      else
        invs := invs ++ [inv]
    modify fun s => { s with types := s.types.insert n { info with invariants := invs } }

/-- Strongly connected components of a graph on `0 … n-1` (Tarjan), each in
increasing order. -/
partial def sccs (n : Nat) (succ : Nat → List Nat) : Array (Array Nat) := Id.run do
  let mut index : Array (Option Nat) := Array.replicate n none
  let mut low : Array Nat := Array.replicate n 0
  let mut onStack : Array Bool := Array.replicate n false
  let mut stack : Array Nat := #[]
  let mut out : Array (Array Nat) := #[]
  let mut next := 0
  for root in [0:n] do
    if index[root]!.isSome then continue
    -- an explicit stack of (node, successors left)
    let mut work : Array (Nat × List Nat) := #[(root, succ root)]
    index := index.set! root (some next); low := low.set! root next; next := next + 1
    stack := stack.push root; onStack := onStack.set! root true
    while !work.isEmpty do
      let (v, todo) := work.back!
      match todo with
      | w :: rest =>
        work := work.pop.push (v, rest)
        match index[w]! with
        | none =>
          index := index.set! w (some next); low := low.set! w next; next := next + 1
          stack := stack.push w; onStack := onStack.set! w true
          work := work.push (w, succ w)
        | some iw => if onStack[w]! then low := low.set! v (min low[v]! iw)
      | [] =>
        work := work.pop
        if let some (u, _) := work.back? then low := low.set! u (min low[u]! low[v]!)
        if low[v]! == index[v]!.get! then
          let mut comp := #[]
          let mut done := false
          while !done do
            let w := stack.back!
            stack := stack.pop
            onStack := onStack.set! w false
            comp := comp.push w
            done := w == v
          out := out.push (comp.qsort (· < ·))
  return out

/-- Tree and mutual recursion as loops (Leanto/Machine.lean): each group of
functions that call one another, when it may recurse deeply. -/
def machinePass : M Unit := do
  let s ← get
  let fns := s.fns
  let idx : Std.HashMap Name Nat := fns.zipIdx.foldl (fun m (f, i) => m.insert f.name i) {}
  let plainOf (f : IR.FnDecl) : List IR.Stmt × Std.HashMap String Ty :=
    (s.plain[f.name]?).getD (f.body, {})
  let succ (i : Nat) : List Nat :=
    ((irCalls (plainOf fns[i]!).1).toList.filterMap (idx[·]?)).mergeSort (· ≤ ·)
  -- types that contain themselves (through fields, lists, options …)
  let fieldNames (n : Name) : List Name :=
    match s.types[n]? with | some t => t.decl.fieldTys.flatMap IR.Ty.names | none => []
  let recursive (n : Name) : Bool := Id.run do
    let mut seen : NameSet := {}
    let mut todo := fieldNames n
    while !todo.isEmpty do
      let m := todo.head!
      todo := todo.tail!
      if m == n then return true
      if seen.contains m then continue
      seen := seen.insert m
      todo := fieldNames m ++ todo
    return false
  let mayBeDeep (f : IR.FnDecl) : Bool := f.params.any fun (_, t) => t.names.any recursive
  let mut out := fns
  let mut extra : Array IR.FnDecl := #[]
  for comp in sccs fns.size succ do
    let group := comp.map (fns[·]!)
    let isM (g : Name) := group.any (·.name == g)
    let take ← match comp.toList with
      | [i] =>
        let f := fns[i]!
        let (plain, _) := plainOf f
        -- still calling itself after `Unrecurse` (a lambda's call keeps it, below)
        if (IR.selfCallsBlock f.name f.body).getD 1 == 0 || !(succ i).contains i then pure false
        else
          -- tree recursion only over a recursive type: over numbers alone
          -- (`fib`) it is exponential, so never deep
          pure ((IR.Machine.pathCalls isM plain).getD 0 ≤ 1 || mayBeDeep f)
      | _ => pure true
    if !take then continue
    let members := group.map fun f =>
      let (body, tys) := plainOf f
      ({ name := f.name, typeParams := f.typeParams, params := f.params, ret := f.ret, body, tys } : IR.Machine.Member)
    if let some outs := IR.Machine.transform members then
      for (i, o) in comp.toList.zip outs.toList do
        let f := out[i]!
        out := out.set! i { f with body := o.body }
        if let some (loop, depth, recBody) := o.hybrid then
          extra := extra.push { f with name := f.name.str "loop", body := loop, exported := false }
          extra := extra.push { f with name := f.name.str "rec", body := recBody, exported := false,
                                       params := f.params ++ [(depth, .index)] }
  set { (← get) with fns := out ++ extra }

/-- The module a declaration is generated into: its own Lean module, or
`Lean`, one module for everything from Lean's library (`Init`, `Std`, `Lean`)
and leanto's own helpers (`Leanto`), rather than one file per library module. -/
def libraryModule (env : Environment) (n : Name) : Name :=
  let m := moduleOf env n
  if [`Init, `Std, `Lean, `Leanto].contains m.getRoot then `Lean else m

/-! ## Host traits of user types (Rust, audit/rs R8)

The Rust backend derives `PartialEq`, `Ord` and `Hash` field by field. A Lean
type with a hand-written `BEq`, `Ord` or `Hashable` instance means something
else by `==`, `compare` and `hash`: for each generated user type, find its
instances, tell derived ones from hand-written ones, and lower the
hand-written ones so that the Rust backend implements the traits by calling
them (`IR.Module.traitImpls`). -/

def stripLambdas : Expr → Expr
  | .lam _ _ b _ => stripLambdas b
  | e => e

/-- Is `inst`, an instance of a class at a user type, what `deriving` built,
or a library instance (`instBEqOfDecidableEq`, from `deriving DecidableEq`)?
A deriving handler puts the body in an auxiliary function named after the
instance (`instBEqT.beq`; `beqT✝` in older Lean) whose parameters have
hygienic names; a hand-written instance's field is a lambda, a user
function, or another instance. -/
def isDerivedInstance (env : Environment) (inst : Expr) : Bool := Id.run do
  let some c := inst.getAppFn.constName? | return false
  if !isUserModule env c then return true
  let some v := (env.find? c).bind (·.value?) | return false
  let some aux := (stripLambdas v).getAppArgs.back?.bind (·.getAppFn.constName?) | return false
  if aux.hasMacroScopes then return true
  if aux.getPrefix != c then return false
  match (env.find? aux).bind (·.value?) with
  | some (.lam x _ _ _) => x.hasMacroScopes
  | some _ => true  -- `instInhabitedT.default`: a value
  -- a `partial` body with no value: the handlers' code for recursive and
  -- mutual types (`instOrdT.ord`, `instBEqT.beq_1`)
  | none => true

/-- The classes host traits follow, with the names `IR.Module.traitImpls` uses. -/
def traitClasses : List (Name × String) :=
  [(``BEq, "BEq"), (``Ord, "Ord"), (``Hashable, "Hashable"), (``Inhabited, "Inhabited")]

/-- The user (not derived) instances of the classes of `traitClasses` at a
generic user type, by (type, class): found by their declared types, since
`synthInstance` needs the type's arguments. -/
def genericUserInstances : MetaM (Std.HashMap (Name × Name) Name) := do
  let env ← getEnv
  let mut out := {}
  for (n, _) in (Meta.instanceExtension.getState env).instanceNames.toList do
    if !isUserModule env n then continue
    let some ci := env.find? n | continue
    let concl ← Meta.forallTelescopeReducing ci.type fun _ b => pure b
    let some (cls, _) := traitClasses.find? (concl.isAppOfArity ·.1 1) | continue
    let some t := concl.appArg!.getAppFn.constName? | continue
    if !isDerivedInstance env (mkConst n) then out := out.insert (t, cls) n
  return out

/-- How each user type in `types` gets its host traits (`IR.Module.traitImpls`),
lowering the hand-written instances it calls (one that does not lower is not
called, and its trait is left out).

* `BEq`: hand-written and not equality by value (`nonValueBEq?`): `PartialEq`
  calls it.
* `Ord`: hand-written, or derived over a hand-written `BEq`: `Ord` calls it
  when a `Std.LawfulBEqOrd` instance (or `Std.LawfulEqOrd`, with `LawfulBEq`
  if `BEq` is hand-written) proves `compare` agrees with `==`, as Rust's
  `Ord` must; otherwise there is no `Ord` (`(t, "Ord", none)`) and
  `(t, "Compare", some f)` gives the host Lean's `compare` as a function.
  With a hand-written `BEq` and no `Ord`, no `Ord`.
* `Hashable`: only with a hand-written `BEq` (with a structural `==`, the
  derived `Hash` agrees with it, which is all `Hash` promises): a
  hand-written one is called, none means no `Hash`.
* `Inhabited`: derived or hand-written: `Default` returns its value.

Generic types (whose instances take their parameters' instances) leave out
every trait a hand-written instance would define. -/
def traitImpls (types : List Name) (exported : Name → Bool) :
    M (List (Name × String × Option Name)) := do
  let env ← getEnv
  let generic ← Meta.MetaM.run' genericUserInstances
  let mut out := []
  for t in types do
    if !isUserModule env t || isClass env t then continue
    let some (.inductInfo iv) := env.find? t | continue
    if iv.numIndices != 0 then continue
    if iv.numParams != 0 then
      let user (c : Name) := generic.contains (t, c)
      if user ``BEq then out := out ++ [(t, "BEq", none)]
      if user ``Ord then out := out ++ [(t, "Ord", none)]
      if user ``Hashable then out := out ++ [(t, "Hashable", none)]
      continue
    let ty := mkConst t (iv.levelParams.map mkLevelParam)
    -- per class: `none` absent, `some (inst, user)`
    let find (c : Name) : M (Option (Expr × Bool)) := do
      let inst? ← Meta.MetaM.run' do
        try some <$> (instantiateMVars (← Meta.synthInstance (← Meta.mkAppM c #[ty])))
        catch _ => pure none
      let some inst := inst? | return none
      let user := !isDerivedInstance env inst && (c != ``BEq ||
        (← Meta.MetaM.run' (try nonValueBEq? ty inst catch _ => pure (some inst))).isSome)
      return some (inst, user)
    let lower (inst : Expr) : M (Option Name) := do
      let some c := inst.constName? | return none
      let saved ← get
      lowerRoots #[c] exported
      if (← get).errors.size > saved.errors.size then
        set saved
        return none
      return some c
    let beq ← find ``BEq
    let beqUser := (beq.map (·.2)).getD false
    if let some (i, true) := beq then out := out ++ [(t, "BEq", ← lower i)]
    -- Rust's `Ord` must agree with `==`: Lean's `compare` is `Ord` only when
    -- a `LawfulBEqOrd` (or `LawfulEqOrd`, with an `==` that is `=`)
    -- instance says so; otherwise only `lean_compare` calls it
    let has (c : Name) (instArgs : Nat) : M Bool := Meta.MetaM.run' do
      try
        let _ ← Meta.synthInstance (← Meta.mkAppOptM c (#[some ty] ++ Array.replicate instArgs none))
        pure true
      catch _ => pure false
    let lawful : M Bool := do
      if beq.isSome && (← has ``Std.LawfulBEqOrd 2) then return true
      if !(← has ``Std.LawfulEqOrd 1) then return false
      return !beqUser || (← has ``LawfulBEq 1)
    match ← find ``Ord with
    | some (i, user) =>
      -- a derived `compare` with a structural `==` is the derived `Ord`
      if user || beqUser then
        let ok ← lawful
        if user || !ok then
          match ← lower i with
          | some f =>
            if ok then out := out ++ [(t, "Ord", some f)]
            else out := out ++ [(t, "Ord", none), (t, "Compare", some f)]
          | none => out := out ++ [(t, "Ord", none)]
    | none => if beqUser then out := out ++ [(t, "Ord", none)]
    if beqUser then
      match ← find ``Hashable with
      | some (i, true) => out := out ++ [(t, "Hashable", ← lower i)]
      | some (_, false) => pure ()
      | none => out := out ++ [(t, "Hashable", none)]
    -- derived or hand-written: `Default` returns Lean's `default` (a derived
    -- one was left out, samples/Rust friction 3)
    if let some (i, _) ← find ``Inhabited then
      if let some f ← lower i then out := out ++ [(t, "Inhabited", some f)]
  return out

end Leanto.Lower
