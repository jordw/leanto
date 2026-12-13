import Leanto.Lower.Expr
import Leanto.Machine
import Leanto.Lower.Inline

/-!
# Lowering: queue driver, `Machine` pass, decoder checks and host traits

Queue driver (`drainQueue`, `lowerRoots`), decoder invariant lowering
(`lowerChecks`), tree and mutual recursion off the host stack (`machinePass`),
module ownership (`moduleOf`, `libraryModule`), and Rust's host traits
(`traitImpls`). Part of `Leanto.Lower` (`Leanto/Lower.lean`).
-/

namespace Leanto.Lower

open Lean Meta
open Leanto.IR (Ty Stmt FnDecl TypeDecl SourceLoc)

/-- For a boxed copy `f._boxed.<types>` or `T._boxed.<types>`, the original
declaration `f` or `T`. -/
def boxedBase? (n : Name) : Option Name := do
  let cs := n.components
  let i ← cs.findIdx? (· == `_boxed)
  guard (i > 0)
  return (cs.take i).foldl (· ++ ·) .anonymous

/-- The source file and position of `n`, unwrapping `_boxed` copies. -/
def resolveSourceLoc? (n : Name) : CoreM (Option SourceLoc) := do
  sourceLoc? ((boxedBase? n).getD n)

/-- Whether `s` is a generated helper suffix (`loop`, `loop2`, …, or `rec`). -/
def isHelperSuffix (s : String) : Bool :=
  s == "loop" || s == "rec" || (s.startsWith "loop" && s.length > 4 && (s.drop 4).all Char.isDigit)

/-- The module that defines `n` (handling `Machine` / `Do`'s `.loop*`/`.rec`, `_boxed`
copies, and `ctorChecks`'s `T.<field>_ok` / `T.ctor.<field>_ok`). -/
partial def moduleOf (env : Environment) (n : Name) : Name :=
  match n with
  -- `f.loop*` and `f.rec` (Leanto/Machine.lean, Leanto/Lower/Do.lean) are where `f` is
  | .str p s =>
    if isHelperSuffix s && (env.find? n).isNone then moduleOf env p else byName
  | _ => byName
where
  byName : Name :=
    match boxedBase? n with
    | some g => moduleOf env g
    | none =>
      match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none =>
        -- a function leanto added (`ctorChecks`: `T.<field>_ok`): its type's
        match n with
        | .str p _ => if !p.isAnonymous && (env.getModuleIdxFor? p).isSome then moduleOf env p else env.mainModule
        | _ => env.mainModule

/-- The module a declaration is generated into: its own Lean module, or
`Lean`, one module for everything from Lean's library (`Init`, `Std`, `Lean`)
and leanto's own helpers (`Leanto`), rather than one file per library module. -/
def libraryModule (env : Environment) (n : Name) : Name :=
  let m := moduleOf env n
  if [`Init, `Std, `Lean, `Leanto].contains m.getRoot then `Lean else m

/-- An error's message on one line per paragraph (no wrapping at 120 columns). -/
def errorText (e : Exception) : CoreM String := do
  return (← e.toMessageData.format).pretty 100000

/-- For an error inside a library function: the chain of callers that led to it,
nearest first, stopping at the first user declaration. Empty when `start` is
already in a user module. -/
def viaChain (env : Environment) (usedBy : NameMap Name) (start : Name) : List Name := Id.run do
  let mut out : List Name := []
  let mut cur := start
  let mut seen : NameSet := {}
  while !isUserModule env ((boxedBase? cur).getD cur) && !seen.contains cur do
    seen := seen.insert cur
    match usedBy.find? cur with
    | some p =>
      out := out ++ [p]
      cur := p
    | none => break
  return out

/-- Lower the queued functions from index `start` on (and what they queue). -/
def drainQueue (start : Nat) (exported : Name → Bool) : M Unit := do
  let env ← getEnv
  let mut i := start
  while i < (← get).fnQueue.size do
    let n := (← get).fnQueue[i]!
    i := i + 1
    if (← get).skip n then continue
    let savedTrusted := (← get).trusted
    try
      let f ← lowerFn n (exported n)
      modify fun s => { s with fns := s.fns.push f }
    catch e =>
      let via := viaChain env (← get).usedBy n
      let loc ← resolveSourceLoc? (via.getLast?.getD n)
      let msg ← errorText e
      modify fun s => { s with trusted := savedTrusted, errors := s.errors.push { decl := n, msg, loc, via } }

/-- Lower `roots` (types and functions) and every function they reach, collecting
errors in the state. Functions already in `fnSeen` are skipped. -/
def lowerRoots (roots : Array Name) (exported : Name → Bool) : M Unit := do
  let env ← getEnv
  let start := (← get).fnQueue.size
  for n in roots do
    match env.find? n with
    | some (.inductInfo _) =>
      try let _ ← ensureType n
      catch e =>
        let msg ← errorText e
        let loc ← resolveSourceLoc? n
        modify fun s => { s with errors := s.errors.push { decl := n, msg, loc } }
    | _ => queueFn n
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
      queueFn f
      drainQueue saved.fnQueue.size (fun _ => false)
      if let some e := (← get).errors[saved.errors.size]? then
        set saved
        invs := invs ++ [{ inv with check := .error s!"leanto cannot translate `decide` of it: {e.msg}" }]
      else
        invs := invs ++ [inv]
    modify fun s => { s with types := s.types.insert n { info with invariants := invs } }

/-! ## Tree and mutual recursion (`Leanto.Machine`) -/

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

/-- `leanto dump-ir --plain` (proofs-0.8 M0): the bodies `machinePass` reads
(`plainOf`: the body before `Unrecurse` and `Machine`, with loops compiled to
self-calls where `Lower/Expr.lean` kept a plain copy), in place of the final
ones. Nothing else changes: the passes after `machinePass` still run. -/
def plainPass : M Unit := do
  let s ← get
  let fns := s.fns.map fun f => { f with body := ((s.plain[f.name]?).getD (f.body, {})).1 }
  set { s with fns := fns }

/-! ## Host traits of user types (Rust, audit/rs R8)

The Rust backend derives `PartialEq`, `Ord` and `Hash` field by field. A Lean
type with a hand-written `BEq`, `Ord` or `Hashable` instance means something
else by `==`, `compare` and `hash`: for each generated user type, find its
instances, tell derived ones from hand-written ones, and lower the
hand-written ones so that the Rust backend implements the traits by calling
them (`IR.Module.traitImpls`). -/

private def traitMapKeyTypes : List Name :=
  [``Nat, ``Int, ``String, ``Char, ``Bool, ``UInt8, ``UInt16, ``UInt32, ``UInt64,
   ``Int8, ``Int16, ``Int32, ``Int64, ``ISize,
   ``Leanto.Nat53, ``Leanto.Int53]

/-- Is `inst : BEq k` equality by value? If not, return the instance to blame. -/
private partial def traitNonValueBEq? (k inst : Expr) (fuel : Nat := 8) : MetaM (Option Expr) := do
  let inst ← instantiateMVars inst
  let env ← getEnv
  let fuel' ← match fuel with | 0 => return some inst | f + 1 => pure f
  let some c := inst.getAppFn.constName? |
    if inst.hasFVar && !k.hasFVar then
      traitNonValueBEq? k (← Meta.synthInstance (← Meta.mkAppM ``BEq #[k])) fuel'
    else return some inst
  if c == ``instBEqOfDecidableEq then return none
  if c == ``Leanto.Nat53.instBEq || c == ``Leanto.Int53.instBEq then return none
  let some kn := k.getAppFn.constName? | return some inst
  if traitMapKeyTypes.contains kn then
    return if isUserModule env c || c == ``BEq.mk then some inst else none
  if kn == ``Prod then
    let #[a, b] := k.getAppArgs | return some inst
    let #[_, _, ia, ib] := inst.getAppArgs | return some inst
    unless c == ``instBEqProd do return some inst
    if let some bad ← traitNonValueBEq? a ia fuel' then return some bad
    return ← traitNonValueBEq? b ib fuel'
  match env.find? kn with
  | some (.defnInfo dv) =>
    traitNonValueBEq? (dv.value.instantiateLevelParams dv.levelParams k.getAppFn.constLevels!) inst fuel'
  | some (.inductInfo iv) =>
    let beq (x y : Expr) : MetaM Expr := Meta.mkAppOptM ``BEq.beq #[k, inst, x, y]
    let us := k.getAppFn.constLevels!
    try
      if iv.ctors.length == 1 then
        let ctor := iv.ctors.head!
        let cv ← getConstInfoCtor ctor
        let cty := cv.type.instantiateLevelParams cv.levelParams us
        Meta.forallTelescope cty fun as _ => Meta.forallTelescope cty fun bs _ => do
          let mut eqs := #[]
          for a in as, b in bs do
            let t ← Meta.inferType a
            let i ← Meta.synthInstance (← Meta.mkAppM ``BEq #[t])
            if let some bad ← traitNonValueBEq? t i fuel' then return some bad
            eqs := eqs.push (← Meta.mkAppOptM ``BEq.beq #[t, i, a, b])
          let rhs := match eqs.back? with
            | none => mkConst ``Bool.true
            | some last => eqs.pop.foldr (fun e acc => mkApp2 (mkConst ``and) e acc) last
          let ok ← Meta.isDefEq (← beq (mkAppN (mkConst ctor us) as) (mkAppN (mkConst ctor us) bs)) rhs
          return if ok then none else some inst
      else
        let cs := iv.ctors.toArray.map (mkConst · us)
        for ci in cs, i in [0:cs.size] do
          for cj in cs, j in [0:cs.size] do
            unless ← Meta.isDefEq (← beq ci cj) (toExpr (i == j)) do return some inst
        return none
    catch _ => return some inst
  | _ => return some inst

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

* `BEq`: hand-written and not equality by value (`traitNonValueBEq?`):
  `PartialEq` calls it.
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
        (← Meta.MetaM.run' (try traitNonValueBEq? ty inst catch _ => pure (some inst))).isSome)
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
    -- derived or hand-written: `Default` returns Lean's `default`
    if let some (i, _) ← find ``Inhabited then
      if let some f ← lower i then out := out ++ [(t, "Inhabited", some f)]
  return out

end Leanto.Lower
