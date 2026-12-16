import Lean
import Leanto.Attr
import Leanto.Lower.Basic
import Leanto.Workflow

/-!
# The provable subset (docs/provable-subset.md)

Which exported functions leanto *means* to prove: a rule about the Lean source,
so a user can predict it by reading their code. A function is in when its own
signature and body follow the rules, and every function of the user's code it
calls is in too.

The check reads the elaborated environment, not the lowered IR: the facts the
rules are about are the source's (a type parameter, an instance argument, a
parameter of function type, `partial`, `@[implemented_by]`, the monad a `do`
block runs in, `USize`), and lowering erases or rewrites most of them (it
drops instance arguments, monomorphizes at `Option`, eta-expands, turns loops
into helpers). Bodies are read as lowering reads them: from the unfold
equation (`getUnfoldEqnFor?`), so a recursive function's body calls itself
by name, not through `WellFounded.fix` or `brecOn`.

It is pure in the sense that matters: a `MetaM` computation over the
environment, with no IO; it changes nothing in what `gen` writes, and no label
or `--require-proved` decision reads it.

Two kinds of reason take a function out: *by design* (outside what leanto
means to prove: generic code, functions as values, effects, `partial`), and
*not supported yet* (constructs `gen` always refuses today, such as `while`
and `StateM`; they move in when lowering supports them). Each is one entry of
`outConsts` or `Rule`, so a decision is a one-line change.
-/

namespace Leanto.Subset

open Lean Meta

/-- Why a declaration is outside the subset, at the declaration itself. -/
structure Local where
  /-- A short name for the construct (the measurement's table groups by it). -/
  kind : String
  /-- What, in this declaration, is the construct. -/
  what : String
  /-- What to write instead. -/
  instead : String
  /-- `false`: by design; `true`: not supported yet (`gen` refuses it today). -/
  notYet : Bool := false
  deriving Inhabited, BEq, Repr

/-- The verdict on one declaration. -/
inductive Verdict where
  | inSubset
  /-- Out: the declaration `root` (the function itself, or the callee or type
  the cause is in) at `loc`, the cause, and the chain of callees from the
  function to `root` (empty when `root` is the function). -/
  | out (root : Name) (loc : Option IR.SourceLoc) (cause : Local) (via : List Name)
  deriving Inhabited

def Verdict.isIn : Verdict → Bool
  | .inSubset => true
  | .out .. => false

/-- A name as the user wrote it (a `private` one without its prefix). -/
def userName (n : Name) : String := ((privateToUserName? n).getD n).toString

def locText : Option IR.SourceLoc → String
  | some l => s!"{l.file}:{l.line}:{l.col}: "
  | none => ""

/-- One line: `outside the provable subset: <where>: <what> (<kind>): <instead>`,
through the callee when the cause is in one. -/
def Verdict.reason : Verdict → String
  | .inSubset => "in the provable subset"
  | .out _ loc c via =>
    let tag := if c.notYet then "not supported yet" else c.kind
    let here := s!"{locText loc}{c.what} ({tag}): {c.instead}"
    match via with
    | [] => here
    | _ => s!"calls {" → ".intercalate (via.map userName)}, which is outside the provable subset: {here}"

/-- The root cause's kind, for counting (`via` callees counted apart). -/
def Verdict.kind : Verdict → String
  | .inSubset => "in"
  | .out _ _ c _ => if c.notYet then s!"{c.kind} (not supported yet)" else c.kind

/-! ## Rules -/

/-- Code the user owns: not Lean's library, nor leanto's own. -/
def isUserCode (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => true
  | some idx =>
    let root := env.header.moduleNames[idx.toNat]!.getRoot
    !(root == `Init || root == `Std || root == `Lean || root == `Lake || root == `Leanto)

/-- Library types without parameters that are in. -/
def scalarTypes : List Name :=
  [``Nat, ``Int, ``UInt8, ``UInt16, ``UInt32, ``UInt64, ``Int8, ``Int16, ``Int32, ``Int64,
   ``Float, ``Bool, ``String, ``Char, ``Unit, ``PUnit, ``Ordering, ``ByteArray,
   ``Leanto.Nat53, ``Leanto.Int53]

/-- Library type formers that are in, at in-types; the argument positions
that are types to check (the others are values, instances or orderings). -/
def containerTypes : List (Name × List Nat) :=
  [(``Option, [0]), (``Except, [0, 1]), (``Prod, [0, 1]), (``List, [0]), (``Array, [0]),
   (``Std.HashMap, [0, 1]), (``Std.TreeMap, [0, 1]), (``Std.HashSet, [0]), (``Std.TreeSet, [0]),
   (``Fin, []), (``Vector, [0]), (``Subtype, [0]), (``Id, [0]), (``Leanto.Step, [0, 1, 2]), (``Decidable, []),
   (``String.Pos, []), (``String.Pos.Raw, []), (``Leanto.Workflow, [0, 1, 2, 3, 4])]

/-- Library constants that take a function out wherever they appear, with why. -/
def outConsts : List (Name × Local) :=
  let usize := { kind := "USize/ISize", what := "", instead := "use UInt64 or Int64: USize and ISize have the platform's width" : Local }
  let eff := { kind := "effects", what := "", instead := "keep effects in the host; pass their results in as arguments" : Local }
  let subarray : Local := { kind := "Subarray", notYet := true, what := "", instead := "use `arr.extract a b`, or loop over the index range" }
  let monad := { kind := "monad", what := "", instead := "use Id, Option or Except ε; thread a state as a parameter and return `Except ε (α × σ)` or `α × σ`" : Local }
  [(``USize, usize), (``ISize, usize),
   (``IO, eff), (``EIO, eff), (``BaseIO, eff), (``ST, eff), (``EST, eff), (``EStateM, eff),
   (``IO.Ref, eff), (``ST.Ref, eff), (``Task, eff), (``Thunk, eff), (``FloatArray, eff),
   (``Float32, { kind := "Float32", what := "", instead := "use Float (binary64)" }),
   (``ReaderT, monad), (``ExceptT, monad), (``OptionT, monad), (``StateRefT', monad),
   (``ExceptCpsT, monad), (``StateCpsT, monad),
   -- not supported yet: gen refuses these today (docs/provable-subset.md)
   (``StateT, { monad with kind := "StateM", notYet := true, instead := "write `σ → α × σ` (or `σ → Except ε (α × σ)`): leanto's do-notation knows Id, Option and Except" }),
   (``StateM, { monad with kind := "StateM", notYet := true, instead := "write `σ → α × σ` (or `σ → Except ε (α × σ)`): leanto's do-notation knows Id, Option and Except" }),
   (``Lean.Loop, { kind := "while loop", notYet := true, what := "", instead := "loop with `for` over a range with a bound, or recurse with `termination_by`" }),
   (``Subarray, subarray), (``Array.toSubarray, subarray)]

/-- What the user calls a constant in a message. -/
def describe (c : Name) : String :=
  if c == ``Lean.Loop then "a `while` or `repeat` loop (Lean.Loop)"
  else if c == ``StateT || c == ``StateM then "StateM/StateT"
  else c.toString

/-- A user declaration that is not a callee in its own right: constructors,
recursors, matchers, projections, `noConfusion` and the like. -/
def isPlumbing (env : Environment) (c : Name) : Bool :=
  isAuxRecursor env c || isNoConfusion env c || (Match.Extension.getMatcherInfo? env c).isSome ||
    (env.getProjectionFnInfo? c).isSome || isRecCore env c ||
    (match env.find? c with
     | some (.ctorInfo _) | some (.recInfo _) | some (.thmInfo _) | some (.quotInfo _) | some (.inductInfo _) => true
     | _ => false) ||
    c.isInternalDetail && (c.components.any fun s => s == `proof_1 || s.toString.startsWith "proof_")

/-- What a declaration's check found: a cause at the declaration itself (the
first one), and the user declarations (functions and types) it depends on,
in order of appearance. -/
structure Found where
  local? : Option Local := none
  deps : Array Name := #[]

abbrev CheckM := StateT Found MetaM

def flag (l : Local) : CheckM Unit :=
  modify fun s => if s.local?.isNone then { s with local? := some l } else s

def dep (n : Name) : CheckM Unit :=
  modify fun s => if s.deps.contains n then s else { s with deps := s.deps.push n }

/-- Does `t`, a type in a data position, have a function type in it? Looks
through reducible definitions and the user's type aliases, and into the
type arguments of applications. -/
partial def fnTypeIn (t : Expr) (fuel : Nat := 64) : MetaM Bool := do
  if fuel == 0 then return false
  if t.hasLooseBVars then return t.find? (fun e => e.isForall) |>.isSome
  let t ← whnfR t
  match t with
  | .forallE .. => return !(← isProp t) && !(← whnfR (← inferType t)).isProp
  | .mdata _ e => fnTypeIn e (fuel - 1)
  | _ =>
    let some c := t.getAppFn.constName? | return false
    let env ← getEnv
    if isUserCode env c then
      if let some (.defnInfo dv) := env.find? c then
        let v := (dv.value.instantiateLevelParams dv.levelParams t.getAppFn.constLevels!).beta t.getAppArgs
        return ← fnTypeIn v (fuel - 1)
    -- into the subset's containers only: a library type of its own (an
    -- iterator, a searcher) is the library's business, used at concrete types
    let some (_, ps) := containerTypes.find? (·.1 == c) | return false
    for i in ps do
      if let some a := t.getAppArgs[i]? then
        if (← fnTypeIn a (fuel - 1)) then return true
    return false

/-- Check a type in a signature or a field (`what` says where it is).
Records the user types it names as dependencies. -/
partial def checkTy (what : String) (t : Expr) (fuel : Nat := 64) : CheckM Unit := do
  if fuel == 0 then return
  if (← isProp t) then return
  let t ← whnfR t
  match t with
  | .mdata _ e => checkTy what e (fuel - 1)
  | .forallE .. =>
    if ← isProp t then return
    flag { kind := "function value", what := s!"{what} is or holds a function ({← ppExpr t})",
           instead := "pass or store an inductive of the cases and a function that interprets it, or call the function by name" }
  | .sort .. => flag { kind := "type as a value", what := s!"{what} is a type", instead := "make the code concrete" }
  | .fvar .. => flag { kind := "type parameter", what := s!"{what} has a type variable ({← ppExpr t})", instead := "make it concrete" }
  | _ =>
    let some c := t.getAppFn.constName? |
      flag { kind := "type", what := s!"{what} has the type {← ppExpr t}", instead := "use a type of docs/provable-subset.md" }
    let args := t.getAppArgs
    let env ← getEnv
    if let some (_, l) := outConsts.find? (·.1 == c) then
      flag { l with what := s!"{what} uses {describe c}" }; return
    if scalarTypes.contains c then return
    if let some (_, ps) := containerTypes.find? (·.1 == c) then
      for i in ps do
        if let some a := args[i]? then checkTy what a (fuel - 1)
      return
    if isUserCode env c then
      match env.find? c with
      | some (.inductInfo _) => dep c
      | some (.defnInfo dv) =>
        checkTy what ((dv.value.instantiateLevelParams dv.levelParams t.getAppFn.constLevels!).beta args) (fuel - 1)
      | _ => flag { kind := "type", what := s!"{what} has the type {c}", instead := "use a type of docs/provable-subset.md" }
      return
    flag { kind := "library type", what := s!"{what} has the library type {c}",
           instead := "use a type of docs/provable-subset.md (numbers, Bool, String, Char, Option, Except, pairs, List, Array, the maps and sets, your own types)" }

/-- How many arguments `c` takes before its result (its type's binders, as written). -/
def arity (c : Name) : MetaM Nat := do
  let some ci := (← getEnv).find? c | return 0
  return ci.type.getForallBinderNames.length

/-- Walk a body: library constants that are out, user callees, user types
built or taken apart, and library calls whose result holds a function (a
function stored in data, returned, chosen by `if`, or folded over). Binders
are instantiated, so every subterm has a type. -/
partial def walk (self : Name) (e : Expr) : CheckM Unit := do
  match e with
  | .mdata _ b => walk self b
  | .lam n d b bi =>
    walkTy d
    withLocalDecl n bi d fun x => walk self (b.instantiate1 x)
  | .forallE n d b bi =>
    walkTy d
    withLocalDecl n bi d fun x => walk self (b.instantiate1 x)
  | .letE n t v b _ =>
    walkTy t
    walk self v
    withLetDecl n t v fun x => walk self (b.instantiate1 x)
  | .proj s _ b => user s; walk self b
  | .const c _ => constRef c
  | .app .. =>
    let f := e.getAppFn
    let args := e.getAppArgs
    if let some c := f.constName? then
      constRef c
      let env ← getEnv
      -- the matcher's motive: a `match` whose arms are functions
      if let some info := Match.Extension.getMatcherInfo? env c then
        if let some m := args[info.numParams]? then
          let fnArm ← try lambdaTelescope m fun _ body => fnTypeIn body catch _ => pure false
          if fnArm then
            flag { kind := "function value", what := "a `match` whose result is a function",
                   instead := "match inside the function instead, or return an inductive of the cases" }
      if !isUserCode env c && (Match.Extension.getMatcherInfo? env c).isNone then
        let n ← arity c
        if n ≤ args.size then
          let r ← try some <$> inferType (mkAppN f (args.extract 0 n)) catch _ => pure none
          if let some r := r then
            let r ← instantiateMVars r
            unless (← isProp r) || (← whnfR r).isSort || (← isClass? r).isSome do
              if (← fnTypeIn r) then
                flag { kind := "function value",
                       what := s!"{c} gives a value of type {← ppExpr r}, which holds a function (stored, returned, chosen or folded)",
                       instead := "use an inductive of the cases and a function that interprets it" }
    else walk self f
    for a in args do walk self a
  | _ => pure ()
where
  walkTy (t : Expr) : CheckM Unit := do
    -- only the out constants are looked for in a binder's type
    for c in t.getUsedConstants do
      if let some (_, l) := outConsts.find? (·.1 == c) then
        flag { l with what := s!"uses {describe c}" }
  user (s : Name) : CheckM Unit := do
    if isUserCode (← getEnv) s && !isClass (← getEnv) s then dep s
  constRef (c : Name) : CheckM Unit := do
    let env ← getEnv
    if c == ``sorryAx then
      flag { kind := "sorry", what := "uses `sorry`", instead := "prove it" }
    if let some (_, l) := outConsts.find? (·.1 == c) then
      flag { l with what := s!"uses {describe c}" }
    -- library operations on USize/ISize, Lean.Loop, ...
    if let .str p _ := c then
      if let some (_, l) := outConsts.find? (·.1 == p) then
        if !isUserCode env c then flag { l with what := s!"uses {describe p} ({c})" }
    unless isUserCode env c do return
    if c == self then return
    match env.find? c with
    | some (.ctorInfo cv) => if !isClass env cv.induct then dep cv.induct
    | some (.inductInfo _) => if !isClass env c then dep c
    | _ =>
      if let some info := env.getProjectionFnInfo? c then
        if let some (.ctorInfo cv) := env.find? info.ctorName then
          if !isClass env cv.induct then dep cv.induct
        return
      -- a type alias (`abbrev Money := Int`): judged where it is a type
      if let some ci := env.find? c then
        if ← forallTelescopeReducing ci.type fun _ r => return r.isSort then return
      if isPlumbing env c then
        -- `T.casesOn`, `T.rec`, `f.match_1`: the type they take apart
        if let .str p _ := c then
          if let some (.inductInfo _) := env.find? p then
            if !isClass env p then dep p
        return
      dep c

/-- The checks of one declaration, without its dependencies. -/
def checkLocal (c : Name) : MetaM Found := do
  let env ← getEnv
  let some ci := env.find? c | return {}
  let go : CheckM Unit := do
    if let some g := Compiler.implementedByAttr.getParam? env c then
      if !Leanto.Lower.leanGenerated env c g then
        flag { kind := "implemented_by", what := s!"`@[implemented_by {g}]`",
               instead := "remove the attribute: Lean runs one function and proofs see another" }
    if isExtern env c then
      flag { kind := "extern", what := "`@[extern]`", instead := "write the function in Lean" }
    match ci with
    | .opaqueInfo _ =>
      flag { kind := "partial/opaque", what := "a `partial def` or `opaque`",
             instead := "recurse on a smaller argument, add `termination_by`, or add a fuel parameter" }
    | .axiomInfo _ =>
      flag { kind := "axiom", what := "an axiom", instead := "define it" }
    | .inductInfo iv =>
      if iv.numIndices > 0 then
        flag { kind := "dependent type", what := s!"{c} is an indexed family", instead := "a field holding the value, and a check" }
      let ps ← forallBoundedTelescope iv.type iv.numParams fun xs _ => xs.mapM fun x => do
        let t ← inferType x
        return (← x.fvarId!.getUserName, (← whnfR t).isSort)
      if let some (n, _) := ps.find? (·.2) then
        flag { kind := "generic type", what := s!"{c} has the type parameter {n}", instead := "make it concrete: one type per element type you use" }
      else if let some (n, _) := ps[0]? then
        flag { kind := "dependent type", what := s!"{c} has the value parameter {n}", instead := "a field holding the value, and a check" }
      if ps.isEmpty then
        for ctor in iv.ctors do
          let cv ← getConstInfoCtor ctor
          forallTelescope cv.type fun xs _ => do
            for x in xs do
              let d ← x.fvarId!.getDecl
              checkTy s!"field {d.userName} of {ctor}" d.type
    | .defnInfo dv =>
      if dv.safety == .unsafe then
        flag { kind := "unsafe", what := "an `unsafe` definition", instead := "write it as an ordinary (safe) definition" }
      if dv.safety == .partial then
        flag { kind := "partial/opaque", what := "a `partial def`",
               instead := "recurse on a smaller argument, add `termination_by`, or add a fuel parameter" }
      let inst := (← isInstance c)
      -- the signature as written, before telescoping unfolds `IO`, `StateM`, ...
      for k in ci.type.getUsedConstants do
        if k == ``Subarray then
          flag { kind := "Subarray", what := "the signature has a Subarray", instead := "pass the `Array` and the bounds" }
        else if let some (_, l) := outConsts.find? (·.1 == k) then
          flag { l with what := s!"the signature uses {describe k}" }
      -- the signature, telescoped as lowering does (its arity)
      forallTelescopeReducing ci.type fun xs r => do
        for x in xs, i in [0:xs.size] do
          let d0 ← x.fvarId!.getDecl
          let d := if d0.userName.hasMacroScopes then d0.setUserName (Name.mkSimple s!"#{i + 1}") else d0
          let t ← whnfR d.type
          if t.isSort then
            flag { kind := "type parameter", what := s!"type parameter {d.userName}",
                   instead := "make it concrete: one copy per type you use" }
          else if d.binderInfo.isInstImplicit || (← isClass? t).isSome then
            if !(← isProp t) then
              flag { kind := "type-class parameter", what := s!"type-class parameter [{← ppExpr d.type}]",
                     instead := "make it concrete and call the instance you mean" }
          else
            checkTy s!"parameter {d.userName}" d.type
        -- an instance, or a named instance value (`def ciBEq : BEq Char := ...`)
        if !inst && (← isClass? r).isNone then checkTy "the result" r
      -- the body, as lowering reads it
      let body ← try
          match ← getUnfoldEqnFor? c with
          | some eqn =>
            let eci ← getConstInfo eqn
            forallTelescope eci.type fun ys eq => do
              match eq.eq? with
              | some (_, _, rhs) => mkLambdaFVars ys rhs
              | none => pure dv.value
          | none => pure dv.value
        catch _ => pure dv.value
      walk c body
    | _ => pure ()
  let ((), s) ← go.run {}
  return s

/-- The verdicts of `roots` and everything of the user's code they depend on.
A declaration is out when it is out itself, or when a dependency is; the
reason follows the first such dependency (in order of appearance) to its
root cause. -/
def verdicts (roots : Array Name) : MetaM (Array (Name × Verdict)) := do
  -- every reachable declaration's own findings
  let mut found : Std.HashMap Name Found := {}
  let mut todo := roots.toList
  while !todo.isEmpty do
    let c := todo.head!
    todo := todo.tail!
    if found.contains c then continue
    let f ← checkLocal c
    found := found.insert c f
    todo := todo ++ f.deps.toList.filter (!found.contains ·)
  -- out: a least fixed point, recording for each the dependency it is out by
  let mut by_ : Std.HashMap Name (Option Name) := {}
  for (c, f) in found.toList do
    if f.local?.isSome then by_ := by_.insert c none
  let mut changed := true
  while changed do
    changed := false
    for (c, f) in found.toList do
      if by_.contains c then continue
      if let some d := f.deps.find? (by_.contains ·) then
        by_ := by_.insert c (some d)
        changed := true
  let mut out := #[]
  for r in roots do
    if !by_.contains r then out := out.push (r, .inSubset); continue
    -- follow the chain to the root cause (the fixed point makes it acyclic:
    -- each link was added after the one it names)
    let mut cur := r
    let mut via : List Name := []
    for _ in [0:found.size + 1] do
      match by_[cur]? with
      | some (some d) => via := via ++ [d]; cur := d
      | _ => break
    let l := ((found[cur]?).bind (·.local?)).getD default
    let loc ← Leanto.Lower.sourceLoc? cur
    out := out.push (r, .out cur loc l via)
  return out

end Leanto.Subset
