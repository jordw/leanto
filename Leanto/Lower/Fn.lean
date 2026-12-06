import Leanto.Lower.Types

/-!
# Lowering: functions

The state of lowering one function (`FnCtx`, `FnState`, `FnM`), its
variables and their types, and instance calls (`instCall?`). Part of
`Leanto.Lower` (Leanto/Lower.lean).
-/

namespace Leanto.Lower

open Lean Compiler LCNF
open Leanto.IR (Ty Stmt Arm Field Ctor TypeDecl FnDecl SourceLoc Refine Invariant)

/-! ## Functions -/

structure FnCtx where
  self : Name
  /-- Value parameters of `self`, for self tail calls. -/
  selfParams : List String
  inLambda : Bool := false
  /-- Keep self tail calls as calls (a lambda captures a parameter). -/
  noLoop : Bool := false

structure FnState where
  names : Std.HashMap FVarId String := {}
  tys : Std.HashMap FVarId Ty := {}
  used : Std.HashSet String := {}
  erased : Std.HashSet FVarId := {}
  tyVars : Std.HashMap FVarId String := {}
  /-- Enclosing join points, innermost first. -/
  jps : List FVarId := []
  jpParams : Std.HashMap FVarId (List String) := {}
  /-- Join points lowered as local functions, by name. -/
  jpFns : Std.HashMap FVarId String := {}
  /-- Locals named after compiler temporaries (candidates for inlining). -/
  temps : Std.HashSet String := {}
  loops : Bool := false
  /-- Lets of the literal `0`, of `String.Pos.Raw.mk 0` and of `[]`: the
  arguments of the `String.splitOnAux s sep 0 0 0 []` that `splitOn`
  inlines to in a do-block's stored LCNF. -/
  zeros : Std.HashSet FVarId := {}
  /-- `let`s of `iterOps` whose order cannot matter (`orderFreeLets`). -/
  orderFree : Std.HashSet FVarId := {}
  zeroPos : Std.HashSet FVarId := {}
  /-- Lets of a slice's bounds in its string (`sl.startInclusive`,
  `sl.endExclusive`, their offsets): the slice and whether it is the end.
  Lean inlines `sl.utf8ByteSize` to the difference of the two, which is
  the size of its contents; anything else that reads them is rejected. -/
  sliceBounds : Std.HashMap FVarId (FVarId × Bool) := {}
  nils : Std.HashSet FVarId := {}
  /-- Lets of a natural-number literal. -/
  natLits : Std.HashMap FVarId Nat := {}
  /-- Lets of the constructor index of a value of an enum-like inductive
  (`T.ctorIdx a`, or `getObjTagNat a` where Lean inlined it): the type and
  the value. A derived `DecidableEq`/`BEq` compares two of these, or one and
  a literal, which `enumEq?` turns into the host's own `==`. -/
  enumIdx : Std.HashMap FVarId (Name × FVarId) := {}
  /-- In an instance at nullable type arguments (`instName`): its type
  parameters and the types they stand for. -/
  tySubst : Std.HashMap FVarId Expr := {}
  /-- The Lean names of type parameters (for messages). -/
  tyVarNames : Std.HashMap FVarId Name := {}
  /-- The values of the `let`s of `BEq` instances (`beqLets`). -/
  beqVals : Std.HashMap FVarId Expr := {}
  /-- The `USize`s that are a `for` loop's array index or size, `Nat`s
  (`loopIndexVars`); every other `USize` is a `UInt64`. -/
  natIdx : Std.HashSet FVarId := {}
  /-- Lets of a `USize` literal: a `Nat` literal where a loop index is
  wanted (`loopIndexArgs`), a `UInt64` elsewhere. Lean shares one literal
  between the two (`0` as the index and as a `USize` loop state). -/
  usizeLits : Std.HashMap FVarId Nat := {}
  /-- Lets of `xs.usize`, with `xs`: likewise shared (`loopIndexVars`). -/
  usizeArrs : Std.HashMap FVarId FVarId := {}

abbrev FnM := ReaderT FnCtx (StateRefT FnState M)

/-- Does `k` jump to join point `t` from inside the continuation of a join
point nested in it? Falling through to `t` would then run the nested one's
body first, so `t` must become a local function. -/
partial def jumpsPast (t : FVarId) (inner : Bool) : Code .pure → Bool
  | .let _ k | .fun _ k _ => jumpsPast t inner k
  -- a jump from the body of a join point that itself becomes a local
  -- function cannot fall through to `t` either
  | .jp d k => jumpsPast t (inner || jumpsPast d.fvarId false k) d.value || jumpsPast t true k
  | .jmp f _ => f == t && inner
  | .cases cs => cs.alts.any (jumpsPast t inner ·.getCode)
  | _ => false

def fresh (binder : Name) : FnM String := do
  let base := localBase binder
  let used := (← get).used
  let mut n := base
  let mut k := 2
  while used.contains n || Leanto.IR.reserved.contains n do
    n := s!"{base}{k}"
    k := k + 1
  modify fun s => { s with used := s.used.insert n }
  return n

def bind (id : FVarId) (binder : Name) (ty : Ty) : FnM String := do
  let n ← fresh binder
  modify fun s => { s with names := s.names.insert id n, tys := s.tys.insert id ty,
                           temps := if isTempBinder binder then s.temps.insert n else s.temps }
  return n

def slicePositionsError : MessageData :=
  m!"a `String.Slice`'s underlying string and its bounds in that string (`str`, `startInclusive`, `endExclusive`, `Slice.Pos.str`) are not supported: leanto represents a slice by its contents. Positions within the slice (`startPos`, `endPos`, `find?`, `Pos.get`, …) work, and `copy` gives the contents"

def varOf (id : FVarId) : FnM IR.Expr := do
  match (← get).names[id]? with
  | some n => return .var n
  | none =>
    if (← get).zeroPos.contains id then return .lit (.nat 0)
    if (← get).sliceBounds.contains id then throwError slicePositionsError
    throwError "internal: unbound variable"

/-- The generated name of a bound variable. -/
def nameOf (id : FVarId) : FnM String := do
  match (← get).names[id]? with
  | some n => return n
  | none =>
    if (← get).sliceBounds.contains id then throwError slicePositionsError
    throwError "internal: unbound variable"

def tyOf (id : FVarId) : FnM Ty := do
  match (← get).tys[id]? with
  | some t => return t
  | none => throwError "internal: untyped variable"

/-- `e` with the type parameters of an instance replaced by their types. -/
def substTy (e : Expr) : FnM Expr := do
  let sub := (← get).tySubst
  if sub.isEmpty then return e
  return e.replace fun | .fvar id => sub[id]? | _ => none

def ty (e : Expr) : FnM Ty := do
  lowerTy (← get).tyVars [] (← substTy e)

/-- The type of variable `id` of type `e`: a `for` loop's index is a `Nat`
(`FnState.natIdx`). -/
def varTy (id : FVarId) (e : Expr) : FnM Ty := do
  if (← get).natIdx.contains id then return .nat
  ty e

/-- Whether type argument `t` is nullable in TypeScript, Ruby and Python
(`Ty.nullable`): an `Option` of it boxes its value. -/
def nullableArg (t : Expr) : FnM Bool := do
  try return (← ty t).nullable catch _ => return false

/-- Primitive `op` for `n` applied to `args`, with a `_boxed` mark when the
type of `n` wraps a nullable type argument in `Option` (IR.lean, "Nested
`Option`"). -/
def boxedOp (n : Name) (args : Array (Arg .pure)) (op : String) : FnM String := do
  let some ci := (← getEnv).find? n | return op
  let mut boxed := #[]
  for i in (optionBVars ci.type).eraseDups do
    if let some (.type t _) := args[i]? then
      if ← nullableArg t then boxed := boxed.push (i, t)
  let some (_, t) := boxed[0]? | return op
  if boxAgnosticPrims.contains op then return op
  if op == "option_map" then
    let side := match boxed.any (·.1 == 0), boxed.any (·.1 == 1) with
      | true, true => "both" | true, false => "in" | _, _ => "out"
    return s!"option_map_boxed_{side}"
  if boxedPrims.contains op then return op ++ "_boxed"
  throwError "`{n}` with type argument `{t}` is not supported yet: its result would nest `Option`s"

/-- A short name for a type (`Option (Option Nat)` → `OptionOptionNat`). -/
partial def tyTag : Expr → String
  | .const ``PUnit _ => "Unit"
  | .const (.str _ s) _ => String.ofList (s.toList.filter Char.isAlphanum)
  | .app f a => tyTag f ++ tyTag a
  | .mdata _ e => tyTag e
  | _ => "T"

/-- How many `Option`s `t` nests at its head. -/
partial def optionDepth (t : Expr) : Nat :=
  match t.consumeMData with
  | .app (.const ``Option _) a => optionDepth a + 1
  | _ => 0

/-- The deepest `Option` nesting a copy is made at (`instCall?`). -/
def maxShapeDepth : Nat := 8

/-- The shape of nullable type `t`, which is all an instance at `t` depends
on (`instCall?`): its `Option`s down to a non-nullable type, which becomes a
hole (a fresh variable, pushed to `holes`): `Option (Option Nat)` →
`Option (Option T)`. `Unit`, or an alias of a nullable type, stays. -/
partial def nullableShape (t : Expr) (holes : Array FVarId) : FnM (Expr × Array FVarId) := do
  match t.consumeMData with
  | .app (.const ``Option us) a =>
    if ← nullableArg a then
      let (a', holes) ← nullableShape a holes
      return (.app (.const ``Option us) a', holes)
    let id ← mkFreshFVarId
    return (.app (.const ``Option us) (.fvar id), holes.push id)
  | _ => return (t, holes)

/-- The instance of generic function `n` that a call with `args` needs, when
a type argument is nullable (an `Option`, `Unit`): generic code does not box
an `Option` of its type parameter, so the call goes to a copy of `n` lowered
at the type's shape (`nullableShape`: `n._boxed.OptionT` for `Option Nat`
and for `Option β`), where such an `Option` boxes like any other nested one
(IR.lean, "Nested `Option`"). The other type arguments, and the shape's
holes, are type parameters of the copy. This is sound because generic code
only ever runs at non-nullable type arguments, every call at a nullable one
going to a copy: so a hole is never `null`, and in generic code over `β`,
`Option β` is `β | null` and an `Option` of it boxes. -/
def instCall? (n : Name) (args : Array (Arg .pure)) : FnM (Option Name) := do
  let mut key : Array (Option Expr) := #[]
  let mut any := false
  let mut holes : Array FVarId := #[]
  for a in args do
    let t? ← match a with
      | .type t _ => pure (some (← substTy t))
      | .fvar id => pure (← get).tySubst[id]?
      | _ => pure none
    match t? with
    | some t =>
      if ← nullableArg t then
        any := true
        let (sh, hs) ← nullableShape t holes
        holes := hs
        key := key.push (some sh)
      else key := key.push none
    | none => key := key.push none
  unless any do return none
  -- trailing positions without a type: not part of the key
  while key.back? == some none do key := key.pop
  -- polymorphic recursion (`f n (some a)` inside `f`) would need a copy at
  -- every depth
  if key.any (·.any (optionDepth · > maxShapeDepth)) then
    throwError "calling `{n}` with a type argument nesting more than {maxShapeDepth} `Option`s is not supported: in TypeScript, Ruby and Python each depth of nested `Option` needs its own copy of `{n}`, and a function that calls itself at a deeper `Option` (polymorphic recursion) would need one for every depth"
  -- The holes, and any type parameters of the caller left in the key (an
  -- alias of an `Option`), are type parameters of the copy, after its own:
  -- the key has them as loose bound variables, in order of first occurrence,
  -- so one copy serves every type of that shape.
  let fvs := key.foldl (fun acc t? => match t? with | some t => fvarsInOrder t acc | none => acc) #[]
  let st ← get
  let mut names := #[]
  for id in fvs do
    if holes.contains id then names := names.push `t
    else if st.tyVars.contains id then names := names.push (st.tyVarNames[id]?.getD `α)
    else throwError "calling `{n}` at a type that depends on a local value is not supported"
  -- universe levels are erased (`Option.{u_1} β` and `Option.{u_2} β` share)
  let eraseLevels (e : Expr) : Expr := e.replace fun
    | .const c us => some (.const c (us.map fun _ => Level.zero))
    | .sort _ => some (.sort Level.zero)
    | _ => none
  key := key.map (·.map fun t => eraseLevels (t.abstract (fvs.map Expr.fvar)))
  if let some m := (← getThe State).instNames[(n, key)]? then return some m
  -- (`lastOf._boxed.OptionT`)
  let named := names.map fun nm => Expr.const (Name.mkSimple (localBase nm).capitalize) []
  let tag := String.join (key.toList.filterMap (·.map fun t => tyTag (t.instantiateRev named)))
  let mut m := (n.str "_boxed").str tag
  let mut i := 2
  while (← getThe State).insts.contains m do
    m := (n.str "_boxed").str s!"{tag}{i}"
    i := i + 1
  modifyThe State fun s => { s with insts := s.insts.insert m (n, key),
                                    instNames := s.instNames.insert (n, key) m,
                                    instVars := s.instVars.insert m names }
  return some m

/-- Value arguments: drop type arguments, erased arguments and erased variables. -/
def valueArgs (args : Array (Arg .pure)) : FnM (List IR.Expr) := do
  let mut out := #[]
  for a in args do
    match a with
    | .fvar id =>
      -- a type parameter passed on (`f α x` in a specialisation over `Type u`)
      -- is a type argument, not a value
      let st ← get
      unless st.erased.contains id || st.tyVars.contains id do out := out.push (← varOf id)
    | _ => pure ()
  return out.toList

/-- The hypotheses of `n`'s declared type and its parameters of a refined
type (`Fin n`, a subtype), pretty-printed: what a signature without proofs
no longer says (audit/rs R13). -/
def erasedRequirements (n : Name) : CoreM (List String) := do
  let some ci := (← getEnv).find? n | return []
  try
    Meta.MetaM.run' do
      Meta.forallTelescope ci.type fun xs _ => do
        let mut out := #[]
        for x in xs do
          let d ← x.fvarId!.getDecl
          if d.binderInfo.isInstImplicit then continue
          let t ← instantiateMVars d.type
          let refined := t.isAppOf ``Fin || t.isAppOf ``Subtype
          if (← Meta.isProp t) || refined then
            out := out.push s!"{d.userName.eraseMacroScopes} : {← Meta.ppExpr t}"
        return out.toList
  catch _ => return []

/-- How many value parameters at the end of `n`'s signature are in its
result type, bound by a `fun` the definition writes (`def adder (k : Nat) :
Nat → Nat := fun x => x + k`: one, so `adder k` is the function), read from
the binder names: the elaborator names an arrow's binder `a` in the
`_internal` macro scope (a `(_ : Nat)` before the colon has its own module's
scope), and a `fun x` keeps the name `x`. A definition by pattern matching
(`def f : Nat → Nat | 0 => …`) binds them with hygienic names: 0, it is a
function of those parameters as usual. Also 0 when one of them is not an
explicit value (a proof, a type, an instance: erased, so the count would
not match `params`). -/
def curriedArity (n : Name) : CoreM Nat := do
  let some ci := (← getEnv).find? n | return 0
  try
    Meta.MetaM.run' do
      Meta.forallTelescope ci.type fun xs _ => do
        let mut k := 0
        for x in xs.reverse do
          let d ← x.fvarId!.getDecl
          let arrow := d.userName.hasMacroScopes && (extractMacroScopes d.userName).ctx == `_internal
          if !arrow then break
          let t ← instantiateMVars d.type
          if !d.binderInfo.isExplicit || (← Meta.isProp t) || t.isSort || (t.isForall && t.getForallBody.isSort) then
            return 0
          k := k + 1
        if k == 0 then return 0
        -- the definition's own `fun`s, with the names written
        let some v := ci.value? | return 0
        let rec lams (e : Expr) (acc : Array Name) : Array Name := match e with
          | .lam b _ body _ => lams body (acc.push b)
          | .mdata _ e => lams e acc
          | _ => acc
        let names := lams v #[]
        if names.size < xs.size then return 0
        if (names.extract (xs.size - k) xs.size).any (·.hasMacroScopes) then return 0
        return k
  catch _ => return 0

/-- Which of `n`'s parameters the source never named: the binders of its
definition's own `fun`s that the elaborator made (`x✝`, from a definition
by pattern matching, `def step (s : State) : Event → State | .a => …`).
LCNF renames them (`x.1`), so they are read from the definition. -/
def unnamedParams (n : Name) : CoreM (Array Bool) := do
  let some v := ((← getEnv).find? n).bind (·.value?) | return #[]
  let rec lams (e : Expr) (acc : Array Bool) : Array Bool := match e with
    | .lam b _ body _ => lams body (acc.push b.hasMacroScopes)
    | .mdata _ e => lams e acc
    | _ => acc
  return lams v #[]

/-- The name a value parameter is generated with. A parameter the source
never named (`unnamedParams`, or a binder Lean made itself: `x✝`, in LCNF
`x.63`, where a parameter the user named keeps its name, `s`) is named after
its type when that is a structure or inductive declared outside Lean's own
library (`event`, not `x`; samples/Python F10, samples/Ruby), so that
generated code, keyword arguments (Python, Ruby) and the errors of its
argument checks say what it is; otherwise its binder's. -/
def paramBinder (p : Param .pure) (t : Ty) (unnamed : Bool) : CoreM Name := do
  let binder := p.binderName
  let anon := unnamed || match binder.eraseMacroScopes with
    | .num (.str .anonymous "x") _ => true
    | _ => binder.hasMacroScopes && localBase binder == "x"
  unless anon do return binder
  let .named c _ := t | return binder
  -- (a type of the module being elaborated has no module index)
  if let some idx := (← getEnv).getModuleIdxFor? c then
    let mod := (← getEnv).header.moduleNames[idx.toNat]!
    if [`Init, `Std, `Lean, `Lake, `Leanto].contains mod.getRoot then return binder
  let .str _ s := c.eraseMacroScopes | return binder
  match s.toList with
  | h :: t => if h.isAlpha then return Name.mkSimple (String.ofList (h.toLower :: t)) else return binder
  | [] => return binder

/-- Classify parameters into type parameters (bound as type variables), erased
ones and value parameters. -/
def lowerParams (ps : Array (Param .pure)) (key : Array (Option Expr) := #[])
    (unnamed : Array Bool := #[]) :
    FnM (List String × List (String × Ty)) := do
  let mut tps := #[]
  let mut vps := #[]
  for (p, i) in ps.toList.zipIdx do
    if let some (some t) := key[i]? then
      -- an instance's type parameter: the type it stands for
      modify fun s => { s with tySubst := s.tySubst.insert p.fvarId t,
                               erased := s.erased.insert p.fvarId }
    else if p.type.isSort || (p.type.isForall && p.type.getForallBody.isSort) then
      let n ← fresh p.binderName
      modify fun s => { s with tyVars := s.tyVars.insert p.fvarId n,
                               tyVarNames := s.tyVarNames.insert p.fvarId p.binderName.eraseMacroScopes }
      tps := tps.push n
    else if p.type.isErased then
      modify fun s => { s with erased := s.erased.insert p.fvarId }
    else
      let t ← varTy p.fvarId p.type
      vps := vps.push (← bind p.fvarId (← paramBinder p t (unnamed[i]?.getD false)) t, t)
  return (tps.toList, vps.toList)

end Leanto.Lower
