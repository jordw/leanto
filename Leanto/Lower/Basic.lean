import Leanto.Lower.Prims

/-!
# Lowering: errors, state and names

`LowerError` and where it is located, the lowering state (`State`, `M`), and
local names. Part of `Leanto.Lower` (Leanto/Lower.lean).
-/

namespace Leanto.Lower

open Lean Compiler LCNF
open Leanto.IR (Ty Stmt Arm Field Ctor TypeDecl FnDecl SourceLoc Refine Invariant)

/-! ## Errors -/

structure LowerError where
  decl : Name
  msg : String
  loc : Option SourceLoc
  /-- For an error inside a library function: the calls that led to it,
  nearest first, ending at a user declaration. -/
  via : List Name := []

/-- The message without its location: what `@[leanto]` reports in the editor. -/
def LowerError.body (e : LowerError) : String :=
  let via := if e.via.isEmpty then "" else
    s!", needed by {" ← ".intercalate (e.via.map (s!"`{·}`"))}"
  s!"{e.msg}\n  in `{e.decl}`{via}"

def LowerError.render (e : LowerError) : String :=
  let where_ := match e.loc with
    | some l => s!"{l.file}:{l.line}:{l.col}: "
    | none => ""
  s!"{where_}error: {e.body}"

/-- For a compiler specialisation `f._at_.g.spec_N` (a decl that exists only
in the stored LCNF), the function `g` it was made for. -/
def specTarget? (n : Name) : Option Name := do
  let cs := n.components
  -- an instance at nullable type arguments, `f._boxed.<types>` (`instName`)
  if let some i := cs.findIdx? (· == `_boxed) then
    guard (i > 0)
    return (cs.take i).foldl (· ++ ·) .anonymous
  let i ← cs.findIdx? (· == `_at_)
  let rest := (cs.drop (i + 1)).dropLast
  guard !rest.isEmpty
  return rest.foldl (· ++ ·) .anonymous

/-- For a compiler specialisation `f._at_.g.spec_N`, the function `f`. -/
def specBase? (n : Name) : Option Name := do
  let cs := n.components
  let i ← cs.findIdx? (· == `_at_)
  guard (i > 0)
  return (cs.take i).foldl (· ++ ·) .anonymous

/-- The source file and position of `n`, if known. -/
partial def sourceLoc? (n : Name) : CoreM (Option SourceLoc) := do
  let env ← getEnv
  if let some g := specTarget? n then return ← sourceLoc? g
  let some ranges ← findDeclarationRanges? n | return none
  let some idx := env.getModuleIdxFor? n | return none
  let mod := env.header.moduleNames[idx.toNat]!
  let file := mod.components.foldl (fun acc c => if acc.isEmpty then c.toString else acc ++ "/" ++ c.toString) ""
  return some { file := file ++ ".lean", line := ranges.range.pos.line, col := ranges.range.pos.column + 1 }

/-! ## State -/

/-- What leanto knows about a user inductive type. -/
structure TypeInfo where
  decl : TypeDecl
  numParams : Nat
  /-- Per constructor (full name): its fields, `none` for a proof field. -/
  ctors : List (Name × List (Option String))
  isStruct : Bool
  isEnum : Bool
  /-- What decoders check beyond the fields' types (`ctorChecks`). -/
  invariants : List Invariant := []
  deriving Inhabited

/-- Why the kernel definition of a constant cannot be trusted to mean what
the lowered code computes (docs/design.md §3.6): each a chain of constants,
from one it uses to the culprit. -/
structure Taint where
  /-- It depends on `sorryAx` (a `sorry`, in a value or in a proof). -/
  sorry? : Option (List Name) := none
  /-- Its code reaches a user declaration with `@[implemented_by]`. -/
  impl? : Option (List Name) := none
  /-- Its code reaches a function that a user `@[csimp]` lemma with
  `sorryAx` or a non-standard axiom replaces (the lemma last). -/
  csimp? : Option (List Name) := none
  deriving Inhabited

structure State where
  types : Std.HashMap Name TypeInfo := {}
  typeOrder : Array Name := #[]
  fnQueue : Array Name := #[]
  fnSeen : NameSet := {}
  /-- The first function that called each queued one (for error chains). -/
  usedBy : NameMap Name := {}
  fns : Array FnDecl := #[]
  errors : Array LowerError := #[]
  /-- Functions not to lower (already checked elsewhere: `Leanto.Check`). -/
  skip : Name → Bool := fun _ => false
  /-- Instances of generic functions at nullable type arguments (`instName`):
  the function and, per argument position, the type it is lowered at. -/
  insts : NameMap (Name × Array (Option Expr)) := {}
  instNames : Std.HashMap (Name × Array (Option Expr)) Name := {}
  /-- Per instance: the type parameters of its callers that its types mention
  (loose bound variables in its `insts` key), by their Lean names. They are
  type parameters of the instance, after the function's own. -/
  instVars : NameMap (Array Name) := {}
  /-- Instances of generic types at nullable type arguments, by the type and
  its type arguments (`none`: still a parameter). -/
  tyInstNames : Std.HashMap String Name := {}
  /-- Each function without loops (self tail calls kept as calls, no
  `Unrecurse`), with the types of its locals: what Leanto/Machine.lean
  rewrites. -/
  plain : Std.HashMap Name (List Stmt × Std.HashMap String Ty) := {}
  /-- `taintOf`'s answers, by constant. -/
  taint : Std.HashMap Name Taint := {}
  /-- `badCSimps`, once computed. -/
  badCSimp : Option (NameMap Name) := none

abbrev M := StateRefT State CoreM

/-! ## Names -/

/-- Greek letters (usual for type parameters) to Latin ones. -/
def greek : List (Char × Char) :=
  [('α', 'a'), ('β', 'b'), ('γ', 'c'), ('δ', 'd'), ('ε', 'e'), ('σ', 's'), ('τ', 't'),
   ('ι', 'i'), ('κ', 'k'), ('μ', 'm'), ('ν', 'n'), ('ρ', 'r'), ('ω', 'w')]

/-- A readable local name from an LCNF binder (`head.13` → `head`, `_x.35` → `x`). -/
def localBase (n : Name) : String :=
  let n := n.eraseMacroScopes
  let n := match n with | .num p _ => p | n => n
  let s := match n with | .str _ s => s | _ => "x"
  let cs := s.toList.dropWhile (· == '_')
  let cs := cs.map fun c => match greek.lookup c with
    | some l => l
    | none =>
      if c.isAlphanum then c
      -- a subscript digit is the digit (`s₁` is `s1`, not `s_`)
      else if '₀'.toNat ≤ c.toNat && c.toNat ≤ '₉'.toNat then Char.ofNat ('0'.toNat + (c.toNat - '₀'.toNat))
      else '_'
  -- never a leading `_` either (`η` would be `_`): the backends mark an
  -- unused parameter with one, and `_` + `_` is `__`, the name of `ηη`
  let cs := match cs with
    | [] => ['x']
    | c :: _ => if c.isDigit || c == '_' then 'x' :: cs else cs
  String.ofList cs

def isTempBinder (n : Name) : Bool :=
  let n := n.eraseMacroScopes
  let n := match n with | .num p _ => p | n => n
  match n with
  | .str _ s => s.startsWith "_"
  | _ => true

def isUserModule (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => true
  | some idx =>
    let root := env.header.moduleNames[idx.toNat]!.getRoot
    !(root == `Init || root == `Std || root == `Lean || root == `Lake)

/-- Is `inst : BEq k` (`k` a key accepted by `isValueKey`) equality by
value, which is how every generated map compares keys? If not, the instance
to blame. A hand-written `BEq` that ignores a field (`a.major == b.major &&
…` without `build`) would make Lean and the generated code disagree on which
keys are the same.

* `instBEqOfDecidableEq` (from `deriving DecidableEq`): it decides `=`.
* A builtin key type (`Nat`, `String`, …): its library instance.
* `Prod`: `instBEqProd`, with each component's instance checked.
* A structure: `x == y` must be definitionally the field-wise comparison
  `a₁ == b₁ && (a₂ == b₂ && …)` that `deriving BEq` builds, for symbolic
  fields (so the check is sound: it holds for all values), with each field's
  instance checked in turn.
* An enum: `cᵢ == cⱼ` must reduce to `i = j` for every pair of constructors.

Only `BEq` matters: `Hashable` only places keys in buckets, which changes
the order of the entries (already rejected wherever it could be observed,
see `orderFreeLets`), never which keys are equal. -/
partial def nonValueBEq? (k inst : Expr) (fuel : Nat := 8) : MetaM (Option Expr) := do
  let inst ← instantiateMVars inst
  let env ← getEnv
  let fuel' ← match fuel with | 0 => return some inst | f + 1 => pure f
  let some c := inst.getAppFn.constName? |
    -- a piece of a call's instance that is not a closed term (a projection
    -- out of `String`'s order package): check the type's own instance
    if inst.hasFVar && !k.hasFVar then
      nonValueBEq? k (← Meta.synthInstance (← Meta.mkAppM ``BEq #[k])) fuel'
    else return some inst
  if c == ``instBEqOfDecidableEq then return none
  -- (Leanto/Bounded.lean: `decide (a = b)`)
  if c == ``Leanto.Nat53.instBEq || c == ``Leanto.Int53.instBEq then return none
  let some kn := k.getAppFn.constName? | return some inst
  if mapKeyTypes.contains kn then
    -- (`BEq.mk f`: a hand-written instance, passed explicitly)
    return if isUserModule env c || c == ``BEq.mk then some inst else none
  if kn == ``Prod then
    let #[a, b] := k.getAppArgs | return some inst
    let #[_, _, ia, ib] := inst.getAppArgs | return some inst
    unless c == ``instBEqProd do return some inst
    if let some bad ← nonValueBEq? a ia fuel' then return some bad
    return ← nonValueBEq? b ib fuel'
  match env.find? kn with
  | some (.defnInfo dv) =>
    -- an abbreviation of a key type: the instance is the unfolded type's
    nonValueBEq? (dv.value.instantiateLevelParams dv.levelParams k.getAppFn.constLevels!) inst fuel'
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
            if let some bad ← nonValueBEq? t i fuel' then return some bad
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

/-- The error for a map or set keyed by `k` whose `BEq` instance `inst` is not
equality by value, if it is not. -/
def keyBEqError? (what : String) (k : Expr) (inst? : Option Expr := none) : MetaM (Option MessageData) := do
  let inst ← match inst? with
    | some i => pure i
    | none =>
      try Meta.synthInstance (← Meta.mkAppM ``BEq #[k])
      catch _ => return none  -- no instance: nothing to compare with
  let some bad ← nonValueBEq? k inst | return none
  let bad := if bad.getAppFn.isConst && !bad.isAppOf ``BEq.mk then m!"`{bad}`"
    else m!"(a hand-written `BEq.mk …`)"
  return some m!"{what} with keys of type `{k}` is not supported: its `BEq` instance {bad} is not equality by value (generated maps and sets compare keys field by field, like `deriving BEq` or `deriving DecidableEq`). Derive the instance, or key the map by a value that keeps only the fields that matter"

end Leanto.Lower
