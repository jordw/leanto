import Lean
import Leanto.Specs
import Leanto.ContractData

/-!
# Contracted exports, M3: assumption kits (proposals/rpc-interface.md, docs/assumptions.md)

A proof about a protocol is a proof about a model of its environment. When
the statement of a spec takes that environment as a hypothesis, the spec is
**proved under assumptions**, never plain **proved**. This file decides, from
the statement alone (nothing is declared by hand, nothing is claimed):

* which **assumption kits** the statement uses, and the faults each kit
  excludes (read from the kit's own definition), and
* whether it has a hypothesis that *looks like* an environment assumption and
  resolves to no kit (`unresolved`), which also keeps it from "proved".

## What a kit is

A structure whose last name component is `Faults`, with a definition
`<its name>.spec` of that type: `Examples.RaftKit.Faults` and
`Examples.RaftKit.Faults.spec`. The kit's name is the namespace
(`Examples.RaftKit`). The faults it excludes are the `Bool` fields that
`Faults.spec` evaluates to `false` (`whnf` of `Faults.field Faults.spec`);
a field that does not reduce to `true`/`false` is listed as undetermined.
A structure called `Faults` with no `spec` is not a kit.

## Where a statement is searched (the rule, a decision)

The statement is scanned as an expression, following definitions of the spec
modules transitively (as `Leanto.Contract.scan` does for functions): a
helper applied to arguments is read with its arguments in place, so a kit
passed to one (`Under K.Faults.spec p`, with `def Under f p := ∀ g, g.le f =
true → p`) takes the position the helper gives it, and `¬ p` makes `p` a
hypothesis. A
constant counts only in a **hypothesis position**: the domain of a `∀`/`→`
(a hypothesis or the type of a bound variable) anywhere in the statement, or
inside a helper reached from there. A constant that occurs only in the
conclusion is a claim, not an assumption (`… → EnvReachable Faults.spec n w`
assumes nothing about the environment). The constructors of an inductive
predicate are searched only when it is reached from a hypothesis.

* **Kit use**: a hypothesis-position constant that is `K.Faults` or inside
  its namespace (`K.Faults.spec`, `K.Faults.le`, a projection, `K.Faults.mk`).
  The faults it excludes are read from `K.Faults.spec`, so they are only what
  the statement assumes when it bounds the environment by `K.Faults.spec`
  alone (`f.le K.Faults.spec = true →`). A hypothesis that uses anything else
  of the kit (`K.Faults.none`, `K.Faults.mk` or `⟨…⟩`, `{ K.Faults.spec with
  … }`, a field `f.loss = false`, another definition of its namespace) may
  assume more than `Faults.spec` says: the kit is then **unresolved** (`… beyond
  its Faults.spec`), never listed with exclusions it does not have. The kit's
  own definitions are not unfolded (their content is what `excludedBy` reads).
  Inside an inductive predicate's constructors (an environment relation such
  as `Examples.RaftEnv.EnvStep f`) the kit's fields are *read* to say what
  the environment may do (`f.loss = true → …`): that is not a bound, and is
  not "beyond". The limit: a bound written as an inductive predicate
  (`| mk : f.loss = false → Strict f`) is read the same way and missed;
  written in the statement or a helper definition, it is caught.
* **Unresolved** (no kit; the conservative tier): a hypothesis-position
  - constant whose name, or (for a structure) one of whose field names,
    contains one of `environmentWords`; or
  - binder whose name contains one; or
  - hypothesis whose head is a universally quantified variable of the
    statement (`∀ (Net : … → Prop), Net w → …`: an arbitrary environment).

Everything else is an **ordinary precondition** (`0 < n`, `xs ≠ []`,
`f x = y`, `Reachable s`): it stays what M0 reports (a function in a
hypothesis `assumes`; the spec's status is unchanged).

False positives are meant (the weaker label): a word match on an unrelated
name, an induction principle quantified over a predicate. False negatives
are the limit: an environment baked into the spec's own model (`Reachable`
over a `Step` relation whose `deliver` constructor says what the network
does, as `Specs/Paxos.lean` and `Specs/Raft.lean`'s `Reachable`) or an
environment hypothesis with none of the words and no kit is not recognised,
and the spec is listed as the human-owned spec states it. Fixtures for every
case: Fixtures/ContractKits.lean.
-/

namespace Leanto.Contract.Kits

open Lean Meta Leanto.Specs

/-- A word in a name that makes a hypothesis look like an assumption about the
environment (matched case-insensitively against the name's last component and a
structure's field names). -/
def environmentWords : List String :=
  ["fault", "assum", "environ", "adversar", "byzantine", "crash", "lossy", "unreliable", "reliab",
   "network", "partition"]

def looksLikeEnvironment (n : Name) : Bool :=
  let s := n.eraseMacroScopes.toString.toLower
  environmentWords.any fun w => (s.splitOn w).length > 1

/-- How many helper applications one statement's scan expands in place (as
`Leanto.Contract.inlineBudget`); past it a helper is read once, apart from its
arguments. -/
def inlineBudget : Nat := 20000

/-- The constants whose `Prop` arguments keep the position of the application
they stand in: `p ∧ q`, `p ∨ q`, `∃ x, p x`, `p ↔ q` and `decide p` say `p`
where they stand. Any other constant that is not unfolded (`OutImplies p q`,
from outside the spec modules, or `ite`) may use a `Prop` argument as a
hypothesis, so such an argument is read as one: the weaker reading. -/
def keepsPosition (c : Name) : Bool :=
  c == ``And || c == ``Or || c == ``Exists || c == ``Iff || c == ``Decidable.decide

/-- For each parameter of `c`, in order: whether its type is a proposition or
a predicate (`Prop`, `α → Prop`), or it is an instance (`ite`'s `Decidable c`
holds `c` again; an instance states nothing about a function). -/
def propParams (env : Environment) (c : Name) : Array Bool := Id.run do
  let some ci := env.find? c | return #[]
  let mut t := ci.type
  let mut out := #[]
  repeat
    match t with
    | .forallE _ d b bi => out := out.push (bi.isInstImplicit || endsInProp d); t := b
    | _ => break
  return out
where
  endsInProp : Expr → Bool
    | .forallE _ _ b _ => endsInProp b
    | .sort l => l.isZero
    | _ => false

/-- Whether argument `i` of an application of `c` (not unfolded) is read as a
hypothesis: it is a `Prop` argument of a constant other than `keepsPosition`'s. -/
def propArgIsHyp (env : Environment) (c : Name) (i : Nat) : Bool :=
  !keepsPosition c && ((propParams env c)[i]?.getD false)

/-- What a statement's hypotheses revealed. -/
structure Found where
  /-- Kit structures (`K.Faults`) used, each once. -/
  kits : Std.HashSet Name := {}
  /-- Hypotheses that look like environment assumptions and name no kit. -/
  unresolved : Std.HashSet String := {}
  /-- Kits a hypothesis uses through something other than `K.Faults`,
  `K.Faults.spec` and `K.Faults.le`, with what it used. -/
  beyond : Std.HashSet (Name × String) := {}
  seen : Std.HashSet (Name × Bool × Bool) := {}
  /-- Helper applications read with their arguments in place so far. -/
  inlined : Nat := 0

/-- `K.Faults` if `c` is, or lies in the namespace of, a structure `K.Faults`
that has `K.Faults.spec` (a kit); `none` otherwise. -/
def kitOf? (env : Environment) (c : Name) : Option Name := Id.run do
  let mut p := c
  while !p.isAnonymous do
    if p.isStr && p.getString! == "Faults" then
      if isStructure env p && (env.find? (p ++ `spec)).isSome then return some p
    p := p.getPrefix
  return none

/-- The kit `K.Faults` whose namespace `K` holds `c`
(`K.Faults.spec`, but also `K.strict` or `K.quiet` beside it), if any. -/
def kitNamespaceOf? (env : Environment) (c : Name) : Option Name := Id.run do
  let mut p := c.getPrefix
  while !p.isAnonymous do
    let k := p ++ `Faults
    if isStructure env k && (env.find? (k ++ `spec)).isSome then return some k
    p := p.getPrefix
  return none

/-- The kit `c` belongs to: `K.Faults`, its namespace, or the kit's namespace `K`. -/
def kitUse? (env : Environment) (c : Name) : Option Name :=
  (kitOf? env c).orElse fun _ => kitNamespaceOf? env c

/-- `x.le K.Faults.spec = true`, the one bound a kit's exclusions are read for:
the kit and `x`. Any other use of `K.Faults.le` or `K.Faults.spec` in a
hypothesis (`f.le K.Faults.spec = false`, `g.le f`) is beyond `Faults.spec`. -/
def bound? (env : Environment) (e : Expr) : Option (Name × Expr) := do
  guard (e.isAppOfArity ``Eq 3)
  let args := e.getAppArgs
  guard (args[2]!.consumeMData.isConstOf ``Bool.true)
  let le := args[1]!.consumeMData
  let .const c _ := le.getAppFn | none
  let k ← kitOf? env c
  guard (c == k ++ `le && le.getAppNumArgs == 2 && (le.getArg! 1).consumeMData.isConstOf (k ++ `spec))
  return (k, le.getArg! 0)

/-- Fields of a structure, for the word check. -/
def fieldWords (env : Environment) (c : Name) : Bool :=
  isStructure env c && (getStructureFields env c).any looksLikeEnvironment

/-- Scan `e`; `hyp`: inside a hypothesis; `ctx`: the names of the enclosing
binders, innermost first (to name a variable a hypothesis is headed by);
`reads`: inside an inductive predicate's constructors, where a kit's fields
are read to define what the environment does (`f.loss = true → …`), not to
bound it: no use there is "beyond" `Faults.spec`. -/
partial def scan (env : Environment) (unfold : Name → Bool) (e : Expr) (hyp : Bool) (ctx : List (Name × Bool))
    (reads : Bool := false) : StateM Found Unit := do
  match e with
  | .const c _ =>
    note env c hyp reads
    -- a kit's own definitions are what `excludedBy` reads, not the statement's assumptions
    if (kitUse? env c).isNone && unfold c && !(← get).seen.contains (c, hyp, reads) then
      modify fun s => { s with seen := s.seen.insert (c, hyp, reads) }
      match env.find? c with
      | some (.defnInfo d) => scan env unfold d.value hyp [] reads
      | some (.inductInfo i) =>
        -- an inductive predicate's premises are assumptions only when it is itself assumed
        if hyp && isPropValued i.type then
          for ctor in i.ctors do
            if let some ci := env.find? ctor then scan env unfold ci.type true [] (reads := true)
      | _ => pure ()
  | .app f a =>
    if hyp then
      let h := e.getAppFn
      if let .bvar i := h then
        if let some (n, true) := ctx[i]? then
          modify fun s => { s with unresolved := s.unresolved.insert s!"a hypothesis about the variable `{n.eraseMacroScopes}`" }
    if hyp && !reads then
      if let some (k, x) := bound? env e then
        -- the bound the kit's exclusions are read for
        modify fun s => { s with kits := s.kits.insert k }
        scan env unfold x hyp ctx reads
        return
    match e.getAppFn with
    | .lam .. => scan env unfold e.headBeta hyp ctx reads
    | .const ``Not _ =>
      -- `¬ p` is `p → False`
      for x in e.getAppArgs do scan env unfold x true ctx reads
    | .const c _ =>
      let st ← get
      match (if (kitUse? env c).isSome || !unfold c || st.inlined ≥ inlineBudget then none
             else env.find? c) with
      | some (.defnInfo d) =>
        -- a helper with its arguments in place: a kit passed to it (`Under K.Faults.spec p`)
        -- takes the position the helper gives it, as in `Leanto.Contract.scan`
        note env c hyp reads
        modify fun s => { s with inlined := s.inlined + 1 }
        scan env unfold (d.value.beta e.getAppArgs) hyp ctx reads
      | _ =>
        scan env unfold e.getAppFn hyp ctx reads
        for x in e.getAppArgs, i in [0:e.getAppNumArgs] do
          scan env unfold x (hyp || propArgIsHyp env c i) ctx reads
    | _ => scan env unfold f hyp ctx reads; scan env unfold a hyp ctx reads
  | .forallE n d b _ =>
    if looksLikeEnvironment n then
      modify fun s => { s with unresolved := s.unresolved.insert s!"the variable `{n.eraseMacroScopes}`" }
    scan env unfold d true ctx reads; scan env unfold b hyp ((n, predicate d) :: ctx) reads
  | .lam n d b _ => scan env unfold d hyp ctx reads; scan env unfold b hyp ((n, predicate d) :: ctx) reads
  | .letE _ t v b _ =>
    -- the value takes the position of each of its uses (`let b := K.Faults.none; f.le b = true → …`)
    scan env unfold t true ctx reads; scan env unfold (b.instantiate1 v) hyp ctx reads
  | .mdata _ b => scan env unfold b hyp ctx reads
  | .proj s i b =>
    if hyp && !reads then
      if let some k := kitOf? env s then
        let fld := (getStructureFields env s)[i]?.map toString |>.getD s!"#{i}"
        modify fun st => { st with kits := st.kits.insert k, beyond := st.beyond.insert (k, s!"the field `{fld}`") }
    scan env unfold b hyp ctx reads
  | _ => pure ()
where
  /-- Record a constant met in `hyp` position: a kit use (and whether it is beyond
  `Faults.spec`), or a name that looks like an environment assumption. -/
  note (env : Environment) (c : Name) (hyp reads : Bool) : StateM Found Unit := do
    if hyp then
      if let some k := kitUse? env c then
        modify fun s => { s with kits := s.kits.insert k }
        -- `K.Faults` itself (the type of a bound variable); `K.Faults.le` and
        -- `K.Faults.spec` only in the bound `bound?` reads, which does not get here
        unless reads || c == k do
          modify fun s => { s with beyond := s.beyond.insert (k, s!"`{c}`") }
      else if !isCore env c && !isStructure env c.getPrefix && (looksLikeEnvironment c || fieldWords env c) then
        modify fun s => { s with unresolved := s.unresolved.insert s!"`{c}`" }
  /-- A variable of type `… → Prop` or `… → Type`: a predicate or a type family. -/
  predicate : Expr → Bool
    | .forallE _ _ b _ => predicate b
    | .sort _ => true
    | _ => false
  /-- The inductive family's result sort is `Prop` (a predicate, not a data type). -/
  isPropValued : Expr → Bool
    | .forallE _ _ b _ => isPropValued b
    | .sort l => l.isZero
    | _ => false
  isCore (env : Environment) (c : Name) : Bool :=
    match env.getModuleIdxFor? c with
    | some idx =>
      let m := env.header.moduleNames[idx.toNat]!
      m.getRoot == `Init || m.getRoot == `Std || m.getRoot == `Lean
    | none => false

/-- The faults a kit excludes (the `Bool` fields `K.Faults.spec` makes `false`),
and the fields that do not reduce to a literal. -/
def excludedBy (kit : Name) : MetaM (Array String × Array String) := do
  let env ← getEnv
  let spec := mkConst (kit ++ `spec)
  let mut excl := #[]
  let mut unk := #[]
  for fld in getStructureFields env kit do
    let some proj := env.find? (kit ++ fld) | unk := unk.push fld.toString; continue
    if proj.levelParams.length != 0 then unk := unk.push fld.toString; continue
    let v ← try whnf (mkApp (mkConst (kit ++ fld)) spec) catch _ => pure spec
    if v.isConstOf ``Bool.false then excl := excl.push fld.toString
    else if v.isConstOf ``Bool.true then pure ()
    else unk := unk.push fld.toString
  return (excl, unk)

/-- The assumptions a spec's statement `e` takes: the kits it uses (sorted by
name) and its unresolved hypotheses (sorted). -/
def assumptionsOf (unfold : Name → Bool) (e : Expr) : MetaM (Array KitUse × Array String) := do
  let env ← getEnv
  let f := (scan env unfold e false []).run {} |>.2
  let mut kits := #[]
  let mut unresolved := f.unresolved
  for k in f.kits.toArray.qsort (·.lt ·) do
    let name := k.getPrefix.toString
    let uses := f.beyond.toArray.filterMap (fun (k', u) => if k' == k then some u else none)
    unless uses.isEmpty do
      -- what it excludes is not `Faults.spec`'s: say that, and claim no exclusions
      unresolved := unresolved.insert s!"kit `{name}` beyond its Faults.spec ({", ".intercalate (uses.qsort (· < ·)).toList})"
      continue
    let (excl, unk) ← excludedBy k
    -- a structure under a kit with fields it cannot evaluate says so, and is unresolved
    kits := kits.push { kit := name, excludes := excl, undetermined := unk }
  return (kits, unresolved.toArray.qsort (· < ·))

end Leanto.Contract.Kits
