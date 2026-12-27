import Leanto.Cli.Gen.Program

/-! The second stage of `leanto gen`: a module's program as one language's files, and the third: the proof that these mean what the
program does. -/
namespace Leanto.Cli.Gen
open Lean Meta Leanto.Frontend Leanto.Core Leanto.Verification Leanto.Backend

/-- Refuse a per-language name collision among the exported functions or
among the types: two Lean names that differ can spell one public name in a
language (`fooBar` and `foo_bar` are both `foo_bar` in Python),
and a printer's silent renaming would leave that name reaching the wrong
function. Host-twin types are left out: a type and its twin print under
one spelling and the core under the other, by design. -/
def checkNameCollisions (t : Target) (st : St) (roots : List Name)
    (twinTypes : List (Name × Name)) : MetaM Unit := do
  let mut seen : List (String × Name) := []
  for r in roots do
    let some plain := st.plain.find? r | continue
    let sp := t.publicName plain
    match seen.find? (·.1 == sp) with
    | some (_, other) =>
      throwError "{← place other}{other} and {← place r}{r}: exported functions are both called {sp} in {t.name}; rename one of them, so one name cannot reach the wrong function"
    | none => seen := seen ++ [(sp, r)]
  let twinHeads := twinTypes.flatMap fun (a, b) => [a, b]
  let mut seenTypes : List (String × Name) := []
  let mut heads : List Name := []
  for ti in st.types.toList do
    let some c := ti.lean.getAppFn.constName? | continue
    if heads.contains c || twinHeads.contains c || st.omitTypes.contains c ||
        Leanto.Schema.builtin c then continue
    heads := heads ++ [c]
    let sp := t.typeName c
    match seenTypes.find? (·.1 == sp) with
    | some (_, other) =>
      throwError "{← place other}{other} and {← place c}{c}: types are both called {sp} in {t.name}; rename one of them, so one name cannot mean two types"
    | none => seenTypes := seenTypes ++ [(sp, c)]

/-- What to do about the names of types and constructors, in a file that can't be read back: those with more than letters,
digits and `_` in them, which not every language takes. (Lean allows them in `«»`.) -/
def oddNames (env : Environment) (st : Frontend.St) : Option String :=
  let odd := st.types.toList.flatMap fun t => match t.lean.getAppFn.constName? with
    | some c => match env.find? c with
      | some (.inductInfo iv) => (c :: iv.ctors).filterMap fun n => match n with
        | .str _ s => if s.all fun c => c.isAlphanum || c == '_' then none else some s!"«{s}»"
        | _ => none
      | _ => []
    | none => []
  if odd.isEmpty then none else some s!"A type's or a constructor's name is written into the generated code, and not each language takes these: {", ".intercalate odd.eraseDups}. Rename them, with letters, digits and _ only"

/-- A module's files in one language, and what they were printed from. -/
structure Page where
  target : Target
  /-- The target's place among those of the gen: its files are there in each dependency's `results`. -/
  i : Nat
  x : Exports
  /-- With the models whose files this one names. -/
  o : Opts
  core : Core
  /-- The core's program, as the printer had it. -/
  st : St
  files : Files
  /-- By their Lean names. -/
  pub : List PublicFn
  /-- What its types' parameters stand for. -/
  ways : TypeParams.Ways
  /-- By exported function, the recursion that is no loop. -/
  recursion : List (Name × List Deep.Found)

/-- What each function's comment says: which recursion is no loop (`deep`), and then its contract. -/
def comments (deep contract : List (Name × List String)) : List (Name × List String) :=
  deep.map (fun (r, ls) => (r, ls ++ (match contract.lookup r with | some c => "" :: c | none => []))) ++
    contract.filter fun (r, _) => (deep.lookup r).isNone

/-- Refuses a function whose lists the host has in another form, if no twin converts them. -/
def checkConverted (x : Exports) (st : St) : MetaM Unit := do
  let f :: _ := untwinned st (converted st x.roots) | return
  if let some (_, why) := x.noTwin.find? fun (r, _) => st.plain.find? r == some f then
    throwError "{f}: its lists can't be converted for the host with a proof: {why}"
  throwError "{f}: its lists can't be converted for the host with a proof. A type that it takes or returns has an index, or a value as a parameter, beside a list: write the type out for the one that you use, or keep the list outside of it"

/-- Prints the module's files for the target `t`, the `i`th. `contract`: what the functions' comments say of their specs. -/
def pageOf (t : Target) (i : Nat) (o : Opts) (x : Exports) (core : Core) (contract : List (Name × List String)) : MetaM Page := do
  checkNameCollisions t core.st x.roots x.twinTypes
  let others := (closure o.cross).map (·.namesIn t.code)
  let deep ← Deep.found core.st x.roots t.stack
  let st := { core.st with
    notes := comments (Deep.notes t.stack deep) contract
    coreTypes := (others.flatMap (·.twoForms)).eraseDups.filter core.st.omitTypes.contains }
  let types := st.types.toList.map (·.lean)
  let ways ← if t.boxesOptions then TypeParams.waysOf types x.twinTypes (others.flatMap (·.ways)).eraseDups st.omitTypes else pure []
  TypeParams.use ways types
  let start ← IO.monoMsNow
  checkConverted x st
  let m := x.parts
  let env ← getEnv
  let (files, pub) ← try t.files o m st x.roots catch e =>
    let some hint := oddNames env st | throw e
    throwError "{(← e.toMessageData.toString).replace ", which is a bug in leanto" ""}\n{hint}"
  -- the models further down whose types this file names: it imports their files too (and no others: Go refuses an import that isn't used)
  let text := ((files.head?).map (·.2)).getD ""
  let typesIn (model module : Name) : DepInfo := ⟨model, module, [], typesOf env st model⟩
  let named := (below o).filter fun b =>
    applyReplaces t.code text (replacesFor t { o with deps := [typesIn b.model b.module], cross := [b] } st i text) (t.ownPath o m) != text
  let o := { o with
    deps := (o.deps.map fun d => { d with types := (d.types ++ typesOf env st d.model).eraseDups }) ++ named.map fun b => typesIn b.model b.module
    cross := o.cross ++ named }
  let st := { st with deps := o.deps.map fun d => (d.model, d.module) }
  let (files, pub) ← if named.isEmpty then pure (files, pub) else t.files o m st x.roots
  let files := if o.deps.isEmpty then files else transformFiles t o st x.mod i files
  -- the public names by the Lean function they are the code of (`st.plain`)
  let pub := pub.filterMap fun p => (st.plain.toList.find? (·.2 == p.fn)).map fun (l, _) => { p with fn := l.toString }
  smallLog s!"printed {t.name} in {(← IO.monoMsNow) - start} ms"
  return { target := t, i, x, o, core, st, files, pub, ways, recursion := deep }

def Page.output (p : Page) : Output := { size := p.st.fns.size, files := p.files, pub := p.pub }

/-- What the files that call this one must know of its names. -/
def Page.names (p : Page) : MetaM FileNames := do
  let (ns, used) ← p.target.names p.o p.x.parts p.st p.x.roots (p.pub.map (·.name))
  let ns := ns.filter fun (f, _) => !p.st.omitFns.contains f
  return {
    fns := ns.filterMap fun (f, n) => (p.st.plain.toList.find? (·.2 == f)).map fun (l, _) => (l, n)
    calls := ns.filterMap fun (f, n) => (p.st.fns.toList.find? (·.name == f)).map fun g => (n, (callsOf g.code).map fun c => (ns.lookup c).getD c)
    used, twoForms := coreTypes p.st p.x.roots, ways := p.ways }

/-- Proves that the file's text is the program, and that the program in this language means what the core does. The theorems of the first
kind. -/
def Page.prove (p : Page) : MetaM (List Name) := do
  let t := p.target
  let all := p.x.all.length
  let start ← IO.monoMsNow
  progress s!"proving to {t.name}..."
  -- (before the theorems about the tree: they use that the whole program translates, which this check works out as well)
  let some (_, text) := p.files.head? | throwError "no file"
  let pub := p.pub.filterMap fun q => (p.st.plain.toList.find? (·.1.toString == q.fn)).map fun (_, f) => (f, q.name)
  let (thms, not) ← t.prove { text, m := p.x.parts, o := p.o, cfg := t.cfg p.st, base := p.core.base, key := t.cfgKey, st := p.st, roots := p.x.all,
                              pubRoots := p.x.roots, pub, deps := t.deps p.o p.i p.x.parts p.o.cross }
  smallLog s!"proved {thms.length} of {all} functions to the file's text in {(← IO.monoMsNow) - start} ms; not covered: {", ".intercalate not}"
  let not := not ++ (p.x.roots.filter fun r => !(p.pub.any (·.fn == r.toString))).map (s!"{·}, which isn't exported")
  -- a function that isn't as the proofs say is no code to hand out
  unless not.isEmpty && (t.leavesOutTwins || thms.length == all) do
    let why := (oddNames (← getEnv) p.st).getD "This is a limit or a bug of leanto's, not a mistake in your Lean: a smaller function, or another name for one that is also a variable's or a field's, can get past it. Please report it, with the function"
    throwError "the file isn't what was proved: {", ".intercalate not}. Nothing was written. {why}"
  let trees ← proveLang t.lang t.ok t.suffix (t.cfg p.st) p.core.base p.st p.x.all (key := t.cfgKey)
  let took := (← IO.monoMsNow) - start
  smallLog s!"proved to {t.name} in {took} ms"
  progress s!"proved to {t.name} in {secs took}"
  unless trees.length == all do throwError "{all} functions but {trees.length} theorems"
  return thms

end Leanto.Cli.Gen
