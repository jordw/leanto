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
  let except := st.types.any (·.lean.isAppOf ``Except)
  for ti in st.types.toList do
    let some c := ti.lean.getAppFn.constName? | continue
    -- (Lean's `Except` is called so in every language, and in two of them each of its constructors has a name of the file's too)
    if except && c != ``Except && !twinHeads.contains c && (t.typeName c == t.typeName ``Except ||
        (["py", "go"].contains t.code && ["ExceptOk", "ExceptError"].contains (t.typeName c))) then
      throwError "{← place c}{c}: it would be called {t.typeName c} in {t.name}, as Lean's own `Except` is, which the program has too; rename it, so one name cannot mean two types"
    if heads.contains c || twinHeads.contains c || st.omitTypes.contains c ||
        Leanto.Schema.builtin c then continue
    heads := heads ++ [c]
    let sp := t.typeName c
    match seenTypes.find? (·.1 == sp) with
    | some (_, other) =>
      throwError "{← place other}{other} and {← place c}{c}: types are both called {sp} in {t.name}; rename one of them, so one name cannot mean two types"
    | none => seenTypes := seenTypes ++ [(sp, c)]

/-- Refuses a public name of which no letter or digit is one that every language takes (`α`): what would stand for it is the same for each
such name, so that which of them a host calls would go by their order, and change with the next one that is added. And two with such
characters that are the same but for them. -/
def checkSpelled (roots : List Name) (st : St) : MetaM Unit := do
  check (fun n => toString n) (roots.map fun r => match r with | .str _ s => Name.mkSimple s | n => n)
  for ti in st.types.toList do
    let some c := ti.lean.getAppFn.constName? | continue
    if (Leanto.declModel (← getEnv) c).isNone then continue
    let some (.inductInfo iv) := (← getEnv).find? c | continue
    for cn in iv.ctors do
      let type := (← getConstInfo cn).type
      let fs ← forallTelescope type fun ys _ => do (ys.toList.drop iv.numParams).mapM fun y => do return (← y.fvarId!.getUserName).eraseMacroScopes
      check (fun n => s!"{c}'s field {n}") fs
where
  last (n : Name) : String := match n with | .str _ s => s | _ => "x"
  plain (c : Char) : Bool := c.isAlphanum || ['_', '\'', '!', '?'].contains c
  check (what : Name → String) (ns : List Name) : MetaM Unit := do
    for n in ns.filter (fun n => !(last n).all plain) do
      -- (one that is plain keeps its name, whatever the others are)
      let same := ns.filter fun m => m != n && clean m == clean n && !(last m).all plain
      if !(last n).any Char.isAlphanum then
        throwError "{what n}: no letter or digit of its name is one that the generated code can have: give it a name of the letters a to z, digits and _"
      else if !same.isEmpty then
        throwError "{what n} and {what same.head!} are both called {clean n} in the generated code: rename one of them, with the letters a to z, digits and _"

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
  /-- What the first is the text of. -/
  source : Source
  /-- By their Lean names. -/
  pub : List PublicFn
  /-- What its types' parameters stand for. -/
  ways : TypeParams.Ways
  params : List (String × List String)
  /-- It calls no other model's functions, and has its own in their place (`onItsOwn`). -/
  copies : Bool := false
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

/-- The constants of the type `e`, and of what stands for a type in it: an `abbrev` is what it is short for. -/
partial def typeNames (env : Environment) (e : Expr) (seen : List Name := []) : List Name :=
  e.getUsedConstants.foldl (init := seen) fun seen d =>
    if seen.contains d then seen else match env.find? d with
      | some (.defnInfo i) => if i.type.getForallBody.isSort then typeNames env i.value (d :: seen) else d :: seen
      | _ => d :: seen

/-- The types in `types` that are no model's, and that the file of a model with the types `theirs` declares: a
twin of leanto's (a map whose values hold lists), or Lean's `Except` where there isn't one file for it (`ofAll`). -/
def sharedTypes (t : Target) (x : Exports) (st : St) (theirs : List Name) : MetaM (List Name) := do
  let env ← getEnv
  let mut seen := theirs ++ x.twinTypes.filterMap fun (c, tw) => if theirs.contains c then some tw else none
  let mut todo := seen
  while !todo.isEmpty do
    let mut next : List Name := []
    for c in todo do
      let some (.inductInfo iv) := env.find? c | continue
      for cn in iv.ctors do
        for d in typeNames env (← getConstInfo cn).type do
          if !(seen ++ next).contains d && (env.find? d matches some (.inductInfo _)) then next := next ++ [d]
    seen := seen ++ next; todo := next
  let here := (st.types.toList.filterMap (·.lean.getAppFn.constName?)).eraseDups
  return here.filter fun c => seen.contains c && !theirs.contains c && (Leanto.declModel env c).isNone && (c == ``Except && !t.oneExcept || !Leanto.Schema.builtin c) &&
    !(x.twinTypes.any fun (o, tw) => tw == c && (Leanto.declModel env o).isSome)

/-- `sharedTypes`, by the file that has each: one that a model takes from another file (`FileNames.takes`) is that one's. -/
def claims (t : Target) (o : Opts) (x : Exports) (core : Core) (deps : List DepInfo) : MetaM (List (DepInfo × List Name)) := do
  let env ← getEnv
  let mut out : List (DepInfo × List Name) := deps.map (·, [])
  -- (a model whose types come by way of another's functions alone is none of `deps`)
  let further := (below { o with deps }).filterMap fun b =>
    let ts := typesOf env core.st b.model
    if ts.isEmpty then none else some (⟨b.model, b.module, [], ts⟩ : DepInfo)
  for d in deps ++ further do
    let takes := ((o.cross.find? (·.module == d.module)).map fun b => (b.namesIn t.code).takes).getD []
    for c in ← sharedTypes t x core.st (typesOf env core.st d.model) do
      let at_ : DepInfo := match takes.lookup c with | some (model, module) => ⟨model, module, [], typesOf env core.st model⟩ | none => d
      out := if out.any (·.1.module == at_.module) then out.map fun (e, cs) => (e, if e.module == at_.module && !cs.contains c then cs ++ [c] else cs)
        else out ++ [(at_, [c])]
  return out

/-- The module whose file declares each of the program's types that has a class of its own. -/
def homesOf (env : Environment) (o : Opts) (x : Exports) (st : St) : List (Name × Name) :=
  let from? (c : Name) : Option Name := ((o.deps.find? (·.types.contains c)).map (·.module)).orElse fun _ => do
    let m ← homeOf env (((x.twinTypes.find? (·.2 == c)).map (·.1)).getD c)
    ((o.deps.find? (·.model == m)).map (·.module)).orElse fun _ => ((below o).find? (·.model == m)).map (·.module)
  (st.types.toList.filterMap (·.lean.getAppFn.constName?)).eraseDups.filterMap fun c =>
    if [``List, ``Option, ``Prod, ``Array, ``Map, ``Set].contains c then none
    else some (c, if st.omitTypes.contains c then (from? c).getD x.mod else x.mod)

/-- Why a file can't have to do with the type `c`, that is no model's, of the files of `ms`. -/
def apartWhy (t : Target) (c : Name) (ms : List String) : String :=
  s!"`{c.getString!}` is a type that no model of yours has, so each model's generated file declares its own, and this one has to do with those of {" and ".intercalate (ms.mergeSort (· ≤ ·))}. In {t.name} those are two types. Use the types of one of the models here, or declare in a model that all of them import a structure that holds it"

/-- Prints the module's files for the target `t`, the `i`th. `contract`: what the functions' comments say of their specs. `copies`: they are
of a program that calls no other model's functions (`onItsOwn`). `twice`: types that this file takes from one of the models, and that
another of them declares too. -/
def printed (t : Target) (i : Nat) (o : Opts) (x : Exports) (core : Core) (contract : List (Name × List String)) (copies := false) (twice : List (DepInfo × Name) := []) : MetaM Page := do
  if let some why := t.noModule o x.parts then throwError "{x.mod}: {why}"
  checkSpelled x.roots core.st
  if t.code == "ts" then
    if let some ti := core.st.types.toList.find? fun ti => ti.ctors.any (·.2.any (·.1 == "__proto__")) then
      throwError "{ti.lean}'s field __proto__ has the name that JavaScript gives an object's prototype, and no field can have it: rename it"
  checkNameCollisions t core.st x.roots x.twinTypes
  checkConverted x core.st
  -- (one of `deps` can come by way of another's alone: `claims`)
  let o := { o with cross := o.cross ++ (closure o.cross).filter fun (b : DepBuild) => o.deps.any (·.module == b.module) && !o.cross.any (·.module == b.module) }
  let others := (closure o.cross).map (·.namesIn t.code)
  let deep ← Deep.found core.st x.roots t.stack
  let st := { core.st with
    homes := homesOf (← getEnv) o x core.st
    notes := comments (Deep.notes t.stack deep) contract
    coreTypes := (others.flatMap (·.twoForms)).eraseDups.filter core.st.omitTypes.contains }
  let types := st.types.toList.map (·.lean)
  let ways ← if t.boxesOptions then TypeParams.waysOf types x.twinTypes (others.flatMap (·.ways)).eraseDups st.omitTypes else pure []
  -- (`namesApart` has other names for the types of a model; one that is no model's keeps its own)
  let env ← getEnv
  for c in core.st.omitTypes do
    unless (homeOf env c).isNone && !x.twinTypes.any (·.2 == c) do continue
    if let some r := x.roots.find? fun r => t.publicName r.getString! == t.typeName c then
      throwError "{← place r}{r}: it would be called {t.typeName c} in {t.name}, as the type `{c}` is, which another model's file has; rename the function"
  let called := if t.links then [] else namesApart t env core.st x.twinTypes
  let o := { o with called }
  TypeParams.use ways types (others := st.omitTypes) (taken := o.deps.flatMap (·.types)) (called := called)
  let start ← IO.monoMsNow
  let m := x.parts
  let env ← getEnv
  let { files, pub, source } ← try t.files o m st x.roots catch e =>
    let some hint := oddNames env st | throw e
    throwError "{(← e.toMessageData.toString).replace ", which is a bug in leanto" ""}\n{hint}"
  -- (some file systems take two names that differ in their case as one)
  for ((p, _), i) in files.zipIdx do
    if (files.take i).any (·.1.toLower == p.toLower) then
      throwError "{x.mod}: its file in {t.name} would be {((files.head?).map (·.1)).getD p}, which is a file of leanto's own there: rename the module"
  -- the models further down whose types this file names: it imports their files too (and no others: Go refuses an import that isn't used)
  let text := ((files.head?).map (·.2)).getD ""
  -- (TypeScript's types are the same where what they hold is)
  if t.code != "ts" then
    -- (of a file that is printed with them: the names after an import's)
    let text := if !t.links then text else
      let words := (String.ofList (text.toList.map fun c => if identChar c || c == '.' || c == ':' then c else ' ')).splitOn " "
      let files := source.imports.flatMap fun (g, _) => [g ++ ".", g ++ "::"]
      " ".intercalate (words.filterMap fun w => (files.find? fun (g : String) => w.startsWith g).map fun g => (w.drop g.length).toString)
    for (d, c) in twice do
      let o' := { o with deps := [{ d with ops := [], types := [c] }] }
      if applyReplaces t.code text (replacesFor t o' st i text) (t.ownPath o m) != text then
        throwError apartWhy t c [toString d.model, "another model that this one uses"]
  let typesIn (model module : Name) : DepInfo := ⟨model, module, [], typesOf env st model⟩
  let linked (module : Name) : Bool := source.imports.any (·.2 == t.imported o m (module.components.map toString))
  let named := (below o).filter fun b => if t.links then linked b.module else
    applyReplaces t.code text (replacesFor t { o with deps := [typesIn b.model b.module], cross := [b] } st i text) (t.ownPath o m) != text
  let o := { o with
    deps := (o.deps.map fun d => { d with types := (d.types ++ typesOf env st d.model).eraseDups }) ++ named.map fun b => typesIn b.model b.module
    cross := o.cross ++ named }
  -- (a file that this one doesn't name is not imported: that is an error in Go)
  let names (d : DepInfo) : Bool := if t.links then linked d.module else applyReplaces t.code text (replacesFor t { o with deps := [d] } st i text) (t.ownPath o m) != text
  let imports := (o.deps.filter names).map fun d => (d.model, d.module)
  let reprint := imports != st.deps
  let st := { st with deps := imports }
  let { files, pub, source } ← if reprint then t.files o m st x.roots else pure { files, pub, source }
  let files := if t.links || o.deps.isEmpty then files else transformFiles t o st x.mod i (typesOf env st) files
  -- (what is left of the names that `called` gives is in messages and comments)
  let plainly (s : String) : String := called.foldl (fun s (c, n) => s.replace (t.typeName n) (t.typeName c)) s
  let files := files.map fun (p, s) => (p, plainly s)
  for (c, _) in called do
    if let some m := homeOf (← getEnv) (((x.twinTypes.find? (·.2 == c)).map (·.1)).getD c) then
      let digits := ((apartMark m).drop 1).dropEnd 1 |>.toString
      if files.any fun (_, s) => has s digits then
        throwError "`{c}` is called in {t.name} as another type here is, and the file would have a name for it that no file has. This is a bug of leanto's: please report it; another name for one of the two types gets past it"
  -- the public names by the Lean function they are the code of (`st.plain`)
  let pub := pub.filterMap fun p => (st.plain.toList.find? (·.2 == p.fn)).map fun (l, _) => { p with fn := l.toString }
  smallLog s!"printed {t.name} in {(← IO.monoMsNow) - start} ms"
  let params ← (types.filterMap (·.getAppFn.constName?)).eraseDups.filterMapM fun c => do
    if c == ``Except || Leanto.Schema.builtin c then return none
    let some (.inductInfo iv) := env.find? c | return none
    let ps ← TypeParams.params t.params c iv
    return if ps.isEmpty then none else some (c.toString, ps)
  return { target := t, i, x, o, core, st, files, source, pub, ways, params, copies, recursion := deep }

def Page.output (p : Page) : Output := { size := p.st.fns.size, files := p.files, pub := p.pub, params := p.params, source := p.source }

/-- `FileNames.takes`. -/
def sharedFrom (p : Page) : MetaM (List (Name × Name × Name)) := do
  let env ← getEnv
  return p.o.deps.flatMap fun d => (d.types.filter fun c => (Leanto.declModel env c).isNone).map (·, d.model, d.module)

/-- What the files that call this one must know of its names. -/
def Page.names (p : Page) : MetaM FileNames := do
  let (ns, used) ← p.target.names p.o p.x.parts p.st p.x.roots (p.pub.map (·.name))
  let ns := ns.filter fun (f, _) => !p.st.omitFns.contains f
  return {
    fns := ns.filterMap fun (f, n) => (p.st.plain.toList.find? (·.2 == f)).map fun (l, _) => (l, n)
    calls := ns.filterMap fun (f, n) => (p.st.fns.toList.find? (·.name == f)).map fun g => (n, (callsOf g.code).map fun c => (ns.lookup c).getD c)
    used, twoForms := coreTypes p.st p.x.roots, ways := p.ways
    takes := (← sharedFrom p) }

/-- What the proof about the page's text is given. -/
def Page.printed (p : Page) (env : Environment) (text : String) : Printed :=
  let t := p.target
  let called (path : String) : List (String × String) := p.o.called.flatMap fun (c, n) =>
    let own := ((p.x.twinTypes.find? (·.2 == c)).map (·.1)).getD c
    if (closure p.o.cross).any fun b => some b.model == homeOf env own && t.refer p.o p.x.parts (b.module.components.map toString) == path then
      let (a, b) := (t.typeName n, t.typeName c); [(a, b), (t.coreType a, t.coreType b)] else []
  -- (one that is no model's can be in several of the files)
  let shared (path : String) : List (String × String) := p.o.deps.flatMap fun d =>
    if t.refer p.o p.x.parts (d.module.components.map toString) != path then [] else
      (d.types.filter fun c => (Leanto.declModel env c).isNone).map fun c => (t.typeName c, t.typeName c)
  let pub := p.pub.filterMap fun q => (p.st.plain.toList.find? (·.1.toString == q.fn)).map fun (_, f) => (f, q.name)
  { text, source := p.source, m := p.x.parts, o := p.o, cfg := t.cfg p.st, base := p.core.base, key := t.cfgKey, st := p.st, roots := p.x.all, pubRoots := p.x.roots, pub
    -- (a function that nothing here calls is no part of what is proved: of those files there are the types)
    deps := (t.deps p.o p.i p.x.parts p.o.cross).map fun d => (if p.copies then d.typesOnly else d).withCalled fun path => called path ++ shared path }

/-- What of the text is not as the program says. It takes no proof, so that every gen of the module comes to the same. -/
def Page.differs (p : Page) : MetaM (List String) := do
  let some (_, text) := p.files.head? | return []
  return (← p.target.prove { p.printed (← getEnv) text with look := true }).2

/-- The types whose values `e` makes or looks into, by their labels. -/
partial def opens : E → List String
  | .con l _ es => l :: es.flatMap opens
  | .field l _ e => l :: opens e
  | .case l e as => l :: opens e ++ as.flatMap (opens ·.2)
  | .let_ _ a b => opens a ++ opens b
  | .call _ es | .prim _ es => es.flatMap opens
  | .host f es => opens f ++ es.flatMap opens
  | _ => []

/-- The files whose type `c` the values are of that this one has to do with, where several of the models' files declare one: of a field of
a type that its functions make or look into, and of what the functions that it calls take and give. Where functions look into their
arguments (all but Rust), also those of any type that is in one. `of`: the files that declare a type that is no model's. -/
def givers (t : Target) (o : Opts) (x : Exports) (st : St) (of : Name → List Name) (c : Name) : MetaM (List Name) := do
  let env ← getEnv
  let own := st.fns.toList.filter fun f => !st.omitFns.contains f.name
  let named (c : Name) : Name := ((x.twinTypes.find? (·.2 == c)).map (·.1)).getD c
  let rec within (fuel : Nat) (seen : List String) (t : Ty) : List String := match fuel, t with
    | n + 1, .arr t => within n seen t
    | n + 1, .data l => if seen.contains l then seen else match st.types.find? (·.label == l) with
      | some ti => ti.ctors.foldl (fun seen (_, fs) => fs.foldl (fun seen (_, t) => within n seen t) seen) (l :: seen)
      | none => l :: seen
    | _, _ => seen
  let given := if t.code != "rs" then own.foldl (fun seen f => (f.sig.2 :: f.sig.1).foldl (within 100) seen) [] else []
  let heads := (st.types.toList.filter fun ti => given.contains ti.label || own.any fun f => (opens f.code).contains ti.label).filterMap (·.lean.getAppFn.constName?)
  let calls := (own.flatMap (callsOf ·.code)).filter st.omitFns.contains
  let called := st.plain.toList.filterMap fun (f, n) => if calls.contains n then some f else none
  -- (a type that is no model's is where it is declared: `of`; what is in one of this file's own is this file's)
  let rec go (fuel : Nat) (c : Name) : MetaM (List Name) := match fuel with
    | 0 => pure []
    | fuel + 1 => do
      let mut out := []
      for n in (heads ++ called).eraseDups do
        if named n == named c then continue
        let says ← match env.find? n with
          | some (.inductInfo iv) => iv.ctors.mapM fun cn => return (← getConstInfo cn).type
          | some ci => pure [ci.type]
          | none => pure []
        unless says.any fun e => (typeNames env e).any fun d => named d == named c do continue
        let files ← match homeOf env (named n) with
          | some m => pure (((closure o.cross).find? (·.model == m)).map (·.module)).toList
          | none => match of n with
            | [] => pure []
            | [d] => pure [d]
            | _ => go fuel n
        out := out ++ files.map fun m =>
          ((((closure o.cross).find? (·.module == m)).bind fun b => ((b.namesIn t.code).takes.lookup c).map (·.2)).getD m)
      return out.eraseDups
  go 16 c

/-- The program with the types that those of the models it calls are made of (`sharedTypes`) taken from those models' files: one that this file
declared would be another type than the one in their fields. -/
def sharing (t : Target) (o : Opts) (x : Exports) (core : Core) : MetaM (Opts × Core × List (DepInfo × Name)) := do
  let mut deps := []
  let each ← claims t o x core o.deps
  let all := each.flatMap (·.2)
  -- (what two of the files declare is two types. A map that the host has in another form is one of them wherever it is named; a sum of
  -- Lean's own can be one that has nothing to do with either, and is this file's then)
  let several := all.eraseDups.filter fun c => all.count c > 1
  let map (c : Name) : Bool := x.twinTypes.any (·.2 == c)
  let mut from_ : List (Name × Name) := []
  if t.code != "ts" then for c in several do
    unless map c do match ← givers t o x core.st (fun c => (each.filter (·.2.contains c)).map (·.1.module)) c with
      | [] => pure ()
      | [m] => from_ := (c, m) :: from_
      | ms =>
        throwError apartWhy t c (ms.map toString)
  let mut shared : List Name := []
  let mut twice := []
  for (d, cs) in each do
    let more := cs.filter fun c => !shared.contains c && (map c || !several.contains c || from_.contains (c, d.module))
    shared := shared ++ more
    twice := twice ++ (more.filter fun c => several.contains c && map c).map (d, ·)
    deps := deps ++ [{ d with types := d.types ++ more }]
  if shared.isEmpty then return (o, core, [])
  return ({ o with deps }, { core with st := { core.st with omitTypes := (shared ++ core.st.omitTypes).eraseDups } }, twice)

/-- The program with functions of its own in the place of those that it calls in other models' files, whose types alone it takes from there. -/
def onItsOwn (t : Target) (o : Opts) (x : Exports) (core : Core) : MetaM (Opts × Core × List (DepInfo × Name)) := do
  let env ← getEnv
  let has (m : Name) : Bool := !(typesOf env core.st m).isEmpty
  let st := forPrinters env { o with deps := [] } x core.st
  let deps ← (o.deps.filter fun d => has d.model).mapM fun d => return { d with ops := [], types := typesOf env core.st d.model }
  let deps := (← claims t o x core deps).map fun (d, more) => { d with types := d.types ++ more }
  let all := deps.flatMap (·.types)
  let deps := deps.foldl (init := []) fun ds d => ds ++ [{ d with types := d.types.filter fun c => !ds.any (·.types.contains c) }]
  let twice := deps.flatMap fun d => (d.types.filter fun c => all.count c > 1).map (d, ·)
  let cross := o.cross.filter fun b => (b :: closure [b]).any (has ·.model)
  let omitted := deps.flatMap (·.types) ++ core.st.omitTypes
  return ({ o with deps, cross }, { core with st := { st with omitTypes := omitted.eraseDups, deps := deps.map fun d => (d.model, d.module) } }, twice)

/-- Whether the program has Lean's `Except` from the file that is for all models. -/
def usesExcept (t : Target) (core : Core) : Bool := t.oneExcept && core.st.types.any (·.lean.isAppOf ``Except)

/-- The file with `Except` in it, and nothing else, in the languages `ts` (`ofAll`). -/
def exceptFile (ts : List Target) (o : Opts) : MetaM DepBuild := do
  let x : Exports := { mod := ofAll.module, roots := [] }
  let o := { o with deps := [], cross := [], called := [] }
  let mut out : DepBuild := { module := ofAll.module, model := ofAll.model, results := [] }
  for t in ts, i in [0:ts.length] do
    if !t.oneExcept then out := { out with results := out.results ++ [{ size := 0, files := [], pub := [] }] }; continue
    let st ← translateAll [``Leanto.Core.exceptSample] t.forms
    let page ← printed t i o x { forms := t.forms, base := ofAll.module, st := { st with fns := #[], plain := {} } } []
    out := { out with results := out.results ++ [page.output], names := (t.code, ← page.names) :: out.names }
  return out

/-- The program with `Except` taken from `common`, if it has it. -/
def withExcept (t : Target) (o : Opts) (core : Core) (common : Option DepBuild) : Opts × Core := match common with
  | some b => if !usesExcept t core then (o, core) else
    ({ o with deps := o.deps ++ [ofAll], cross := o.cross ++ [b] },
      { core with st := { core.st with omitTypes := core.st.omitTypes ++ ofAll.types, deps := core.st.deps ++ [(ofAll.model, ofAll.module)] } })
  | none => (o, core)

/-- With the file that has `Except`, which each gen that needs it writes, as it does the runtime. -/
def Page.withCommon (p : Page) (common : Option DepBuild) : Page := Id.run do
  let some b := common | return p
  unless p.st.deps.any (·.2 == b.module) do return p
  let some r := b.results[p.i]? | return p
  return { p with files := p.files ++ r.files.filter fun f => !p.files.any (·.1 == f.1) }

/-- The module's files for the target `t`. A file calls the functions of other models in their files. Where that can't be read back as the
program (a type of Lean's own, that each file declares, comes back from the call; or a name there is another thing's here), it has
functions of its own in their place, of the same Lean. `calls`: it calls them, or is refused. -/
def pageOf (t : Target) (i : Nat) (o : Opts) (x : Exports) (core : Core) (contract : List (Name × List String)) (calls := false) (common : Option DepBuild := none) : MetaM Page := do
  -- (the models below have been built for the other languages too, which have that file)
  let (o, core) := withExcept t (if t.oneExcept then o else { o with cross := o.cross.map (DepBuild.without ofAll.module) }) core common
  let (o', core', twice) ← sharing t o x core
  let page ← printed t i o' x core' contract (twice := twice)
  if calls || o.deps.isEmpty || (← page.differs).isEmpty then return page
  let (o, core, twice) ← onItsOwn t o x core
  let own ← try some <$> printed t i o x core contract (copies := true) (twice := twice) catch e =>
    smallLog s!"with functions of its own: {← e.toMessageData.toString}"
    pure none
  let some own := own | return page
  let not ← own.differs
  unless not.isEmpty do smallLog s!"with functions of its own: not as proved: {", ".intercalate not}"
  -- (if neither is as proved, what stands in the way of this one is what the refusal says)
  return own

/-- A type that is no model's, that two of the models' files declare, where the file isn't what was proved: types of both are in the program. -/
def Page.apart (p : Page) : MetaM (Option String) := do
  if p.target.code == "ts" then return none
  let env ← getEnv
  let each ← claims p.target p.o p.x p.core (p.o.deps.map fun d => { d with types := typesOf env p.st d.model })
  let all := each.flatMap (·.2)
  let some c := all.find? fun c => all.count c > 1 && !p.x.twinTypes.any (·.2 == c) | return none
  return some (apartWhy p.target c ((each.filter (·.2.contains c)).map fun (d, _) => toString d.module))

/-- A class that isn't as this program has it, of a type of another model's that is made of itself: it checks what it is given for the types that
its own model uses it with. (Of the others, it leaves that to the functions: `Dyn.Tree.usesSay`.) -/
def Page.closed (p : Page) (not : List String) : MetaM (Option String) := do
  let env ← getEnv
  return p.o.deps.findSome? fun d => do
    -- (how a class of that file is named where the file is read, and where it is written)
    let qs := [p.target.qualifier p.o d, p.target.refer p.o p.x.parts (d.module.components.map toString) ++ "."]
    let c ← (p.st.types.toList.filterMap (·.lean.getAppFn.constName?)).find? fun c =>
      (match env.find? c with | some (.inductInfo iv) => iv.isRec && iv.numParams != 0 | _ => false) &&
        not.any fun n => qs.any fun q => n.startsWith s!"the class {q}{p.target.typeName c}"
    some s!"{d.module}'s file has {c} for the types that {d.module} uses it with, which it checks, and this model uses it with others: have a function of {d.module} mention it with those too"

/-- Proves that the file's text is the program, and that the program in this language means what the core does. The theorems of the first
kind. -/
def Page.prove (p : Page) : MetaM (List Name) := do
  let t := p.target
  let all := p.x.all.length
  let start ← IO.monoMsNow
  progress s!"proving to {t.name}..."
  -- (before the theorems about the tree: they use that the whole program translates, which this check works out as well)
  let some (_, text) := p.files.head? | throwError "no file"
  -- (the theorems are about the tree)
  if p.source.print.any (· != text) then throwError "the file's text isn't that of its tree, which is a bug in leanto"
  let (thms, not) ← t.prove (p.printed (← getEnv) text)
  smallLog s!"proved {thms.length} of {all} functions to the file's text in {(← IO.monoMsNow) - start} ms; not covered: {", ".intercalate not}"
  let not := not ++ (p.x.roots.filter fun r => !(p.pub.any (·.fn == r.toString))).map (s!"{·}, which isn't exported")
  -- a function that isn't as the proofs say is no code to hand out
  unless not.isEmpty && (t.leavesOutTwins || thms.length == all) do
    let apart ← p.apart
    let (env, closed) := (← getEnv, (← p.closed not).orElse fun _ => apart)
    let why := (closed.orElse fun _ => oddNames env p.st).getD "This is a limit or a bug of leanto's, not a mistake in your Lean: a smaller function, or another name for one that is also a variable's or a field's, can get past it. Please report it, with the function"
    throwError "the file isn't what was proved: {", ".intercalate not}. Nothing was written. {why}"
  let trees ← proveLang t.lang t.ok t.suffix (t.cfg p.st) p.core.base p.st p.x.all (key := t.cfgKey)
  let took := (← IO.monoMsNow) - start
  smallLog s!"proved to {t.name} in {took} ms"
  progress s!"proved to {t.name} in {secs took}"
  unless trees.length == all do throwError "{all} functions but {trees.length} theorems"
  return thms

end Leanto.Cli.Gen
