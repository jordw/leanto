import Lean
/-!
# Host twins: the boundary as Lean

An exported function whose signature holds lists gets a printed wrapper in each language: the
host passes arrays, the core works on lists. To keep that conversion inside the proofs, gen
writes it in Lean and translates it with the rest:

- each type of the user's that holds a list (in a field, or in a type a field names) gets a
  twin, `<module>.host.<Name>`, with arrays where it has lists, and the two conversions
  `<Name>.ofCore` and `<Name>.toCore`;
- each such function `f` gets a twin `<module>.host.<f>Host` over the twins:
  `fun xs => ofCore (f (toCore xs))`.

The printers name a type after the last part of its name, so the twin prints under the
type's own name (the core's as `<Name>Core`), and the wrapper of `f` calls `<f>Host`.

A type with parameters whose own fields hold no list (`Option`, `Except`, `Leanto.Step`) is
mapped through, its arguments' twins in place of its arguments; one whose own fields do
gets a twin with the same parameters. Either is converted where it is used,
constructor by constructor: a conversion of its own would take its arguments' conversions as
functions. A type with fields of its own type has a twin with such fields, converted by recursion, if it has no parameters;
one that is made of itself in another way, or is indexed, has no twin; a function that needs one keeps the
printed conversion, and is refused if it also uses a type that has a twin.
-/
open Lean Meta Elab Command

namespace Leanto.Frontend.HostTwin

/-- Whether `t` holds a list anywhere: in its arguments, or in a field of a type of the
user's it names (followed through, so a record holding a record holding a list counts). -/
partial def holdsList (t : Expr) (seen : NameSet := {}) : MetaM Bool := do
  let t ← whnfR (← instantiateMVars t)
  if t.isAppOf ``List then return true
  for a in t.getAppArgs do
    unless (← inferType a).isSort do continue
    if ← holdsList a seen then return true
  let some c := t.getAppFn.constName? | return false
  if seen.contains c then return false
  if c.getRoot ∈ [`Nat, `Int, `String, `Bool, `Char, `Option, `Prod, `Array, `UInt8, `UInt16, `UInt32, `UInt64] then
    return false
  let some (.inductInfo iv) := (← getEnv).find? c | return false
  for cn in iv.ctors do
    let some (.ctorInfo cv) := (← getEnv).find? cn | continue
    let found ← forallTelescope cv.type fun ys _ => do
      for y in ys do
        if ← holdsList (← inferType y) (seen.insert c) then return true
      return false
    if found then return true
  return false

structure G where
  mod : Name
  /-- each type with a twin, and its twin's name -/
  types : Array (Name × Name) := #[]
  /-- the Lean commands, in order: a type after the twins its fields name -/
  cmds : Array String := #[]

abbrev GM := StateRefT G MetaM

def nameText (n : Name) : String := "_root_." ++ n.toString

def binderText (n : Name) : String := n.eraseMacroScopes.toString

/-- The Lean text of a type: closed, or over a twin's type parameters (by name). -/
partial def tyText (t : Expr) : MetaM String := do
  let t ← instantiateMVars t
  if t.hasLooseBVars then throwError "host twin: a type that depends on a value: {t}"
  -- a function that the host passes, which is passed on as it is
  if let .forallE _ a b .default := t then return s!"({← tyText a}) → ({← tyText b})"
  if t.isFVar then
    unless (← inferType t).isSort do throwError "host twin: a type that depends on a value: {t}"
    return binderText (← t.fvarId!.getUserName)
  match t.getAppFn.constName? with
  | some c =>
    let args ← t.getAppArgs.toList.mapM fun a => do return s!"({← tyText a})"
    -- (`@`: a set's or a map's type also takes the instance for its keys)
    return " ".intercalate ((if args.isEmpty then nameText c else "@" ++ nameText c) :: args)
  | none => throwError "host twin: a type without a name: {t}"

def docText (n : Name) : MetaM String := do
  match ← findDocString? (← getEnv) n with
  | some d => return s!"/--{d}-/\n"
  | none => return ""

/-- Whether a type with parameters is mapped through (its arguments' twins in its place): it
is not recursive and none of its own fields hold a list, only its arguments may. -/
def mapsThrough (c : Name) : MetaM Bool := do
  let some (.inductInfo iv) := (← getEnv).find? c | return false
  if iv.numParams == 0 || iv.numIndices != 0 || iv.isRec then return false
  for cn in iv.ctors do
    let some (.ctorInfo cv) := (← getEnv).find? cn | return false
    let own ← forallTelescope cv.type fun ys _ => ys.anyM fun y => do holdsList (← inferType y)
    if own then return false
  return true

mutual
/-- The twin's type for `t`: arrays for lists, twins for types of the user's that hold lists. -/
partial def hostTy (t : Expr) : GM String := do
  let t ← whnfR (← instantiateMVars t)
  unless ← holdsList t do return ← tyText t
  let args := t.getAppArgs
  match t.getAppFn.constName? with
  | some ``List | some ``Array => return s!"_root_.Array ({← hostTy args[0]!})"
  | some ``Option => return s!"_root_.Option ({← hostTy args[0]!})"
  | some ``Prod => return s!"_root_.Prod ({← hostTy args[0]!}) ({← hostTy args[1]!})"
  | some ``Except => return s!"_root_.Except ({← hostTy args[0]!}) ({← hostTy args[1]!})"
  | some c =>
    if args.isEmpty then return nameText (← twinType c)
    -- with parameters: the type itself (mapped through) or its twin, over the arguments' twins
    let head ← if ← mapsThrough c then pure c else twinType c
    let as ← args.toList.mapM fun a => do
      unless (← inferType a).isSort do throwError "host twin: {c} takes a value"
      return s!"({← hostTy a})"
    return " ".intercalate (nameText head :: as)
  | none => throwError "host twin: a type without a name: {t}"

/-- The twin of a type of the user's that holds lists, declared (with its conversions) once. -/
partial def twinType (c : Name) : GM Name := do
  if let some (_, n) := (← get).types.find? (·.1 == c) then return n
  let env ← getEnv
  let some (.inductInfo iv) := env.find? c | throwError "host twin: {c} is not a type"
  if iv.numIndices != 0 || iv.isNested || iv.all.length > 1 || (iv.isRec && iv.numParams != 0) then throwError "host twin: {c} is recursive or indexed"
  -- named after the module that declares the type: a model that uses another model's type
  -- names the same twin as that model's own gen (and the printers omit it, as the type)
  let home := ((env.getModuleIdxFor? c).bind fun i => env.header.moduleNames[i.toNat]?).getD (← get).mod
  let tw := home ++ `host ++ .str .anonymous c.getString!
  -- its type parameters (types only), and each constructor's fields with their twins' types
  -- (whose commands come first)
  let params ← forallBoundedTelescope iv.type iv.numParams fun ps _ => ps.toList.mapM fun p => do
    unless (← inferType p).isType do throwError "host twin: {c} takes a value"
    return s!" ({binderText (← p.fvarId!.getUserName)} : Type)"
  let ctors ← iv.ctors.mapM fun cn => do
    let some (.ctorInfo cv) := env.find? cn | throwError "host twin: {cn}"
    let fs ← forallTelescope cv.type fun ys _ => (ys.toList.drop iv.numParams).mapM fun y => do
      let ty ← inferType y
      if ty.isConstOf c then return (← y.fvarId!.getUserName, ty, c.getString!)
      return (← y.fvarId!.getUserName, ty, ← hostTy ty)
    return (cn, fs)
  let typeDoc ← docText c
  let decl ← if isStructure env c then
      let [(_, fs)] := ctors | throwError "host twin: {c}"
      let lines ← fs.mapM fun (x, _, h) => do
        let d ← docText (c ++ x)
        return s!"{if d.isEmpty then "" else "  " ++ d}  {binderText x} : {h}"
      pure (s!"{typeDoc}structure {nameText tw}{String.join params} where\n" ++ "\n".intercalate lines)
    else
      let lines ← ctors.mapM fun (cn, fs) => do
        let args := fs.map fun (x, _, h) => s!" ({binderText x} : {h})"
        let d ← docText cn
        return s!"{if d.isEmpty then "" else "  " ++ d}  | {cn.getString!}{String.join args}"
      pure (s!"{typeDoc}inductive {nameText tw}{String.join params} where\n" ++ "\n".intercalate lines)
  modify fun g => { g with cmds := g.cmds.push decl }
  -- a twin with parameters is converted where it is used (`conv`): a conversion of its own
  -- would take the arguments' conversions as functions
  if iv.numParams != 0 then
    modify fun g => { g with types := g.types.push (c, tw) }
    return tw
  -- the conversions, by cases
  let arms (toHost : Bool) : GM String := do
    let as ← ctors.mapM fun (cn, fs) => do
      let xs := (List.range fs.length).map (s!"x{·}")
      let vals ← (fs.zip xs).mapM fun ((_, ty, _), x) => do
        if ty.isConstOf c then return s!"({tw}.{if toHost then "ofCore" else "toCore"} {x})"
        return s!"({← conv toHost ty x})"
      let (from_, to) := if toHost then (cn, tw ++ .str .anonymous cn.getString!) else (tw ++ .str .anonymous cn.getString!, cn)
      return s!"  | {nameText from_}{String.join (xs.map (" " ++ ·))} => {nameText to}{String.join (vals.map (" " ++ ·))}"
    return "\n".intercalate as
  let ofCore := s!"def {nameText tw}.ofCore (x : {nameText c}) : {nameText tw} :=\n  match x with\n{← arms true}"
  let toCore := s!"def {nameText tw}.toCore (x : {nameText tw}) : {nameText c} :=\n  match x with\n{← arms false}"
  modify fun g => { g with types := g.types.push (c, tw), cmds := g.cmds ++ #[ofCore, toCore] }
  return tw

/-- `e` (Lean text) of type `t`, to the twin's type (`toHost`) or back. -/
partial def conv (toHost : Bool) (t : Expr) (e : String) : GM String := do
  let t ← whnfR (← instantiateMVars t)
  unless ← holdsList t do return e
  let args := t.getAppArgs
  match t.getAppFn.constName? with
  | some ``List =>
    let a := args[0]!
    if ← holdsList a then
      let f ← conv toHost a "y"
      return if toHost then s!"(({e}).map (fun y => {f})).toArray" else s!"((({e}).toList).map (fun y => {f}))"
    else return if toHost then s!"({e}).toArray" else s!"({e}).toList"
  | some ``Array =>
    let f ← conv toHost args[0]! "y"
    return s!"(((({e}).toList).map (fun y => {f})).toArray)"
  | some ``Option =>
    let f ← conv toHost args[0]! "y"
    -- the value named before `some` (Go's printer types `some (e)` by the option, not by `e`)
    return s!"(match {e} with | none => none | some y => let z := {f}; some z)"
  | some ``Prod =>
    return s!"({← conv toHost args[0]! s!"({e}).1"}, {← conv toHost args[1]! s!"({e}).2"})"
  | some ``Except =>
    let f ← conv toHost args[0]! "y"
    let g ← conv toHost args[1]! "y"
    return s!"(match {e} with | .error y => let z := {f}; .error z | .ok y => let z := {g}; .ok z)"
  | some c =>
    if args.isEmpty then
      let tw ← twinType c
      return if toHost then s!"({nameText tw}.ofCore {e})" else s!"({nameText tw}.toCore {e})"
    -- a type with parameters, converted here: each constructor's fields converted, into the
    -- same constructor (mapped through) or the twin's
    let target ← if toHost then hostTy t else tyText t
    let other : Name → Name ← if ← mapsThrough c then pure id else do
      let tw ← twinType c
      pure fun cn => tw ++ .str .anonymous cn.getString!
    let (from_, to) : (Name → Name) × (Name → Name) := if toHost then (id, other) else (other, id)
    let some (.inductInfo iv) := (← getEnv).find? c | throwError "host twin: {c}"
    let arms ← iv.ctors.mapM fun cn => do
      let some (.ctorInfo cv) := (← getEnv).find? cn | throwError "host twin: {cn}"
      let fty ← instantiateForall cv.type (args.extract 0 iv.numParams)
      let ftys ← forallTelescope fty fun ys _ => ys.toList.mapM fun y => do return ← instantiateMVars (← inferType y)
      if ftys.any (·.hasFVar) then throwError "host twin: {cn} has a dependent field"
      let xs := (List.range ftys.length).map (s!"x{·}")
      let vals ← (ftys.zip xs).mapM fun (ft, x) => do return s!"({← conv toHost ft x})"
      return s!"| {nameText (from_ cn)}{String.join (xs.map (" " ++ ·))} => {nameText (to cn)}{String.join (vals.map (" " ++ ·))}"
    return s!"((match {e} with {" ".intercalate arms}) : {target})"
  | none => throwError "host twin: a type without a name: {t}"
end

/-- The twin of function `r`, if its signature holds lists: its name and its command. -/
def twinFn (r : Name) : GM (Option (Name × String)) := do
  let some (.defnInfo ci) := (← getEnv).find? r | return none
  unless ci.levelParams.isEmpty do return none
  forallTelescope ci.type fun xs ret => do
    for x in xs do
      unless (← x.fvarId!.getBinderInfo).isExplicit do return none
    let tys ← xs.mapM fun x => (inferType x : MetaM Expr)
    unless (← tys.anyM fun t => (holdsList t : MetaM Bool)) || (← holdsList ret) do return none
    if tys.any (·.hasFVar) || ret.hasFVar then return none
    let ps ← (tys.toList.zipIdx).mapM fun (ty, i) => do return s!"(x{i} : {← hostTy ty})"
    let args ← (tys.toList.zipIdx).mapM fun (ty, i) => do return s!"({← conv false ty s!"x{i}"})"
    let call := s!"({nameText r}{String.join (args.map (" " ++ ·))})"
    -- of a pair each half is converted: it is named, so that it is worked out once (and so that the kernel needn't work
    -- out a constant to see that it is a pair)
    let body ← if (← whnfR ret).isAppOf ``Prod && (← holdsList ret) then pure s!"let pair := {call}; {← conv true ret "pair"}" else conv true ret call
    let base := r.getString! ++ "Host"
    let cmds := (← get).cmds
    let taken (s : String) : Bool := cmds.any fun c => c.startsWith s!"def {s} "
    let n := (List.range 100).foldl (fun acc i => if taken acc then base ++ toString (i + 2) else acc) base
    return some ((← get).mod ++ `host ++ .str .anonymous n,
      s!"def {n} {" ".intercalate ps} : {← hostTy ret} :=\n  {body}")

/-- The twins for `roots`: the environment with them, each function's twin, each type's twin.
A function whose twin can't be made (a type with parameters) is left out, with its types. -/
def make (env : Environment) (mod : Name) (roots : List Name) (run1 : ∀ {α}, Environment → MetaM α → IO (Except String α))
    (runCommands : ∀ {α}, Environment → CommandElabM α → IO (Except String (Environment × α))) :
    IO (Except String (Environment × List (Name × Name) × List (Name × Name))) := do
  let gen : MetaM (G × List (Name × Name)) := do
    let mut g : G := { mod }
    let mut fns := []
    let mut failed : List (Name × String) := []
    for r in roots do
      -- each function on its own: one that fails leaves no trace
      try
        let (res, g') ← (twinFn r).run g
        if let some (n, cmd) := res then
          g := { g' with cmds := g'.cmds.push cmd }
          fns := fns ++ [(r, n)]
      catch e => failed := failed ++ [(r, ← e.toMessageData.toString)]
    -- a function without a twin keeps the printed conversion, which a type with a twin no
    -- longer has
    for (r, why) in failed do
      let some ci := (← getEnv).find? r | continue
      if let some c := ci.type.getUsedConstants.find? (fun c => g.types.any (·.1 == c)) then
        throwError "{r}: its boundary can't be proved ({why}), and it uses {c}, whose boundary is"
    return (g, fns)
  match ← run1 env gen with
  | .error e => return .error e
  | .ok (g, fns) =>
    if fns.isEmpty then return .ok (env, [], [])
    let ns := mod ++ `host
    -- never compiled (gen translates them)
    let src := #[s!"namespace {ns}", "noncomputable section"] ++ g.cmds ++ #["end", s!"end {ns}"]
    let elab_ : CommandElabM Unit := do
      for s in src do
        match Parser.runParserCategory (← getEnv) `command s "<leanto host twins>" with
        | .ok stx => elabCommand stx
        | .error e => throwError "host twins: {e}\n{s}"
    match ← runCommands env elab_ with
    | .error e => return .error s!"host twins: {e}"
    | .ok (env', _) => return .ok (env', fns, g.types.toList)

end Leanto.Frontend.HostTwin
