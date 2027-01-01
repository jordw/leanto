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
functions. A type that is made of itself (in its fields, in a list of a field, or with others that are made of it) has such a twin too,
converted by recursion: with parameters, by functions of its own for each choice of them. One with an index has no twin; a function that
needs one keeps the printed conversion, and is refused if it also uses a type that has a twin.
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
  /-- the types whose twins or conversions are being written: these name themselves -/
  now : List Name := []
  /-- the types, with their arguments, whose conversions are being written -/
  doing : List Expr := []
  /-- those of them whose twins are -/
  writing : List Name := []
  /-- the recursive types at which there are conversions, and what those are called after `ofCore` -/
  at_ : Array (String × String) := #[]
  /-- the conversions that are being written (their type and twin, and what follows `ofCore`), and those of an
  option that they call for what is in a list (`optionIn`) -/
  group : Option (Name × Name × String) := none
  options : Array (String × String × String) := #[]

abbrev GM := StateRefT G MetaM

/-- A part of a name, as it is written in Lean: in `«»`, so that a keyword (`«class»`) or a name with a space is one too. -/
def part (s : String) : String := "«" ++ s ++ "»"

def quoted (n : Name) : String := ".".intercalate (n.components.map fun c => part (c.toString (escape := false)))

def nameText (n : Name) : String := "_root_." ++ quoted n

def binderText (n : Name) : String := quoted n.eraseMacroScopes

/-- The type `t` with each `abbrev` in it written out, so that a type is the same one however it is written. -/
def written (t : Expr) : MetaM Expr := do
  Meta.transform (← instantiateMVars t) (pre := fun e => do
    if e.isFVar || e.isSort then return .continue
    let e' ← whnfR e
    return if e' == e then .continue else .visit e')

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

/-- Whether values of a type have others of it inside: conversions of such a type are functions that call themselves. -/
def recursive (iv : InductiveVal) : Bool := iv.isRec || iv.isNested || iv.all.length > 1

/-- Whether a type with parameters is mapped through (its arguments' twins in its place): it
is not recursive and none of its own fields hold a list, only its arguments may. -/
def mapsThrough (c : Name) : MetaM Bool := do
  let some (.inductInfo iv) := (← getEnv).find? c | return false
  if iv.numParams == 0 || iv.numIndices != 0 || recursive iv then return false
  for cn in iv.ctors do
    let some (.ctorInfo cv) := (← getEnv).find? cn | return false
    let own ← forallTelescope cv.type fun ys _ => ys.anyM fun y => do holdsList (← inferType y)
    if own then return false
  return true

/-- Whether a type made of itself is its own twin, over its arguments' twins: a `Map`, which is the runtime's in every language. Only its
conversions are written. -/
def itself (c : Name) : Bool := c == `Leanto.Map

/-- Commands that are one, if each needs the others. -/
def together (cmds : List String) : String := match cmds with | [c] => c | _ => "mutual\n" ++ "\n".intercalate cmds ++ "\nend"

/-- Whether a type has a twin whatever its arguments are: one without parameters, or one that holds a list in its own fields or in those
of a type that it is declared with. A `Map` has none: a map of numbers stays the map that it is, beside one whose values hold lists. -/
def always (c : Name) : MetaM Bool := do
  let some (.inductInfo iv) := (← getEnv).find? c | return true
  if iv.numParams == 0 then return true
  iv.all.anyM fun c => do
    let some (.inductInfo iv) := (← getEnv).find? c | return true
    iv.ctors.anyM fun cn => do
      let some (.ctorInfo cv) := (← getEnv).find? cn | return true
      forallTelescope cv.type fun ys _ => ys.anyM fun y => do holdsList (← inferType y)

/-- Whether `t` is converted: it holds a list, or a type that has a twin. (Of types that are made of each other all have one.) -/
def converted (t : Expr) : GM Bool := do
  if ← holdsList t then return true
  let { types, writing, .. } ← get
  let t ← instantiateMVars t
  -- (in the twin that is being written, over its parameters, the type is the twin)
  t.getUsedConstants.anyM fun c => return types.any (·.1 == c) && (writing.contains c || (← always c))

/-- The name of a type or a conversion, in the commands: those that are being written go by their names alone. -/
def ref (c n : Name) : GM String := return if (← get).now.contains c then quoted n else nameText n

mutual
/-- The twin's type for `t`: arrays for lists, twins for types of the user's that hold lists. -/
partial def hostTy (t : Expr) : GM String := do
  let t ← written t
  unless ← converted t do return ← tyText t
  let args := t.getAppArgs
  match t.getAppFn.constName? with
  | some ``List | some ``Array => return s!"_root_.Array ({← hostTy args[0]!})"
  | some ``Option => return s!"_root_.Option ({← hostTy args[0]!})"
  | some ``Prod => return s!"_root_.Prod ({← hostTy args[0]!}) ({← hostTy args[1]!})"
  | some ``Except => return s!"_root_.Except ({← hostTy args[0]!}) ({← hostTy args[1]!})"
  | some c =>
    if args.isEmpty then let tw ← twinType c; return ← ref c tw
    -- with parameters: the type itself (mapped through) or its twin, over the arguments' twins
    let head ← if itself c || (← mapsThrough c) then pure (nameText c) else do let tw ← twinType c; ref c tw
    let as ← args.toList.mapM fun a => do
      unless (← inferType a).isSort do throwError "host twin: {c} takes a value"
      return s!"({← hostTy a})"
    return " ".intercalate (head :: as)
  | none => throwError "host twin: a type without a name: {t}"

/-- The twin of a type of the user's that holds lists, declared (with its conversions) once, with those that it is declared with. -/
partial def twinType (c : Name) : GM Name := do
  if let some (_, n) := (← get).types.find? (·.1 == c) then return n
  let env ← getEnv
  let some (.inductInfo iv) := env.find? c | throwError "host twin: {c} is not a type"
  if iv.numIndices != 0 then throwError "host twin: {c} is indexed"
  -- named after the module that declares the type: a model that uses another model's type
  -- names the same twin as that model's own gen (and the printers omit it, as the type)
  let home := ((env.getModuleIdxFor? c).bind fun i => env.header.moduleNames[i.toNat]?).getD (← get).mod
  -- (`Leanto.Map` and `Set` were declared in Leanto/Core/Lib.lean, and TypeScript's files have the twin's name in them: it stays)
  let home := if home == `Leanto.Core.Collections then `Leanto.Core.Lib else home
  let twinOf (c : Name) : Name := home ++ `host ++ .str .anonymous c.getString!
  if itself c then
    modify fun g => { g with types := g.types.push (c, twinOf c) }
    return twinOf c
  let now := (← get).now
  -- (a type that isn't made of itself is named once its twin is there, after those of its fields)
  if recursive iv then modify fun g => { g with types := g.types ++ (iv.all.map fun c => (c, twinOf c)).toArray, now := iv.all ++ now }
  let writing := (← get).writing
  modify fun g => { g with writing := iv.all }
  let decls ← iv.all.mapM fun c => do
    let some (.inductInfo iv) := env.find? c | throwError "host twin: {c} is not a type"
    let tw := twinOf c
    -- its type parameters (types only), and each constructor's fields with their twins' types
    -- (whose commands come first)
    let params ← forallBoundedTelescope iv.type iv.numParams fun ps _ => ps.toList.mapM fun p => do
      unless (← inferType p).isType do throwError "host twin: {c} takes a value"
      return s!" ({binderText (← p.fvarId!.getUserName)} : Type)"
    let ctors ← iv.ctors.mapM fun cn => do
      let some (.ctorInfo cv) := env.find? cn | throwError "host twin: {cn}"
      let fs ← forallTelescope cv.type fun ys _ => (ys.toList.drop iv.numParams).mapM fun y => do
        return (← y.fvarId!.getUserName, ← hostTy (← inferType y))
      return (cn, fs)
    let typeDoc ← docText c
    if isStructure env c then
      let [(_, fs)] := ctors | throwError "host twin: {c}"
      let lines ← fs.mapM fun (x, h) => do
        let d ← docText (c ++ x)
        return s!"{if d.isEmpty then "" else "  " ++ d}  {binderText x} : {h}"
      return s!"{typeDoc}structure {nameText tw}{String.join params} where\n" ++ "\n".intercalate lines
    else
      let lines ← ctors.mapM fun (cn, fs) => do
        let args := fs.map fun (x, h) => s!" ({binderText x} : {h})"
        let d ← docText cn
        return s!"{if d.isEmpty then "" else "  " ++ d}  | {part cn.getString!}{String.join args}"
      return s!"{typeDoc}inductive {nameText tw}{String.join params} where\n" ++ "\n".intercalate lines
  modify fun g => { g with cmds := g.cmds.push (together decls), now, writing }
  if !recursive iv then modify fun g => { g with types := g.types.push (c, twinOf c) }
  -- a twin with parameters is converted where it is used (`conv`): a conversion of its own
  -- would take the arguments' conversions as functions
  if iv.numParams == 0 then conversions (mkConst c) ""
  return twinOf c

/-- The conversions of the type `t`, and of those that it is declared with, at `t`'s arguments: `<Twin>.ofCore`, `<Twin>.toCore`, and
`suffix`. -/
partial def conversions (t : Expr) (suffix : String) : GM Unit := do
  let .const c us := t.getAppFn | throwError "host twin: a type without a name: {t}"
  let some (.inductInfo iv) := (← getEnv).find? c | throwError "host twin: {c}"
  let args := t.getAppArgs
  let (now, doing) := ((← get).now, (← get).doing)
  if recursive iv then modify fun g => { g with now := iv.all ++ now }
  modify fun g => { g with doing := iv.all.map (fun c => mkAppN (mkConst c us) args) ++ doing }
  let outer := ((← get).group, (← get).options)
  let some (_, tw0) := (← get).types.find? (·.1 == iv.all.head!) | throwError "host twin: {c}"
  for toHost in [true, false] do
    modify fun g => { g with group := some (iv.all.head!, tw0, suffix), options := #[] }
    let defs ← iv.all.mapM fun c => do
      let t := mkAppN (mkConst c us) args
      let some (.inductInfo iv) := (← getEnv).find? c | throwError "host twin: {c}"
      let some (_, tw) := (← get).types.find? (·.1 == c) | throwError "host twin: {c}"
      let arms ← iv.ctors.mapM fun cn => do
        let ftys ← fieldsAt cn iv args
        let xs := (List.range ftys.length).map (s!"x{·}")
        let vals ← (ftys.zip xs).mapM fun (ty, x) => do return s!"({← conv toHost ty x})"
        let twn := if itself c then cn else tw ++ .str .anonymous cn.getString!
        let (from_, to) := if toHost then (cn, twn) else (twn, cn)
        return s!"  | {nameText from_}{String.join (xs.map (" " ++ ·))} => {nameText to}{String.join (vals.map (" " ++ ·))}"
      let there ← if args.isEmpty then pure (nameText tw) else hostTy t
      let here ← tyText t
      let (a, b) := if toHost then (here, there) else (there, here)
      -- (each is of a smaller value: what is in a list, an array, an option or a pair of a field)
      let ends := if iv.isNested || iv.all.length > 1 then "\ntermination_by sizeOf x\ndecreasing_by all_goals leanto_part_smaller" else ""
      return s!"def {nameText tw}.{if toHost then "ofCore" else "toCore"}{suffix} (x : {a}) : {b} :=\n  match x with\n{"\n".intercalate arms}{ends}"
    let options := (← get).options.toList.map (·.2.2)
    modify fun g => { g with cmds := g.cmds.push (together (defs ++ options)) }
  modify fun g => { g with now, doing, group := outer.1, options := outer.2 }

/-- The conversion of an option of a recursive type that is in a list, as a function of its own beside those that call
it: the proof that they end needs to know what the value was taken out of, which its own `match` says and one in the
function given to `List.map` does not. -/
partial def optionIn (toHost : Bool) (t : Expr) : GM String := do
  let some (c, tw, suffix) := (← get).group | throwError "host twin: an option outside of a conversion"
  let here ← tyText t
  let there ← hostTy t
  let (a, b) := if toHost then (here, there) else (there, here)
  let name := if toHost then "ofCore" else "toCore"
  if let some (_, n, _) := (← get).options.find? (·.1 == a) then return s!"{← ref c tw}.{n}"
  let n := s!"{name}{suffix}Option{(← get).options.size + 1}"
  -- listed before its body, which may come back to it
  modify fun g => { g with options := g.options.push (a, n, "") }
  let k := (← get).options.size - 1
  let f ← conv toHost t.getAppArgs[0]! "y"
  let text := s!"def {nameText tw}.{n} (x : {a}) : {b} :=\n  match x with | none => none | some y => let z := {f}; some z\ntermination_by sizeOf x\ndecreasing_by all_goals leanto_part_smaller"
  modify fun g => { g with options := g.options.set! k (a, n, text) }
  return s!"{← ref c tw}.{n}"

/-- `e` (Lean text) of type `t`, to the twin's type (`toHost`) or back. -/
partial def conv (toHost : Bool) (t : Expr) (e : String) (inList : Bool := false) : GM String := do
  let t ← written t
  unless ← converted t do return e
  let args := t.getAppArgs
  match t.getAppFn.constName? with
  | some ``List =>
    let a := args[0]!
    if ← converted a then
      let f ← conv toHost a "y" true
      return if toHost then s!"(({e}).map (fun y => {f})).toArray" else s!"((({e}).toList).map (fun y => {f}))"
    else return if toHost then s!"({e}).toArray" else s!"({e}).toList"
  | some ``Array =>
    let f ← conv toHost args[0]! "y" true
    return s!"(((({e}).toList).map (fun y => {f})).toArray)"
  | some ``Option =>
    let now := (← get).now
    if inList && args[0]!.getUsedConstants.any now.contains then return s!"({← optionIn toHost t} {e})"
    let f ← conv toHost args[0]! "y"
    -- the value named before `some` (Go's printer types `some (e)` by the option, not by `e`)
    return s!"(match {e} with | none => none | some y => let z := {f}; some z)"
  | some ``Prod =>
    return s!"({← conv toHost args[0]! s!"({e}).1" inList}, {← conv toHost args[1]! s!"({e}).2" inList})"
  | some ``Except =>
    let f ← conv toHost args[0]! "y"
    let g ← conv toHost args[1]! "y"
    return s!"(match {e} with | .error y => let z := {f}; .error z | .ok y => let z := {g}; .ok z)"
  | some c =>
    let name := if toHost then "ofCore" else "toCore"
    if args.isEmpty then
      let tw ← twinType c
      return s!"({← ref c tw}.{name} {e})"
    let some (.inductInfo iv) := (← getEnv).find? c | throwError "host twin: {c}"
    if recursive iv then
      let tw ← twinType c
      -- (one for the types that are declared together)
      let key ← tyText (mkAppN (mkConst iv.all.head! t.getAppFn.constLevels!) args)
      if let some (_, suffix) := (← get).at_.find? (·.1 == key) then return s!"({← ref c tw}.{name}{suffix} {e})"
      -- (one that is being converted already is a part of the value itself; of any other the translator refuses such a type, and says so)
      let doing := (← get).doing
      if let some a := args.find? fun a => (a.find? doing.contains).isSome then
        throwError "`{c}` is a type made of itself, and here it holds `{a}`, which in turn holds this `{c}`. Declare a type of your own in the place of one of the two (for a `Map`, a list of pairs)"
      let suffix := toString ((← get).at_.size + 1)
      modify fun g => { g with at_ := g.at_.push (key, suffix) }
      conversions t suffix
      return s!"({← ref c tw}.{name}{suffix} {e})"
    -- a type with parameters, converted here: each constructor's fields converted, into the
    -- same constructor (mapped through) or the twin's
    let target ← if toHost then hostTy t else tyText t
    let other : Name → Name ← if ← mapsThrough c then pure id else do
      let tw ← twinType c
      pure fun cn => tw ++ .str .anonymous cn.getString!
    let (from_, to) : (Name → Name) × (Name → Name) := if toHost then (id, other) else (other, id)
    let arms ← iv.ctors.mapM fun cn => do
      opened c cn iv args
      let ftys ← fieldsAt cn iv args
      let xs := (List.range ftys.length).map (s!"x{·}")
      let vals ← (ftys.zip xs).mapM fun (ft, x) => do return s!"({← conv toHost ft x})"
      return s!"| {nameText (from_ cn)}{String.join (xs.map (" " ++ ·))} => {nameText (to cn)}{String.join (vals.map (" " ++ ·))}"
    return s!"((match {e} with {" ".intercalate arms}) : {target})"
  | none => throwError "host twin: a type without a name: {t}"

/-- A type made of itself in a field of `cn`, over the parameters of its type `c` (`Tree α`), is written once, as the type that it is or
as its twin: with `args` it would have to be the twin, and it is not. -/
partial def opened (c cn : Name) (iv : InductiveVal) (args : Array Expr) : GM Unit := do
  let some (.ctorInfo cv) := (← getEnv).find? cn | return
  forallBoundedTelescope cv.type iv.numParams fun ps rest => forallTelescope rest fun ys _ => do
    for y in ys do
      let mut todo := [← inferType y]
      while !todo.isEmpty do
        let t := todo.head!
        todo := todo.tail ++ t.getAppArgs.toList
        let some d := t.getAppFn.constName? | continue
        let some (.inductInfo iv) := (← getEnv).find? d | continue
        if recursive iv && !itself d && ![``List, ``Array].contains d && ps.any (fun p => t.containsFVar p.fvarId!) && !(← converted t) then
          let used := t.replaceFVars ps args
          if ← converted used then
            throwError "`{c}` has a `{t}` in it, for any type, and is used here where that is `{used}`, whose values are other ones to the host (a list is an array there). Declare a type of its own for this use, with that field"

/-- The types of the fields of `cn` where its type has the arguments `args`. -/
partial def fieldsAt (cn : Name) (iv : InductiveVal) (args : Array Expr) : GM (List Expr) := do
  let some (.ctorInfo cv) := (← getEnv).find? cn | throwError "host twin: {cn}"
  let ftys ← forallTelescope (← instantiateForall cv.type (args.extract 0 iv.numParams)) fun ys _ => ys.toList.mapM fun y => do
    return ← instantiateMVars (← inferType y)
  if ftys.any (·.hasFVar) then throwError "host twin: {cn} has a dependent field"
  return ftys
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
    let taken (s : String) : Bool := cmds.any fun c => c.startsWith s!"def {part s} "
    let n := (List.range 100).foldl (fun acc i => if taken acc then base ++ toString (i + 2) else acc) base
    return some ((← get).mod ++ `host ++ .str .anonymous n,
      s!"def {part n} {" ".intercalate ps} : {← hostTy ret} :=\n  {body}")

/-- The twins for `roots`: the environment with them, each function's twin, each type's twin.
A function whose twin can't be made (a type with parameters) is left out, with its types; `whyNot` gets why. -/
def make (env : Environment) (mod : Name) (roots : List Name) (run1 : ∀ {α}, Environment → MetaM α → IO (Except String α))
    (runCommands : ∀ {α}, Environment → CommandElabM α → IO (Except String (Environment × α)))
    (whyNot : Option (IO.Ref (List (Name × String))) := none) :
    IO (Except String (Environment × List (Name × Name) × List (Name × Name))) := do
  let gen : MetaM (G × List (Name × Name) × List (Name × String)) := do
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
    return (g, fns, failed)
  match ← run1 env gen with
  | .error e => return .error e
  | .ok (g, fns, failed) =>
    if let some r := whyNot then r.set failed
    if fns.isEmpty then return .ok (env, [], [])
    let ns := mod ++ `host
    -- never compiled (gen translates them)
    let src := #[s!"namespace {quoted ns}", "noncomputable section"] ++ g.cmds ++ #["end", s!"end {quoted ns}"]
    let elab_ : CommandElabM Unit := do
      for s in src do
        match Parser.runParserCategory (← getEnv) `command s "<leanto host twins>" with
        | .ok stx => elabCommand stx
        | .error e => throwError "host twins: {e}\n{s}"
    match ← runCommands env elab_ with
    | .error e => return .error s!"host twins: {e}"
    | .ok (env', _) => return .ok (env', fns, g.types.toList.filter (!itself ·.1))

end Leanto.Frontend.HostTwin
