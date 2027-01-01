import Lean
/-!
# Which branches of a model the tests of it take

A model says what a language does, and is trusted: programs that run in both are what holds it to the language. That shows
nothing of a branch that no program takes. `cover_model "<file>" as <Name>` reads the model's own source and declares its functions
again, in the namespace `<Name>` beside the model's, where each branch notes that it was taken (`hit`). So there is no list of the
rules to keep, and a new one is asked for as soon as it is written. `<Name>.rules` has the branches, by where they begin.

A branch is a side of an `if`, or an arm of a `match`, that isn't itself one of those. One that is just `none` is no rule:
there the model says nothing, so there is nothing to compare. A function in the namespace of a type of the model's isn't covered, unless
`dots T.f n` names it (it has `n` arguments before the `T`), nor is
what has proofs in it (how a language holds values).

With `broken` after the name, the functions can be run with one thing wrong too: `+` for `-`, `<` for `≤`, a condition turned around, two
arguments changed for each other. `<Name>.faults` has those that make sense to Lean, and `withFault k` runs the model with the fault `k`.
A model that is wrong in such a way has to say something that the language doesn't do, or the programs wouldn't show that the model is right.
-/
open Lean Elab Command
namespace Small.Cover

/-- How many functions are made at random for each language, unless a number is given. It isn't what says that a model is tested:
that every branch is taken does, whatever the number. More, or another seed, look for what no one thought of. -/
def programs : Nat := 300

initialize hits : IO.Ref (Std.HashSet Nat) ← IO.mkRef {}
@[never_extract, noinline] unsafe def hitNow {α : Type} (k : Nat) (x : α) : α := unsafeBaseIO do hits.modify (·.insert k); return x
/-- `x`; when it runs, `k` was taken. -/
@[implemented_by hitNow] def hit {α : Type} (_k : Nat) (x : α) : α := x

/-- What `f` gives, and the branches that were taken for it. (`f` is a function so that it runs here.) -/
@[noinline] def taking {α : Type} (f : Unit → α) : IO (α × Std.HashSet Nat) := do
  hits.set {}
  let x ← IO.lazyPure f
  return (x, ← hits.get)

/-- The fault that is there now (0: none), those whose place was come by, and, while the model is read, those that Lean accepts. -/
initialize active : IO.Ref Nat ← IO.mkRef 0
initialize passed : IO.Ref (Std.HashSet Nat) ← IO.mkRef {}
initialize accepted : IO.Ref (Std.HashSet Nat) ← IO.mkRef {}
@[never_extract, noinline] unsafe def altNow {α : Type} (k : Nat) (x y : Unit → α) : α := unsafeBaseIO do
  passed.modify (·.insert k)
  if (← active.get) == k then return y () else return x ()
/-- `x`; with the fault `k`, `y`. -/
@[implemented_by altNow] def alt {α : Type} (_k : Nat) (x _y : Unit → α) : α := x ()
/-- (a condition that is no `if`'s: what it is, is worked out) -/
instance {k : Nat} {p q : Prop} [hp : Decidable p] [hq : Decidable q] : Decidable (alt k (fun _ => p) (fun _ => q)) :=
  match h : alt (α := Bool) k (fun _ => @decide p hp) (fun _ => @decide q hq) with
  | true => .isTrue (@of_decide_eq_true p hp h)
  | false => .isFalse (@of_decide_eq_false p hp h)
/-- An exponent. With a fault it can be a number that is no width: 2 to the power of it wouldn't fit in any memory. -/
def width (n : Nat) : Nat := if n ≤ 4096 then n else 0
/-- What `f` gives with the fault `k`, and the faults whose places were come by. -/
@[noinline] def withFault {α : Type} (k : Nat) (f : Unit → α) : IO (α × Std.HashSet Nat) := do
  passed.set {}; active.set k
  let x ← IO.lazyPure f
  active.set 0
  return (x, ← passed.get)

/-- `alt` of `x` and `y`, or `x` alone where `y` has no such type, or is the same. -/
syntax (name := altStx) "alt% " num ppSpace term:max ppSpace term:max : term
open Term Meta in
@[term_elab altStx] def elabAlt : TermElab := fun s expected? => do
  let k := s[1].isNatLit?.getD 0
  -- (what it has to be may be known later)
  if let some t := expected? then if (← instantiateMVars t).hasExprMVar then tryPostpone
  let before ← saveState
  let x ← elabTerm s[2] expected?
  synthesizeSyntheticMVars
  if (← instantiateMVars x).hasExprMVar && (← read).mayPostpone then
    before.restore
    tryPostpone
  synthesizeSyntheticMVarsNoPostponing
  let x ← instantiateMVars x
  let t ← instantiateMVars (← inferType x)
  let saved ← saveState
  let said := (← getThe Core.State).messages
  modifyThe Core.State ({ · with messages := {} })
  let y? ← try
      let y ← withoutErrToSorry <| elabTermEnsuringType s[3] t
      synthesizeSyntheticMVarsNoPostponing
      let y ← instantiateMVars y
      -- (what is put off and then fails is only logged)
      if (← getThe Core.State).messages.hasErrors || y.hasExprMVar || y.hasSorry || y == x || t.hasExprMVar then pure none else pure (some y)
    catch _ => pure none
  modifyThe Core.State ({ · with messages := said })
  let some y := y? | do saved.restore; accepted.modify (·.erase k); return x
  let u := Lean.mkConst ``Unit
  let e ← mkAppM ``alt #[mkRawNatLit k, .lam `_u u x .default, .lam `_u u y .default]
  accepted.modify (·.insert k)
  return e

/-- Something wrong that can be put in the model. -/
structure Fault where
  id : Nat
  line : Nat
  fn : String
  text : String
def Fault.name (f : Fault) : String := s!"{f.fn}: {f.text}"

/-- What is written in place of `s` itself, and how it is told. -/
def wrongs (s : Syntax) : CommandElabM (List (String × Syntax)) := do
  let one (how : String) (t : CommandElabM Term) : CommandElabM (List (String × Syntax)) := return [(how, (← t).raw)]
  match s with
  | `($a + $b) => one "-" `(($a - $b))
  | `($a - $b) => one "+" `(($a + $b))
  | `($a * $b) => one "+" `(($a + $b))
  | `($a / $b) => one "*" `(($a * $b))
  | `($a % $b) => return (← one "no %" `($a)) ++ (← one "/" `(($a / $b)))
  | `($a ^^^ $b) => one "|||" `(($a ||| $b))
  | `($a &&& $b) => one "|||" `(($a ||| $b))
  | `($a >>> $b) => one "<<<" `(($a <<< $b))
  | `($a ++ $b) => return (← one "turned around" `(($b ++ $a))) ++ (← one "the first alone" `($a))
  | `($a && $b) => one "||" `(($a || $b))
  | `($a || $b) => one "&&" `(($a && $b))
  | `(!$a) => one "no !" `($a)
  | `($a < $b) => one "≤" `(($a ≤ $b))
  | `($a ≤ $b) => one "<" `(($a < $b))
  | `($a ∧ $b) => one "∨" `(($a ∨ $b))
  | `($a ∨ $b) => one "∧" `(($a ∧ $b))
  | `(true) => one "false" `(false)
  | `(false) => one "true" `(true)
  | `($n:num) => one s!"{n.getNat + 1}" `($(quote (n.getNat + 1)))
  | `(.next $x) => one ".cont" `(.cont $x)
  | `(.cont $x) => one ".next" `(.next $x)
  | `($f $as*) => do
    let mut out := []
    for i in [0:as.size - 1] do
      out := out ++ (← one s!"arguments {i + 1} and {i + 2} changed for each other" `(($f $((as.set! i as[i + 1]!).set! (i + 1) as[i]!)*)))
    if as.size == 1 && as[0]!.raw.getKind != ``Parser.Term.fun then out := out ++ (← one "its argument alone" `($(as[0]!)))
    return out
  | `($x:ident) => match x.getId with
    | .str p "reverse" => if p.isAnonymous then return [] else one "not reversed" `($(mkIdent p))
    | _ => return []
  | _ => return []
/-- `s` with one thing wrong, somewhere in it, in every way. -/
partial def wrongsIn (s : Syntax) : CommandElabM (List (String × Syntax)) := do
  -- (what notes that a branch was taken is no part of the model)
  if s.isOfKind ``Parser.Term.app && s[0].getId.eraseMacroScopes == `Small.Cover.hit then
    return (← wrongsIn s[1][1]).map fun (how, t) => (how, s.setArg 1 (s[1].setArg 1 t))
  let mut out := (← wrongs s).map fun (how, t) => (s!"{told s}, {how}", t)
  for i in [0:s.getNumArgs] do out := out ++ (← wrongsIn s[i]).map fun (how, t) => (how, s.setArg i t)
  return out
where
  told (s : Syntax) : String := " ".intercalate (unhit (((((s.reprint.getD "").replace "\n" " ").splitOn " ")).filter (· != "")))
  unhit : List String → List String
    | w :: k :: ws => if w.endsWith "Small.Cover.hit" then (w.dropEnd 15).toString :: unhit ws else w :: unhit (k :: ws)
    | ws => ws

structure Rule where
  at_ : Nat
  line : Nat
  /-- the function that it is in -/
  fn : String
  text : String
def Rule.name (r : Rule) : String := s!"{r.fn}: {r.text}"

def branching (s : Syntax) : Bool := [``Parser.Term.match, ``termIfThenElse, ``Parser.Term.do].contains s.getKind
def refuses (s : Syntax) : Bool := s.isIdent && [`Option.none, `none].contains s.getId || s.getKind == ``Parser.Term.dotIdent && s[1].getId == `none
partial def proves (s : Syntax) : Bool := s.getKind == ``Parser.Term.byTactic || s.getArgs.any proves

/-- A function `T.f` of a type `T` that the model is given: `x.f` would be the model's own, so it is written out, with `x` as the
argument after `before` others. -/
structure Dot where
  type : Name
  f : Name
  before : Nat
/-- `x.f a` as `T.f a x`, where `f` is one of `dots`. -/
partial def undot (dots : List Dot) (s : Syntax) : CommandElabM Syntax := do
  let find (i : Syntax) : Option (Dot × Name × List Name) :=
    let parts := i.getId.components
    parts.zipIdx.findSome? fun (c, k) => if k == 0 then none else (dots.find? (·.f == c)).bind fun d =>
      if parts.take k == [d.type] then none else some (d, (parts.take k).foldl (· ++ ·) .anonymous, parts.drop (k + 1))
  let after (e : Term) (fs : List Name) : CommandElabM Term := fs.foldlM (fun e f => `($e.$(mkIdent f):ident)) e
  match s with
  | .node i k args =>
    if k == ``Parser.Command.declId then return s
    if k == ``Parser.Term.app then if let some (d, x, []) := find args[0]! then
      let as ← args[1]!.getArgs.mapM (undot dots)
      let as := (as.toList.take d.before ++ [(mkIdent x : Syntax)] ++ as.toList.drop d.before).toArray.map (⟨·⟩ : Syntax → Term)
      return ← `(($(mkIdent (d.type ++ d.f)) $as*))
    return .node i k (← args.mapM (undot dots))
  | .ident .. => match find s with
    | some (d, x, fs) => if d.before == 0 then after (← `(($(mkIdent (d.type ++ d.f)) $(mkIdent x)))) fs else return s
    | none => return s
  | s => return s

/-- `s` with the faults that it can have: those of what it is made of too, but for patterns and types. -/
partial def breakable (first : Nat) (map : FileMap) (s : Syntax) (fn : String := "") (on : Bool := false) : StateT (Array Fault) CommandElabM Syntax := do
  let k := s.getKind
  let fn := if k == ``Parser.Command.definition then s[1][0].getId.toString else fn
  let add (x : Syntax) (all : List (String × Syntax)) : StateT (Array Fault) CommandElabM Syntax := all.foldlM (init := x) fun x (how, y) => do
    let id := first + (← get).size + 1
    modify (·.push ⟨id, (s.getPos?.map fun p => (map.toPosition p).line).getD 0, fn, how⟩)
    -- (without its places: Lean would suggest edits there)
    let y ← y.rewriteBottomUpM fun t => pure (t.setInfo .none)
    return (← `((alt% $(quote id) $(⟨x⟩) $(⟨y⟩)))).raw
  -- a condition is a `Prop`, and which of two it is has to be worked out: so it is one of two `Bool`s
  let asked (c : Syntax) : StateT (Array Fault) CommandElabM Syntax := do
    let all ← wrongsIn c
    let all := (s!"{wrongsIn.told c}, turned around", (← `((¬ $(⟨c⟩)))).raw) :: all
    add (← `((decide $(⟨c⟩)))) (← all.mapM fun (how, c) => return (how, (← `((decide $(⟨c⟩)))).raw))
  if on && k == ``termIfThenElse then
    return s.setArgs #[s[0], (← `(($(⟨← asked s[1]⟩) = true))), s[2], ← breakable first map s[3] fn on, s[4], ← breakable first map s[5] fn on]
  -- (what `note` put there is no part of the model)
  if on && k == ``Parser.Term.app && s[0].getId.eraseMacroScopes == `Small.Cover.hit then
    return s.setArg 1 (s[1].setArg 1 (← breakable first map s[1][1] fn on))
  if on && k == ``Parser.Term.app && s[0].getId == `decide then return ← asked s[1][0]
  let inside ← match s with
    | .node i k args =>
      let args ← args.zipIdx.mapM fun (a, j) =>
        let off := k == ``Parser.Term.matchAlt && j == 1 || k == ``Parser.Term.basicFun && j < 2 || [``Parser.Term.typeSpec, ``Parser.Term.explicitBinder, ``Parser.Command.declSig, ``Parser.Command.optDeclSig].contains k ||
          k == ``Parser.Term.typeAscription && j == 3 || k == `Lean.«term_Matches_|» && j == 2 || k == ``Parser.Term.app && j == 0
        if off then pure a else breakable first map a fn (on || k == ``Parser.Command.definition && j == 3)
      pure (Syntax.node i k args)
    | s => pure s
  if !on then return inside
  if k == ``Parser.Term.paren && (s.find? (·.getKind == ``Parser.Term.cdot)).isSome then return s
  -- (of a list `[.c x]` Lean knows last what it is)
  if (s.find? fun l => l.getKind == ``«term[_]» && (l.find? (·.getKind == ``Parser.Term.dotIdent)).isSome).isSome then return inside
  let all ← wrongs s
  add inside (all.map fun (how, t) => (s!"{wrongsIn.told s}, {how}", t))

/-- `s`, in which no number is too large for memory. -/
def bounded (s : Syntax) : CommandElabM Syntax := s.rewriteBottomUpM fun s =>
  if [``«term_^_», ``«term_<<<_»].contains s.getKind && !s[2].isOfKind numLitKind then return s.setArg 2 (← `((width $(⟨s[2]⟩)))) else return s

/-- `s` with each branch noted. -/
partial def note (base : Nat) (map : FileMap) (s : Syntax) (fn : String := "") : StateT (Array Rule) CommandElabM Syntax := do
  let .node i k old := s | return s
  let fn := if k == ``Parser.Command.definition then s[1][0].getId.toString else fn
  let args ← old.mapM (note base map · fn)
  let side (args : Array Syntax) (n : Nat) : StateT (Array Rule) CommandElabM (Array Syntax) := do
    let e := old[n]!
    -- (in a `do`, what an arm has is a sequence, whose last part is noted by itself)
    if branching e || refuses e || [``Parser.Term.doSeqIndent, ``Parser.Term.doSeqBracketed].contains e.getKind then return args
    let some p := e.getPos? | throwError "a branch without a place: {e}"
    let some q := e.getTailPos? | throwError "a branch without an end: {e}"
    let text := " ".intercalate ((((String.Pos.Raw.extract map.source p q).replace "\n" " ").splitOn " ").filter (· != ""))
    modify (·.push ⟨base + p.byteIdx, (map.toPosition p).line, fn, text⟩)
    return args.set! n (← `(Small.Cover.hit $(quote (base + p.byteIdx)) $(⟨args[n]!⟩)))
  let args ← if k == ``Parser.Term.matchAlt then side args 3
    else if k == ``termIfThenElse then do side (← side args 3) 5
    else if k == ``Parser.Term.doExpr then side args 0
    else pure args
  return .node i k args

syntax dotted := ident num
syntax dotteds := " dots " dotted,+
elab "cover_model " file:str " as " new:ident broken?:(&" broken")? dotted?:(dotteds)? : command => do
  let dots : List Dot := match dotted? with
    | some d => d.raw[1].getSepArgs.toList.map fun d => ⟨d[0].getId.getPrefix, .mkSimple d[0].getId.getString!, d[1].isNatLit?.getD 0⟩
    | none => []
  let dir := (System.FilePath.parent (← getFileName)).getD "."
  let source ← IO.FS.readFile (dir / file.getString)
  let ictx := Parser.mkInputContext source file.getString
  let (_, start, _) ← Parser.parseHeader ictx
  -- (branches of two files are two)
  let base := (hash file.getString).toNat % 2 ^ 30 * 2 ^ 30
  let mut state := start
  let mut rules : Array Rule := #[]
  let mut faults : Array Fault := #[]
  accepted.set {}
  if dots.isEmpty != dotted?.isNone then throwError "dots: none could be read"
  let mut old := Name.anonymous
  let beside (n : Name) : Name := n.getPrefix ++ new.getId
  repeat
    let scope := (← get).scopes.head!
    let (cmd, next, msgs) := Parser.parseCommand ictx { env := ← getEnv, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls } state {}
    if msgs.hasErrors then throwError "{file.getString}: {← msgs.toList.mapM (·.toString)}"
    state := next
    if Parser.isTerminalCommand cmd then break
    let defines (c : Syntax) : Option Name :=
      if c.getKind == ``Parser.Command.declaration && c[1].getKind == ``Parser.Command.definition then some c[1][1][0].getId else none
    -- (an instance with a name says which of the functions are run, and here that is these)
    let instance_ := cmd.getKind == ``Parser.Command.declaration && cmd[1].getKind == ``Parser.Command.instance && !cmd[1][3].isNone
    -- (a type's own function goes by the type, which is the model's)
    let ofType (n : Name) : CommandElabM Bool := return !dots.any (fun d => d.type ++ d.f == n) && !n.getPrefix.isAnonymous && (← getEnv).contains (old ++ n.getPrefix)
    if cmd.getKind == ``Parser.Command.namespace then
      old := cmd[1].getId
      elabCommand (← `(namespace $(mkIdent (beside old))))
      elabCommand (← `(open $(mkIdent old):ident))
    else if cmd.getKind == ``Parser.Command.end then
      elabCommand (← `(end $(mkIdent (beside old))))
    else if [``Parser.Command.open, ``Parser.Command.variable].contains cmd.getKind then elabCommand cmd
    else if cmd.getKind == ``Parser.Command.mutual || (defines cmd).isSome || instance_ then
      if let some n := defines cmd then if (← ofType n) || proves cmd then continue
      let (cmd, found) ← (note base ictx.fileMap cmd).run #[]
      rules := rules ++ found
      let (cmd, faults') ← if broken?.isSome then (breakable ((hash file.getString).toNat % 1000 * 100000) ictx.fileMap cmd).run faults else pure (cmd, faults)
      faults := faults'
      let cmd ← if broken?.isSome then bounded cmd else pure cmd
      elabCommand (← undot dots cmd)
  if (← get).messages.hasErrors then throwError "{file.getString}: its functions can't be declared again"
  -- (of two in one function that are written the same, the second is `… (2)`)
  let mut seen : Std.HashMap String Nat := {}
  let mut named : Array Rule := #[]
  for r in rules do
    let k := seen.getD r.name 0 + 1
    seen := seen.insert r.name k
    named := named.push (if k == 1 then r else { r with text := s!"{r.text} ({k})" })
  let rs ← named.mapM fun r => `(Small.Cover.Rule.mk $(quote r.at_) $(quote r.line) $(quote r.fn) $(quote r.text))
  elabCommand (← `(def $(mkIdent (beside old ++ `rules)) : List Small.Cover.Rule := [$rs,*]))
  if broken?.isSome then
    let ok ← accepted.get
    let mut times : Std.HashMap String Nat := {}
    let mut told : Array Fault := #[]
    for f in faults.filter (ok.contains ·.id) do
      let k := times.getD f.name 0 + 1
      times := times.insert f.name k
      told := told.push (if k == 1 then f else { f with text := s!"{f.text} ({k})" })
    let fs ← told.mapM fun f => `(Small.Cover.Fault.mk $(quote f.id) $(quote f.line) $(quote f.fn) $(quote f.text))
    elabCommand (← `(def $(mkIdent (beside old ++ `faults)) : List Small.Cover.Fault := [$fs,*]))

/-- A call that the model and the language answer alike, and the model's answer with the fault that is active. -/
structure Call (V : Type) where
  name : String
  /-- the call, in the language -/
  text : String
  answer : Option V
  again : Unit → Option V
/-- What became of a fault. `missed`: every answer stays. `less`: nothing else is said, but of some calls nothing is. `more`: it says
something of some calls of which the model says nothing. -/
inductive Fate (V : Type) where | found (call : String) | more (calls : List (Nat × V)) | less | missed
/-- What the calls say of each fault. -/
def fates {V : Type} [BEq V] (faults : List Fault) (calls : Array (Call V)) : IO (List (Fault × Fate V)) := do
  let by_ ← calls.mapM fun c => return (c, (← withFault 0 c.again).2)
  faults.mapM fun f => do
    let mut fate : Fate V := .missed
    for ((c, places), k) in by_.zipIdx do
      if places.contains f.id then
        match (← withFault f.id c.again).1, c.answer with
        | some v, some w => if v != w then return (f, .found c.name)
        | none, some _ => if fate matches .missed then fate := .less
        -- (some of these: that the language gives this too can be by chance, or so because nothing uses what is wrong)
        | some v, none => fate := .more (match fate with | .more cs => if cs.length < 20 then (k, v) :: cs else (k, v) :: cs.eraseIdx 9 | _ => [(k, v)])
        | none, none => pure ()
    return (f, fate)

/-- The faults that no call shows, but for those of `blind`, where it says why; and what of `blind` a call does show. (`less` is no fault
that can prove what is wrong, and the language itself is asked of each `more`.) -/
def unnoticed {V : Type} (file : String) (fates : List (Fault × Fate V)) (blind : List (String × String)) : List String :=
  let is (k : String) (f : Fault) : Bool := if k.endsWith "…" then f.name.startsWith (k.dropEnd 1).toString else f.name == k
  let missed := fates.filterMap fun (f, x) => if x matches .missed then some f else none
  let more := fates.filterMap fun (f, x) => if x matches .more .. then some f else none
  (missed.filter fun f => !blind.any (is ·.1 f)).map (fun f => s!"{file}:{f.line}: the model can have this wrong, and no program shows it: {f.name}") ++
    (blind.filter fun k => !(missed ++ more).any (is k.1)).map (s!"said to be a fault that no program can show, but one does, or it is gone: {·.1}")
/-- How many of each, in words. -/
def count {V : Type} (fates : List (Fault × Fate V)) : String :=
  let n (p : Fate V → Bool) := (fates.filter (p ·.2)).length
  s!"of {fates.length} ways to have the model wrong, {n fun x => x matches .found _ | .more .. } say what isn't so, {n fun x => x matches .less} say less, and {n fun x => x matches .missed} can't be seen"

/-- All of this of a model in some files, each with its faults and those that no program can show. What the programs have to say of it, and
what each `more` is asked as: the fault, and calls with what the model gives for them with it. Of one of them the language has to give something else. Nothing where something is wrong, which it prints.
`endless`: faults with which a program has no end, or a number that fits in no memory, and why: they aren't tried. -/
def judge (files : List (String × List Fault × List (String × String))) (calls : Array (Call String)) (endless : List (String × String) := []) : IO (Option (String × List (String × List (String × String)))) := do
  let mut all : List (Fault × Fate String) := []
  let mut bad := false
  for (file, faults, blind) in files do
    let fates ← fates (faults.filter fun f => !endless.any (·.1 == f.name)) calls
    for w in unnoticed file fates blind do
      IO.eprintln w
      bad := true
    -- (one that says more, and no less than the language does, is among the blind)
    all := all ++ fates.map fun (f, x) => if x matches .more .. && blind.any (fun k => (if k.1.endsWith "…" then f.name.startsWith (k.1.dropEnd 1).toString else f.name == k.1)) then (f, .missed) else (f, x)
  for (k, _) in endless do unless files.any (·.2.1.any (·.name == k)) do IO.eprintln s!"said to be endless, but it is gone: {k}"; bad := true
  if bad then return none
  return some (count all, all.filterMap fun (f, x) => match x with | .more cs => some (f.name, cs.filterMap fun (k, v) => (calls[k]?).map fun c => (v, c.text)) | _ => none)

/-- What is wrong with the branches that were taken. `never`: those that no call can take, and why. -/
def wrong (file : String) (rules : List Rule) (taken : Std.HashSet Nat) (never : List (String × String)) : List String :=
  let missed := rules.filter (!taken.contains ·.at_)
  let is (k : String) (r : Rule) : Bool := if k.endsWith "…" then r.name.startsWith (k.dropEnd 1).toString else r.name == k
  (missed.filter fun r => !never.any (is ·.1 r)).map (fun r => s!"{file}:{r.line}: no program takes this branch of {r.name}") ++
    (never.filter fun k => !missed.any (is k.1) || rules.any fun r => is k.1 r && taken.contains r.at_).map (s!"said to be a branch that nothing takes, but a program does, or it is gone: {·.1}")

end Small.Cover
