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
elab "cover_model " file:str " as " new:ident dotted?:(dotteds)? : command => do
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

/-- What is wrong with the branches that were taken. `never`: those that no call can take, and why. -/
def wrong (file : String) (rules : List Rule) (taken : Std.HashSet Nat) (never : List (String × String)) : List String :=
  let missed := rules.filter (!taken.contains ·.at_)
  let is (k : String) (r : Rule) : Bool := if k.endsWith "…" then r.name.startsWith (k.dropEnd 1).toString else r.name == k
  (missed.filter fun r => !never.any (is ·.1 r)).map (fun r => s!"{file}:{r.line}: no program takes this branch of {r.name}") ++
    (never.filter fun k => !missed.any (is k.1) || rules.any fun r => is k.1 r && taken.contains r.at_).map (s!"said to be a branch that nothing takes, but a program does, or it is gone: {·.1}")

end Small.Cover
