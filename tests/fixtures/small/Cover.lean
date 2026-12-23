import Lean
/-!
# Which branches of a model the tests of it take

A model says what a language does, and is trusted: programs that run in both are what holds it to the language. That shows
nothing of a branch that no program takes. `cover_model "<file>" as <Name>` reads the model's own source and declares its functions
again, in the namespace `<Name>` beside the model's, where each branch notes that it was taken (`hit`). So there is no list of the
rules to keep, and a new one is asked for as soon as it is written. `<Name>.rules` has the branches, by where they begin.

A branch is a side of an `if`, or an arm of a `match`, that isn't itself one of those. One that is just `Option.none` is no rule:
there the model says nothing, so there is nothing to compare. Functions in the namespace of a type of the model's are not covered.
-/
open Lean Elab Command
namespace Small.Cover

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
def refuses (s : Syntax) : Bool := s.isIdent && s.getId == `Option.none

/-- `s` with each branch noted. -/
partial def note (map : FileMap) (s : Syntax) (fn : String := "") : StateT (Array Rule) CommandElabM Syntax := do
  let .node i k args := s | return s
  let fn := if k == ``Parser.Command.definition then s[1][0].getId.toString else fn
  let args ← args.mapM (note map · fn)
  let side (args : Array Syntax) (n : Nat) : StateT (Array Rule) CommandElabM (Array Syntax) := do
    let e := args[n]!
    -- (in a `do`, what an arm has is a sequence, whose last part is noted by itself)
    if branching e || refuses e || [``Parser.Term.doSeqIndent, ``Parser.Term.doSeqBracketed].contains e.getKind then return args
    let some p := e.getPos? | throwError "a branch without a place: {e}"
    let some q := e.getTailPos? | throwError "a branch without an end: {e}"
    let text := (String.Pos.Raw.extract map.source p q).replace "\n" " "
    modify (·.push ⟨p.byteIdx, (map.toPosition p).line, fn, text⟩)
    return args.set! n (← `(Small.Cover.hit $(quote p.byteIdx) $(⟨e⟩)))
  let args ← if k == ``Parser.Term.matchAlt then side args 3
    else if k == ``termIfThenElse then do side (← side args 3) 5
    else if k == ``Parser.Term.doExpr then side args 0
    else pure args
  return .node i k args

elab "cover_model " file:str " as " new:ident : command => do
  let dir := (System.FilePath.parent (← getFileName)).getD "."
  let source ← IO.FS.readFile (dir / file.getString)
  let ictx := Parser.mkInputContext source file.getString
  let (_, start, _) ← Parser.parseHeader ictx
  let mut state := start
  let mut rules : Array Rule := #[]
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
    -- (a type's own function goes by the type, which is the model's)
    let ofType (n : Name) : CommandElabM Bool := return !n.getPrefix.isAnonymous && (← getEnv).contains (old ++ n.getPrefix)
    if cmd.getKind == ``Parser.Command.namespace then
      old := cmd[1].getId
      elabCommand (← `(namespace $(mkIdent (beside old))))
      elabCommand (← `(open $(mkIdent old):ident))
    else if cmd.getKind == ``Parser.Command.end then
      elabCommand (← `(end $(mkIdent (beside old))))
    else if cmd.getKind == ``Parser.Command.open then elabCommand cmd
    else if cmd.getKind == ``Parser.Command.mutual || (defines cmd).isSome then
      if let some n := defines cmd then if ← ofType n then continue
      let (cmd, found) ← (note ictx.fileMap cmd).run #[]
      rules := rules ++ found
      elabCommand cmd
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

/-- What is wrong with the branches that were taken, where `known` names those that no program takes yet: another that wasn't taken,
and one of `known` that was, or that isn't there. -/
def wrong (file : String) (rules : List Rule) (taken : Std.HashSet Nat) (known : List String) : List String :=
  let missed := rules.filter (!taken.contains ·.at_)
  (missed.filter (!known.contains ·.name)).map (fun r => s!"{file}:{r.line}: no program takes this branch of {r.name}") ++
    (known.filter fun k => !missed.any (·.name == k)).map (s!"a program takes this branch now, or it is gone; take it off the list: {·}")

end Small.Cover
