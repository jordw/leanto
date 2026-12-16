import Leanto.IR
import Leanto.IR.Eval
import Leanto.IR.Typing

/-!
# Proved end to end: the decidable part (proofs-0.8, the composed chain)

A function is *proved end to end* for a language when every link of the chain
holds for it (docs/end-to-end.md):

1. **Lean source = transcription**: `gen --validate` proved `f = f_ir`
   (Leanto/Validate.lean), where `f_ir` is printed from the plain IR.
2. **Plain IR = the IR the backend reads**: the passes between them are not
   proved as whole passes, so they are not trusted either: the backend's tree
   of `f` is checked against the *plain* declaration (link 3's checker), and
   a function a pass changed is not covered (its tree, built from the changed
   IR, does not check against the plain one).
3. **IR = target**: the backend's checker (`chkFn`, TypeScript and Rust)
   accepts the tree of every function the call can reach.
4. **Runtime = Lean**: TypeScript's semantics already calls the proved
   runtime functions; for Rust, every primitive those functions evaluate is one
   whose runtime function is connected to its proof
   (Correctness/EndToEnd/RustPrims.lean, `rustLinked`).

This file has what both languages share: the functions a call can reach and
the primitives they evaluate, read from the IR (calls inside lambdas
included), and the buckets of the summary `gen` prints. The per-language
checks are `Leanto/EndToEnd/TS.lean` and `Leanto/EndToEnd/Rust.lean`; the
theorems that say what they guarantee are `Correctness/EndToEnd/`.
-/

namespace Leanto.EndToEnd

open Leanto.IR
open Lean (Name)

/-! ## Calls and primitives of a body -/

mutual
/-- The user functions an expression calls (inside lambdas too). -/
def callsE : Expr → List Name
  | .var _ | .lit _ => []
  | .call f as => f :: callsEs as
  | .prim _ as => callsEs as
  | .apply f as => callsE f ++ callsEs as
  | .field e _ => callsE e
  | .construct _ _ fs => callsFs fs
  | .lambda _ _ b => callsB b

def callsEs : List Expr → List Name
  | [] => []
  | e :: es => callsE e ++ callsEs es

def callsFs : List (String × Expr) → List Name
  | [] => []
  | (_, e) :: es => callsE e ++ callsFs es

def callsArms : List Arm → List Name
  | [] => []
  | .mk _ _ b :: as => callsB b ++ callsArms as

def callsS : Stmt → List Name
  | .let_ _ _ e | .var_ _ _ e | .return_ e => callsE e
  | .declare .. | .continue_ | .unreachable_ => []
  | .assign ts => callsFs ts
  | .match_ sc _ arms d => callsE sc ++ callsArms arms ++ (match d with | some b => callsB b | none => [])
  | .if_ c t e => callsE c ++ callsB t ++ callsB e
  | .loop b => callsB b

def callsB : List Stmt → List Name
  | [] => []
  | s :: ss => callsS s ++ callsB ss
end

mutual
/-- The primitives an expression evaluates (inside lambdas too). -/
def primsE : Expr → List Prim
  | .var _ | .lit _ => []
  | .call _ as => primsEs as
  | .prim op as => op :: primsEs as
  | .apply f as => primsE f ++ primsEs as
  | .field e _ => primsE e
  | .construct _ _ fs => primsFs fs
  | .lambda _ _ b => primsB b

def primsEs : List Expr → List Prim
  | [] => []
  | e :: es => primsE e ++ primsEs es

def primsFs : List (String × Expr) → List Prim
  | [] => []
  | (_, e) :: es => primsE e ++ primsFs es

def primsArms : List Arm → List Prim
  | [] => []
  | .mk _ _ b :: as => primsB b ++ primsArms as

def primsS : Stmt → List Prim
  | .let_ _ _ e | .var_ _ _ e | .return_ e => primsE e
  | .declare .. | .continue_ | .unreachable_ => []
  | .assign ts => primsFs ts
  | .match_ sc _ arms d => primsE sc ++ primsArms arms ++ (match d with | some b => primsB b | none => [])
  | .if_ c t e => primsE c ++ primsB t ++ primsB e
  | .loop b => primsB b

def primsB : List Stmt → List Prim
  | [] => []
  | s :: ss => primsS s ++ primsB ss
end

/-- The functions a call of `f` in `p` can reach: `f` and, transitively, every
function a body among them names in a call (a name the program does not define
is kept, so a check over the list fails on it). Each round moves one name from
`todo` to `seen`, and no name is in both or twice in either; the distinct names
are at most the program's functions plus its call sites (`p.nodes` counts each
call), so the rounds below are enough, and it is total. -/
def reach (p : Eval.Program) (f : Name) : List Name := Id.run do
  let mut seen : List Name := []
  let mut todo : List Name := [f]
  for _ in [0:p.fns.size + p.nodes + 1] do
    match todo with
    | [] => break
    | g :: rest =>
      seen := seen ++ [g]
      todo := rest
      if let some d := p.fns[g]? then
        for c in callsB d.body do
          if !seen.contains c && !todo.contains c then todo := todo ++ [c]
  -- (never left over: see above; kept, so a check over the list sees them)
  return seen ++ todo

/-- The check's view of what a call of `f` can reach: `E`'s types, and the
program's functions that a call of `f` reaches (`reach`). -/
def typedEnv (p : Eval.Program) (E : Leanto.IR.Typing.Env) (f : Name) : Leanto.IR.Typing.Env :=
  E.restrictTo p.fns (reach p f)

/-- **The typing invariant applies to `f`**: every function a call of `f` can
reach is in the program and passes the check against the others
(Leanto/IR/Typing.lean). Then the IR evaluator keeps types on every call of
`f` with typed arguments, and every primitive it evaluates gets operands of
its types (Correctness/Eval/TypingEval.lean, `evalCall_hasTy`). -/
def typeOk (p : Eval.Program) (E : Leanto.IR.Typing.Env) (f : Name) : Bool :=
  let E' := typedEnv p E f
  E'.fns.contains f && E'.fnsOk

/-- The primitives the bodies of `fs` evaluate, each once. -/
def primsOf (p : Eval.Program) (fs : List Name) : List Prim :=
  (fs.flatMap fun g => match p.fns[g]? with
    | some d => primsB d.body
    | none => []).eraseDups

/-! ## Verdicts and the summary -/

/-- Why a function is not proved end to end: the first link that fails, as
a bucket (`link`, one of `transcription`, `passes`, `target`, `runtime`,
`backend`) and the reason (one line). -/
structure Gap where
  link : String
  why : String
  deriving Inhabited, BEq

def Gap.render (g : Gap) : String := s!"{g.link}: {g.why}"

/-- The label of a function proved end to end for `lang` (`TS`, `Rust` or `Java`). -/
def labelProved (lang : String) : String :=
  s!"leanto: proved end to end ({lang})"

/-- The short name the label gives a language. -/
def labelLang (code name : String) : String :=
  if code == "ts" then "TS" else name

/-- The bucket of a function whose every link but the first is proved and
whose first is proved only under the transcription hypothesis: its printed
`f_ir` was not shown to be its plain IR's denotation (Leanto/Denote.lean,
Correctness/EndToEnd/Transcription.lean). -/
def hypothesisLink : String := "hypothesis"

/-- The label of a function proved end to end under the transcription
hypothesis (`hypothesisLink`). -/
def labelHypothesis (lang : String) : String :=
  s!"leanto: proved end to end under the transcription hypothesis ({lang})"

/-- `mods` with the label of each exported function proved end to end (`gaps`
has no gap for it) replaced by `labelProved`, and of each proved under the
transcription hypothesis by `labelHypothesis`; the others keep `--validate`'s
translation label. -/
def attach (lang : String) (mods : Array Module) (gaps : Array (Name × Option Gap)) : Array Module :=
  let ok : Std.HashSet Name := gaps.foldl (fun s (f, g) => if g.isNone then s.insert f else s) {}
  let hyp : Std.HashSet Name := gaps.foldl (fun s (f, g) =>
    if g.any (·.link == hypothesisLink) then s.insert f else s) {}
  mods.map fun m => { m with fns := m.fns.map fun f =>
    if f.exported && ok.contains f.name then { f with validated := some (labelProved lang) }
    else if f.exported && hyp.contains f.name then { f with validated := some (labelHypothesis lang) }
    else f }

/-- The languages whose backend has a proof (`Correctness/Target/`). -/
def provedLanguages : List String := ["ts", "rs", "go", "java"]

/-- The gap of every function of a language with no backend proof. -/
def noBackendProof (langName : String) : Gap :=
  { link := "backend", why := s!"no proof of the {langName} backend yet" }

/-- The one-line summary `gen` prints: how many exported functions are not
proved end to end and why, bucketed by the first failing link. -/
def summary (langName : String) (vs : Array (Name × Option Gap)) : String :=
  let bad := vs.filterMap fun (_, g) => g
  if bad.isEmpty then
    s!"leanto: {vs.size} of {vs.size} exported functions proved end to end ({langName})"
  else
    let keys := (bad.map (·.link)).toList.eraseDups
    let parts := keys.map fun k => s!"{(bad.filter (·.link == k)).size} {k}"
    s!"leanto: {bad.size} of {vs.size} exported functions not proved end to end ({langName}): {", ".intercalate parts}"

end Leanto.EndToEnd
