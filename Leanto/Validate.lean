import Lean
import Leanto.IR
import Leanto.Transcribe
import Leanto.Denote

/-!
# Translation validation (`leanto gen --validate`, `leanto validate`; proofs-0.8 M2)

For each exported function `f` of a module, the typed transcription `f_ir` of
its plain IR (`Leanto.Transcribe`, before the self tail call loop) is elaborated in the
module's environment, and `f = f_ir` is proved by a ladder of tactics
(`tactics`). The verdict is *proved* when one tactic's proof elaborates with no
error and `#print axioms` reports only Lean's classical core (`allowedAxioms`).
Everything else is *tested only*, with its reason: the printer refused the
function, its transcription does not elaborate, or no tactic proved the
equation.

The label names the plain IR. It does not say that the generated code is
proved: the printers and the backends are trusted (proposals/proofs-0.8.md,
"What stays trusted").

Elaboration runs in-process (`Lean.Elab.process`) in the environment `leanto`
imported. Hint lemmas (Correctness/Validate/Hints.lean) are used when that
environment has them (`hintLemmas`); a host project does not, and gets the
tactics without them.
-/

namespace Leanto.Validate

open Lean

/-- The label of a function whose translation is proved. -/
def labelProved : String :=
  "leanto: translation proved (pre-pass IR = source, mechanically checked)"

/-- The label of a function whose translation is not proved, with the reason. -/
def labelTested (why : String) : String :=
  s!"leanto: translation tested only ({why})"

/-- One function's verdict: proved, or the reason it is not. -/
structure Verdict where
  fn : Name
  proved : Bool
  /-- why the translation is not proved (one line; empty when it is) -/
  why : String := ""
  /-- for `leanto validate --verbose`: the first error of the failed proof -/
  detail : String := ""
  /-- the kernel accepted `f_ir` as the denotation of the plain IR's body
  (`Leanto.Denote.FnOk`, against one meaning of all the module's denoted
  functions): link 1 needs no transcription hypothesis for it -/
  denoted : Bool := false
  /-- why it is not denoted (one line; empty when it is) -/
  denWhy : String := ""

def Verdict.label (v : Verdict) : String :=
  if v.proved then labelProved else labelTested v.why

/-- The axioms a proof of `f = f_ir` may use. Anything else (`sorryAx`, and
`Lean.ofReduceBool` from `native_decide`) makes it no proof. -/
def allowedAxioms : List String := ["propext", "Classical.choice", "Quot.sound"]

/-- Hint lemmas the tactics may use when the environment imports them: the
proved lemmas of Correctness/Validate/Hints.lean that are safe as simp lemmas
(a host project does not have them, and gets the tactics without them).
`foldl_acc_add` is not one: its right-hand side is a `foldl` of the same shape,
so simp would loop on it. -/
def hintLemmas : List Name := [
  `Correctness.Validate.Hints.int_neg_eq, `Correctness.Validate.Hints.int_sub_eq,
  `Correctness.Validate.Hints.negSucc_eq, `Correctness.Validate.Hints.forIn_array_foldl]

/-- Lean's own lemmas the normal-form rungs (`tactics`) rewrite with, so the
source's spelling and the transcription's meet: a `Char` or `UInt32` comparison
as one of natural numbers (lowering compares `Char`s where `Char.isDigit`
compares their `val`s), a `Char` built from its code point as `Char.ofNat` of
it, `a == b` as `decide (a = b)`, the `BEq` lowering builds from `=` as
`instBEqOfDecidableEq`, `List.beq` as `==`. -/
def normalLemmas : List Name := [
  ``UInt32.le_iff_toNat_le, ``UInt32.lt_iff_toNat_lt, ``Char.toNat_val, ``Bool.beq_eq_decide_eq,
  `Correctness.Validate.Hints.char_le_iff, `Correctness.Validate.Hints.char_lt_iff,
  `Correctness.Validate.Hints.char_mk_eq_ofNat, `Correctness.Validate.Hints.char_ofNat_val,
  `Correctness.Validate.Hints.beq_mk_decide, `Correctness.Validate.Hints.list_beq_eq,
  ``Nat.isValidChar, `Correctness.Validate.Hints.string_toListImpl,
  `Correctness.Validate.Hints.array_dite_getElem?, `Correctness.Validate.Hints.list_dite_getElem?,
  `Correctness.Validate.Hints.array_isEqv_decide, `Correctness.Validate.Hints.array_beq_isEqv,
  `Correctness.Validate.Hints.nat_min_eq, `Correctness.Validate.Hints.nat_max_eq,
  `Correctness.Validate.Hints.array_get!Internal, `Correctness.Validate.Hints.list_get!Internal,
  `Correctness.Validate.Hints.string_toString, `Correctness.Validate.Hints.string_append_eq]

/-- Core functions a rung never unfolds: the logic every transcription shares,
whose unfolding only turns `a && b` into a `match`. -/
def keepFolded : List Name := [
  ``ite, ``dite, ``cond, ``Decidable.decide, ``and, ``or, ``not, ``Bool.and, ``Bool.or,
  ``Bool.not, ``id, ``Function.comp, ``inferInstance, `inferInstanceAs, ``Id.run, ``Id]

/-- The library definitions `f`'s source uses and its transcription `g` does
not: what lowering inlined where they are called (Leanto/Lower/Inline.lean,
"Small library functions": `Char.isDigit`, `bne`, `Int64.maxValue`), so the
transcription has their bodies where the source has their names. A rung
unfolds them (`X.eq_unfold`, which also rewrites an unapplied `X`, as in
`cs.all Char.isDigit`). Left out: a function with a transcription of its own
(its proved equation rewrites it), a primitive's function, an instance, a
structure projection, a recursive definition (its unfolding would not end),
auxiliary definitions (`match_1`), and `keepFolded`. -/
def inlinedLib (env : Environment) (f g : Name) : List Name := Id.run do
  let some (.defnInfo fd) := env.find? f | return []
  let some (.defnInfo gd) := env.find? g | return []
  let inG := gd.value.getUsedConstantsAsSet
  let prims : NameSet := (Lower.primTable ++ Lower.constructorPrims).foldl (fun s (n, _) => s.insert n) {}
  let recursive (n : Name) (v : Expr) : Bool :=
    v.getUsedConstants.any fun c => c == n || (match c with
      | .str _ s => s == "brecOn" || s == "binductionOn" || s == "_unary" || s == "_mutual"
      | _ => false) || c.getPrefix == `WellFounded
  -- the source's constants, through its own auxiliary definitions (a
  -- structural recursion's body is in `f._f`, a `match`'s in `f.match_1`)
  let mut used : NameSet := {}
  let mut todo : List Expr := [fd.value]
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let e := todo.head!
    todo := todo.tail!
    for c in e.getUsedConstants do
      used := used.insert c
      if c.getPrefix == f && !seen.contains c then
        seen := seen.insert c
        if let some (.defnInfo d) := env.find? c then todo := d.value :: todo
  return used.toList.filter fun n =>
    !inG.contains n && !prims.contains n && !keepFolded.contains n && !n.isInternal &&
    !isPrivateName n && !Meta.isInstanceCore env n && !env.isProjectionFn n &&
    (match n with
      | .str _ s => !(s.startsWith "match_" || s.startsWith "proof_" || s.startsWith "eq_")
      | _ => false) &&
    (match Transcribe.irName n with | .ok h => !env.contains h | .error _ => true) &&
    (match env.find? n with
      | some (.defnInfo d) => !recursive n d.value
      | _ => false)

/-- The name the hint module has in the environment, if `gen --validate`
imports it (`Cli.loadEnv`). -/
def hintModule : Name := `Correctness.Validate.Hints

/-- A text on one line, cut to a length a label can carry. -/
def oneLine (s : String) : String :=
  let s := (s.replace "\n" " ").trimAscii.toString
  if s.length > 160 then (s.take 160).toString ++ "…" else s

/-- The text of each error message in `msgs`. -/
def errorTexts (msgs : MessageLog) : IO (List String) := do
  let mut out : List String := []
  for m in msgs.toList do
    if m.severity == .error then
      out := out ++ [← m.toString]
  return out

/-- Elaborate `text` in `env`: the environment it leaves, and its messages. An
exception is a failure too (`Except.error`), so no attempt can abort `gen`. -/
def elabChunk (text : String) (env : Environment) : IO (Environment × Except String MessageLog) := do
  try
    let (env', msgs) ← Lean.Elab.process text env {}
    return (env', .ok msgs)
  catch e =>
    return (env, .error (toString e))

/-- The axioms `#print axioms` reports in `text`, if it reports any. -/
def axiomsIn (text : String) : Option (List String) :=
  match text.splitOn "depends on axioms: [" with
  | [_, rest] => some ((rest.takeWhile (· != ']')).toString.splitOn ", ")
  | _ => if (text.splitOn "does not depend on any axioms").length > 1 then some [] else none

/-- The tactics that may prove `f = g` (`g` the transcription of `f`, `arity`
its explicit arguments), in the order tried; each is tried on its own, in a
chunk of its own, so a failed attempt leaves nothing behind (some tactics log
their errors and go on, and a logged error would fail a later attempt that
succeeds). Any tactic that closes the goal proves the equation, so the order
only changes the speed.

`lemmas` are simp lemmas the proof may use: the hint lemmas the environment
has, and the equations of the callees proved before, so a caller's
transcription rewrites to a callee's.

The rungs:
* `rfl`;
* a recursive function (`arity > 0`): `fun_induction` and `simp_all` with the
  transcription in the simp set (it closes the cases that unfold it once);
* the same with the transcription unfolded once instead, and its `if`s and
  `match`es split, with a closing `rfl`, a bound for an `if` that the
  hypotheses refute (`intros; exfalso; omega`), once with `dsimp` to reduce
  its `have`s and once with `unfold`: each form closes functions the other
  does not;
* `fun_induction` with the transcription unfolded once and `simp_all` (the
  transcription is not in the simp set: a recursive one loops there);
* a function with no recursion: `unfold` both sides and `simp_all`, then with
  its `match`es and `if`s split;
* the normal-form rungs, last (they only run where the others failed): the
  library functions lowering inlined unfolded in the source (`unfolds`,
  `inlinedLib`), and `normal` (`normalLemmas`) in the simp set; with no
  recursion, then the transcription's branches split one at a time, each
  closed as soon as it can be, unfolded once and by functional induction. -/
def tactics (f g : Name) (arity : Nat) (lemmas : List String) (unfolds : List Name := [])
    (normal : List String := []) (recursive : Bool := true) (explicit : Option Nat := none)
    (libLemmas : List String := []) (loop : Option Name := none) (lambdas : Bool := false)
    (instLemmas : List String := []) :
    List String := Id.run do
  let fs := toString f
  let gs := toString g
  -- functional induction takes the explicit arguments only (`theoremText`
  -- names them `v<i>`; a type class's dictionary the IR passes is not one)
  let argText := " ".intercalate ((List.range (explicit.getD arity)).map (s!"v{·}"))
  -- with no recursion, there is no functional induction to try
  let arity := if recursive then arity else 0
  -- `g` is a simp lemma only where it is not unfolded already: a recursive
  -- `g` unfolded by `simp_all` loops (up to the heartbeat limit)
  let simpSet := ", ".intercalate (gs :: "beq_iff_eq" :: lemmas)
  let simpSetUnfolded := ", ".intercalate ("beq_iff_eq" :: lemmas)
  let fi := s!"fun_induction {fs} {argText}"
  let mut rungs : List String := ["rfl"]
  if arity > 0 then
    rungs := rungs ++ [
      s!"{fi} <;> simp_all [{simpSet}] <;> done",
      s!"{fi} <;> (try dsimp only [{gs}]) <;> (try split) <;> (try split) <;> (try simp_all [{simpSetUnfolded}]) <;> (try rfl) <;> (try omega) <;> (try (intros; exfalso; omega)) <;> done",
      s!"{fi} <;> (try unfold {gs}) <;> (try split) <;> (try split) <;> (try simp_all [{simpSetUnfolded}]) <;> (try rfl) <;> (try omega) <;> (try (intros; exfalso; omega)) <;> done",
      s!"{fi} <;> unfold {gs} <;> simp_all [{simpSetUnfolded}] <;> done"]
  -- a function with no recursion: unfolded, and its matches and `if`s split
  -- (a `match` in the source against an `if` in the transcription)
  rungs := rungs ++ [
    s!"unfold {fs} {gs}; (try simp_all [{simpSetUnfolded}]); (try rfl); done",
    s!"unfold {fs} {gs}; (repeat' split) <;> (try simp_all [{simpSetUnfolded}]) <;> (try rfl) <;> (try omega) <;> done"]
  -- the normal-form rungs: the inlined library functions unfolded everywhere
  -- (hypotheses too: functional induction states the source's conditions)
  -- and a library function's transcription turned back into the function
  -- (`libLemmas` right to left): simp knows `List.beq` and `List.elem`, not
  -- their transcriptions
  let back := unfolds.map (s!"{·}.eq_unfold") ++ libLemmas.map (s!"← {·}")
  let unfold := if back.isEmpty then "skip"
    else s!"(try simp only [{", ".intercalate back}] at *)"
  -- an instance's transcription (`instInhabitedNode_ir`, the dictionary
  -- `xs[i]!` takes) turned back into the instance: `rw`, as simp does not
  -- rewrite an instance argument
  let unfold := String.join (instLemmas.map (s!"(try rw [← {·}] at *); ")) ++ unfold
  let normSet := ", ".intercalate ("beq_iff_eq" :: normal ++ lemmas.filter (!libLemmas.contains ·))
  -- the transcription's branches split first (`symm` puts it on the left,
  -- where `split` looks): each case closes as soon as `simp_all` can (with
  -- `let`s of the source's cases unfolded), or `omega` once the hypotheses
  -- are normal; a source `match` with a catch-all arm then reduces by the
  -- case's equation, instead of being split into overlapping cases
  let close := s!"first | (simp_all +zetaDelta [{normSet}]; done) | " ++
    s!"((try simp +zetaDelta [{normSet}] at *); omega) | split"
  if !back.isEmpty || !normal.isEmpty then
    rungs := rungs ++ [
      s!"unfold {fs} {gs}; {unfold}; (try simp_all [{normSet}]); (try rfl); done",
      s!"unfold {fs} {gs}; {unfold}; symm; repeat' ({close})"]
    -- the same `match` with its arms in another order, which `rfl` does not
    -- see through: split, and the other side rewritten by the case's
    -- equation; or under lambdas (`Array.all`): `leanto_lambdas`
    -- (Correctness/Validate/Align.lean) does that inside, at every depth
    if lambdas then
      rungs := rungs ++ [
        s!"unfold {fs} {gs}; {unfold}; (try simp_all [{normSet}]); " ++
        "first | (split <;> (rename_i h; simp only [h]); done) | leanto_lambdas"]
    if arity > 0 then
      rungs := rungs ++ [
        s!"{fi} <;> (try unfold {gs}) <;> {unfold} <;> symm <;> repeat' ({close})"]
  -- a `for` loop over a range, which the transcription prints as `loop`
  -- (`f.loopv1_ir`): `forIn_range` turns the loop into `loop` at its start,
  -- given that `loop` stops at the range's end (`hstop`) and is otherwise
  -- the source's body followed by `loop` at the next index (`hstep`, the
  -- normal-form closer on one iteration)
  if let some l := loop then
    let ls := toString l
    let loopSet := s!"{normSet}, Id.run_pure, apply_ite, apply_dite, " ++
      "Correctness.Validate.Hints.loopNext_done, Correctness.Validate.Hints.loopNext_yield"
    let close := s!"first | (simp_all +zetaDelta [{loopSet}]; done) | " ++
      s!"((try simp +zetaDelta [{loopSet}] at *); omega) | split"
    rungs := rungs ++ [
      s!"unfold {fs} {gs}; (try simp only [Id.run, bind_pure]); " ++
      "first | apply Correctness.Validate.Hints.forIn_range | apply Correctness.Validate.Hints.forIn'_range\n" ++
      s!"  · intro i b h; rw [{ls}]; split; rfl; (exfalso; omega)\n" ++
      s!"  · intro i b h; simp only [Membership.mem] at h; rw [{ls}]; split; (exfalso; omega); " ++
      s!"(try dsimp only); {unfold}; repeat' ({close})"]
  return rungs

/-- Whether `f` is defined by recursion (structural or well-founded): its
value, through its own auxiliary definitions, names itself, a `brecOn` or
`WellFounded.fix`. Only then is functional induction a rung to try. -/
def isRecursive (env : Environment) (f : Name) : Bool := Id.run do
  let some (.defnInfo fd) := env.find? f | return false
  let mut todo : List Expr := [fd.value]
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let e := todo.head!
    todo := todo.tail!
    for c in e.getUsedConstants do
      if c == f || (`WellFounded).isPrefixOf c then return true
      if let .str _ s := c then
        if s == "brecOn" || s == "_unary" || s == "_mutual" then return true
      if c.getPrefix == f && !seen.contains c then
        seen := seen.insert c
        if let some (.defnInfo d) := env.find? c then todo := d.value :: todo
  return false

/-- The explicit arity of `f` if its result is a `Decidable` proposition (a
decision procedure, which the IR computes as a `Bool`). -/
def decidableArity (env : Environment) (f : Name) : Option Nat := Id.run do
  let some ci := env.find? f | return none
  let mut t := ci.type
  let mut n := 0
  repeat
    match t with
    | .forallE _ _ b bi =>
      if bi.isExplicit then n := n + 1
      t := b
    | _ => break
  if t.getAppFn.isConstOf ``Decidable then some n else none

/-- Whether `f` is a library function: declared in Lean's own `Init`, `Std` or
`Lean` (a callee lowering brought in, `List.beq`, `Option.bind`). -/
def isLibrary (env : Environment) (f : Name) : Bool :=
  match env.getModuleIdxFor? f with
  | some i => match env.header.moduleNames[i.toNat]? with
    | some m => [`Init, `Std, `Lean].contains m.getRoot
    | none => false
  | none => false

/-- The command `theorem leantoValidate<k> : f = g`, proved by `tactic` (after
`funext` of the arguments), with the `#print axioms` that checks it. -/
def theoremText (k : Nat) (f g : Name) (arity : Nat) (tactic : String)
    (binders : Option (List Transcribe.Binder) := none) : String :=
  let fs := toString f
  let gs := toString g
  let argText := " ".intercalate ((List.range arity).map (s!"v{·}"))
  let intro := if arity > 0 then s!"  funext {argText}\n" else ""
  match binders with
  | none =>
    "set_option maxRecDepth 2000 in\n" ++
    s!"theorem leantoValidate{k} : {fs} = {gs} := by\n{intro}  {tactic}\n" ++
    s!"#print axioms leantoValidate{k}\n"
  | some bs =>
    -- type parameters: the equation of the functions with every binder
    -- explicit, and `funext` of all of them (the explicit ones `v<i>`)
    let names := Id.run do
      let mut out : List String := []
      let mut i := 0
      let mut j := 0
      for b in bs do
        match b with
        | .explicit | .proof => out := out ++ [s!"v{i}"]; i := i + 1
        | _ => out := out ++ [s!"t{j}"]; j := j + 1
      return out
    let intro := if names.isEmpty then "" else s!"  funext {" ".intercalate names}\n"
    "set_option maxRecDepth 2000 in\n" ++
    s!"theorem leantoValidate{k} : @{fs} = @{gs} := by\n{intro}  {tactic}\n" ++
    s!"#print axioms leantoValidate{k}\n"

/-- The verdict of `fn` from the messages of its proof chunk. -/
def verdictOf (fn : Name) (r : Except String MessageLog) : IO Verdict := do
  let msgs ← match r with
    | .error e => return { fn, proved := false, why := "no proof of the transcription by the automation",
                           detail := oneLine e }
    | .ok msgs => pure msgs
  let errs ← errorTexts msgs
  unless errs.isEmpty do
    return { fn, proved := false, why := "no proof of the transcription by the automation",
             detail := oneLine (errs.headD "") }
  let mut axs : Option (List String) := none
  for m in msgs.toList do
    if m.severity == .information then
      if let some l := axiomsIn (← m.toString) then axs := some l
  match axs with
  | none => return { fn, proved := false, why := "the axioms of the proof were not reported" }
  | some l =>
    match l.filter (!allowedAxioms.contains ·) with
    | [] => return { fn, proved := true }
    | bad :: _ => return { fn, proved := false, why := s!"the proof uses the axiom {bad}" }

/-! ## Link 1 without the hypothesis: the denotation (Leanto/Denote.lean)

For the printed functions whose types the denotation covers, one meaning `G`
of them all is stated (`leantoDenG<i>`: each function's name, its covered
parameter and result types, and its printed `f_ir`, uncurried), and for each
one `FnOk G params ret body sem` is proved, with `params ret body` its plain
IR as a term (`ToExpr`), by `refine ⟨_, rfl, ?_⟩` (the denotation computes)
and one unfolding of `f_ir` (`f_ir.eq_def`) closed by `kernel_rfl` (the kernel
checks that the unfolded `f_ir` is the denotation), against the part of `G` the
body looks up (itself and its callees, `Fns.cons`), each entry shown to be
`G`'s by the kernel (`Sub_cons`). A function that fails is
dropped from `G`, with every function that calls it, and the rest are proved
again against the smaller `G`, until all of `G` is proved: that is `GOk` for the
program (Correctness/Transcription/Sound.lean), so `transcription_faithful`
holds for each of them. -/

/-- Add the definition `n : ty := val` (checked by the kernel). -/
def addDef (env : Environment) (n : Name) (ty val : Expr) : IO (Except String Environment) := do
  try
    let decl := Declaration.defnDecl
      { name := n, levelParams := [], type := ty, value := val, hints := .abbrev, safety := .safe }
    let (_, st) ← (Lean.addDecl decl).toIO { fileName := "<leanto>", fileMap := default } { env }
    return .ok st.env
  catch e => return .error (toString e)

/-- An IR type's head, for a reason. -/
def tyHead : IR.Ty → String
  | .nat => "Nat" | .int => "Int" | .bool => "Bool" | .string => "String" | .unit => "Unit"
  | .float => "Float" | .char => "Char" | .uint b => s!"UInt{b}" | .sint b => s!"Int{b}"
  | .list t => s!"List {tyHead t}" | .array _ => "Array" | .option t => s!"Option {tyHead t}"
  | .except .. => "Except" | .prod a b => s!"({tyHead a} × {tyHead b})" | .map .. => "HashMap"
  | .tmap .. => "TreeMap" | .fn .. => "a function type" | .named .. => "a structure or inductive"
  | .var _ => "a type parameter" | .index => "index" | .bounded _ => "Nat53/Int53"
  | .strBuf => "string buffer"

/-- The first IR type in `t` the denotation does not cover. -/
def tyWhy (t : IR.Ty) : String :=
  match t with
  | .list u | .option u | .array u => if (Denote.ofTy u).isSome then s!"type {tyHead t}" else tyWhy u
  | .prod a b => if (Denote.ofTy a).isNone then tyWhy a else if (Denote.ofTy b).isNone then tyWhy b
    else s!"type {tyHead t}"
  | .map k v =>
    if (Denote.ofKTy k).isNone then s!"a map keyed by type {tyHead k}"
    else if v != .unit && (Denote.ofTy v).isNone then tyWhy v else s!"type {tyHead t}"
  | _ => s!"type {tyHead t}"

/-- Whether the denotation has the primitive `op` at some result type. -/
def primCovered (op : IR.Prim) : Bool :=
  Denote.isHinted op ||
    [Denote.STy.nat, .int, .bool, .string, .list .nat, .prod .nat .nat].any (fun t => (Denote.denPrim (U := ⟨fun _ => none, []⟩) op t).isSome) ||
    [Denote.STy.nat, .bool, .list .nat, .array .nat].any (fun t =>
      [none, some [.array .nat, .nat], some [.array .nat]].any fun hs =>
        (Denote.denArr (U := ⟨fun _ => none, []⟩) op t hs).isSome) ||
    -- the primitives that take a lambda (`Denote.denHO`)
    [IR.Prim.list_map, .option_map, .list_filter, .list_all, .list_any, .list_foldl, .array_foldl,
      .array_modify, .array_all, .array_any].contains op ||
    -- the map and set primitives (`Denote.denMap`)
    [IR.Prim.map_empty, .map_insert, .map_erase, .map_get, .map_get_d, .map_contains, .map_size,
      .map_is_empty].contains op ||
    -- `Denote.denMisc`
    [IR.Prim.nat_max, .nat_min, .nat_repr, .int_neg, .string_length, .list_range, .list_reverse,
      .list_append, .option_some, .option_get_d, .option_is_some, .option_is_none].contains op

mutual
/-- The first construct of an expression outside the denotation's subset
(syntactic: a diagnostic for `validate --verbose`, not part of any proof). -/
partial def exprWhy : IR.Expr → Option String
  | .var _ => none
  | .lit l => match l with
    | .nat _ | .str _ | .bool _ | .unit => none
    | _ => some "a literal of a type it does not cover"
  | .call _ args => args.findSome? exprWhy
  | .lambda _ _ b => blockWhy b
  | .prim op args =>
    if primCovered op then args.findSome? exprWhy else some s!"primitive {repr op}"
  | e => some s!"expression {Transcribe.exprKind e}"

/-- The first construct of a block outside the denotation's subset. -/
partial def blockWhy : List IR.Stmt → Option String
  | [] => none
  | .return_ e :: _ => exprWhy e
  | .if_ c t e :: _ => (exprWhy c).orElse fun _ => (blockWhy t).orElse fun _ => blockWhy e
  | .match_ sc ty arms d :: _ =>
    match ty with
    | .list _ | .option _ =>
      if (Denote.ofTy ty).isNone then some s!"match on {tyWhy ty}" else
      (exprWhy sc).orElse fun _ => (arms.findSome? fun (.mk _ _ b) => blockWhy b).orElse fun _ =>
        d.bind blockWhy
    | _ => some s!"match on {tyHead ty}"
  | .let_ _ ty e :: rest =>
    if (Denote.ofTy ty).isNone then some s!"let of {tyWhy ty}" else
    (exprWhy e).orElse fun _ => blockWhy rest
  | s :: _ => some s!"form {Transcribe.stmtKind s}"
end

/-- The term `x.2.2…1` that is the `i`-th argument of an uncurried tuple. -/
def argProj (i : Nat) : String := "x" ++ String.join (List.replicate i ".2") ++ ".1"

/-! ### The universe of user types

The program's structures and inductives the denotation covers, built in
the environment the transcriptions were elaborated in: for each one, an IR
encoder (`leantoDenEnc<i>`, the record `.rec_ n c fields` the evaluator's
`construct` builds, structural), its constructors (IR name, fields, Lean
constructor), its eliminator (Lean's `match`) and, for a structure, its
fields; then `UDefOk` of it (`leantoDenOk<i>`), which the kernel checks. A
type that fails any step is left out, with the types that use it; the
universe (`leantoDenU`) is the rest, and `leantoDenUOk` is `UnivOk` of it,
the fact `GOk` needs of it (Correctness/Transcription/Sound.lean). -/

/-- The IR's user types in `t`. -/
def userRefs : IR.Ty → List Name
  | .named n [] => [n]
  | .list t | .option t => userRefs t
  | .prod a b => userRefs a ++ userRefs b
  | .map _ v => userRefs v
  | _ => []

/-- The IR encoding of the Lean value `v` of the covered type `u`, as text:
`enc M u v` unfolded, with each user type's encoder by `encName`. -/
partial def encText (encName : Name → String) (u : Denote.STy) (v : String) : String :=
  let V := "Leanto.IR.Eval.Val"
  match u with
  | .nat => s!"({V}.nat {v})"
  | .int => s!"({V}.int {v})"
  | .bool => s!"({V}.bool {v})"
  | .string => s!"({V}.str {v})"
  | .unit => s!"{V}.unit"
  | .list t => s!"({V}.list ({v}.map (fun y => {encText encName t "y"})))"
  | .option t => s!"({V}.opt ({v}.map (fun y => {encText encName t "y"})))"
  | .prod a b => s!"({V}.prod {encText encName a s!"{v}.1"} {encText encName b s!"{v}.2"})"
  | .user n => s!"(Leanto.Denote.notUndef ({encName n} {v}))"
  | .fixed k => s!"(Leanto.Denote.FW.val {reprStr k} {v})"
  | .array t => s!"({V}.array ({v}.map (fun y => {encText encName t "y"})))"
  | .float => s!"({V}.float {v})"
  | .char => s!"({V}.char {v})"
  | .hmap k t => s!"(Leanto.Denote.encMap {k.text} (fun y => {encText encName t "y"}) {v})"
  | .hset k => s!"(Leanto.Denote.encSet {k.text} {v})"

/-- A user type, ready to print: its IR name, its Lean constructors with
their IR names and fields, and whether it is a structure. -/
structure UserTy where
  name : Name
  ctors : List (Name × String × List (String × Denote.STy))
  struct : Bool

/-- The user type `d` as the universe would hold it, or why it cannot. -/
def userTyOf (env : Environment) (d : IR.TypeDecl) : Except String UserTy := do
  let (n, struct, irCtors) ← match d with
    | .struct n [] fs => pure (n, true, [((none : Option String), fs.map fun f => (f.name, f.ty))])
    | .enum n cs _ => pure (n, false, cs.map fun c => (some c, []))
    | .union n [] cs => pure (n, false, cs.map fun c => (some c.name, c.fields.map fun f => (f.name, f.ty)))
    | _ => throw "it has type parameters"
  if isPrivateName n then throw "it is private"
  let some (.inductInfo iv) := env.find? n | throw "it is not an inductive type of the environment"
  unless iv.numParams == 0 && iv.numIndices == 0 do
    throw "it has parameters or indices"
  unless iv.ctors.length == irCtors.length do
    throw s!"{iv.ctors.length} Lean constructors, {irCtors.length} in the IR"
  let mut ctors := []
  for (c, (irName, fs)) in iv.ctors.zip irCtors do
    let some (.ctorInfo cv) := env.find? c | throw s!"{c} is not a constructor"
    let name := Lower.sanitizeField c
    if let some m := irName then
      unless m == name do throw s!"the IR's constructor {m} is not Lean's {name}"
    unless cv.numFields == fs.length do
      throw s!"{c} has {cv.numFields} fields, {fs.length} in the IR (an erased field)"
    let mut tys := []
    for (f, t) in fs do
      let some u := Denote.ofTy t | throw s!"field {f}: {tyWhy t}"
      tys := tys ++ [(f, u)]
    ctors := ctors ++ [(c, name, tys)]
  return { name := n, ctors, struct }

/-- The user types of `types` the universe can hold, users after the types
they use (a type may hold itself directly, not inside a list, option or
pair), and why each other one is left out. -/
def userTysOf (env : Environment) (types : List IR.TypeDecl) :
    Array UserTy × Std.HashMap Name String := Id.run do
  let mut why : Std.HashMap Name String := {}
  let mut cands : Array UserTy := #[]
  for d in types do
    match userTyOf env d with
    | .ok u => cands := cands.push u
    | .error e => why := why.insert d.name e
  -- a field's user types: itself directly, or one placed before
  let mut out : Array UserTy := #[]
  let mut changed := true
  while changed do
    changed := false
    for u in cands do
      if out.any (·.name == u.name) then continue
      let ok := u.ctors.all fun (_, _, fs) => fs.all fun (_, t) =>
        match t with
        | .user m => m == u.name || out.any (·.name == m)
        | _ => (userRefs' t).all fun m => m != u.name && out.any (·.name == m)
      if ok then
        out := out.push u
        changed := true
  for u in cands do
    unless out.any (·.name == u.name) do
      why := why.insert u.name "it holds a type outside the universe, or itself inside a list, option or pair"
  return (out, why)
where
  userRefs' : Denote.STy → List Name
    | .user m => [m]
    | .list t | .option t | .array t => userRefs' t
    | .prod a b => userRefs' a ++ userRefs' b
    | .hmap _ v => userRefs' v
    | _ => []

/-- The text of a tuple `(a0, a1, ())`. -/
def tupleText (xs : List String) : String :=
  "(" ++ ", ".intercalate (xs ++ ["()"]) ++ ")"

/-- Elaborate `text`; its first error, if any. -/
def elabErr (text : String) (env : Environment) : IO (Environment × Option String) := do
  let (env', res) ← elabChunk text env
  let err ← match res with
    | .ok msgs => pure ((← errorTexts msgs).head?)
    | .error e => pure (some e)
  return (if err.isSome then env else env', err.map oneLine)

/-- Build the universe of `types` in `env` (`leantoDenU`, `leantoDenUOk`),
and say why each type left out is. -/
def buildUniv (env : Environment) (types : List IR.TypeDecl) :
    IO (Environment × Std.HashMap Name String) := do
  let (tys, why0) := userTysOf env types
  let mut why := why0
  let mut env := env
  -- the encoders
  let mut idx : Std.HashMap Name Nat := {}
  let mut kept : Array (UserTy × Nat) := #[]
  for (u, i) in tys.zipIdx do
    let refs := u.ctors.flatMap fun (_, _, fs) => fs.flatMap fun (_, t) => userTysOf.userRefs' t
    if let some m := refs.find? (fun m => m != u.name && !idx.contains m) then
      why := why.insert u.name s!"it holds {m}, left out"
      continue
    let idx' := idx.insert u.name i
    let encName := fun m => s!"leantoDenEnc{idx'.getD m 0}"
    let arms := u.ctors.map fun (c, name, fs) =>
      let vs := (List.range fs.length).map (s!"a{·}")
      let body := s!"Leanto.IR.Eval.Val.rec_ `{u.name} \"{name}\" [" ++
        ", ".intercalate ((fs.zip vs).map fun ((f, t), v) => s!"(\"{f}\", {encText encName t v})") ++ "]"
      s!"  | _root_.{c} {" ".intercalate vs} => {body}\n"
    let text := s!"noncomputable def leantoDenEnc{i} : _root_.{u.name} → Leanto.IR.Eval.Val\n" ++ String.join arms
    let (env', err) ← elabErr text env
    if let some e := err then
      why := why.insert u.name s!"its encoder does not elaborate: {e}"
      continue
    env := env'
    idx := idx'
    kept := kept.push (u, i)
  -- the map of Lean types
  let mText := "noncomputable def leantoDenM : Leanto.Denote.TyMap := fun m =>\n" ++
    String.join (kept.toList.map fun (u, i) =>
      s!"  if m = `{u.name} then some ⟨_root_.{u.name}, leantoDenEnc{i}⟩ else\n") ++ "  none\n"
  let (envM, errM) ← elabErr mText env
  if let some e := errM then
    for (u, _) in kept do why := why.insert u.name s!"the map of user types does not elaborate: {e}"
    let (env', _) ← elabErr "noncomputable def leantoDenU : Leanto.Denote.Univ := ⟨fun _ => none, []⟩\ntheorem leantoDenUOk : Leanto.Denote.UnivOk leantoDenU := trivial\n" env
    return (env', why)
  env := envM
  -- the constructors, eliminator, fields and their facts
  let mut defs : Array Nat := #[]
  for (u, i) in kept do
    let ctorText := fun ((c, name, fs) : Name × String × List (String × Denote.STy)) =>
      let args := " ".intercalate ((List.range fs.length).map argProj)
      s!"⟨\"{name}\", [{", ".intercalate (fs.map fun (f, t) => s!"(\"{f}\", {t.text})")}], " ++
        s!"fun {if fs.isEmpty then "_" else "x"} => (_root_.{c} {args} : _root_.{u.name})⟩"
    let pats := u.ctors.map fun (c, _, fs) =>
      let vs := (List.range fs.length).map (s!"a{·}")
      (s!"_root_.{c} {" ".intercalate vs}", tupleText vs)
    let sel := fun (k : Nat) (body : String) =>
      s!"(as{String.join (List.replicate k ".2")}.1 {body})"
    let elimArms := (pats.zipIdx.map fun ((pat, tup), k) =>
      s!"    | {pat} => {sel k tup}\n")
    let orAt := fun (k : Nat) (body : String) =>
      String.join (List.replicate k "Or.inr (") ++ s!"Or.inl {body}" ++ String.join (List.replicate k ")")
    let elimProofArms := (pats.zipIdx.map fun ((pat, tup), k) =>
      s!"    | {pat} => {orAt k s!"⟨{tup}, rfl, rfl⟩"}\n")
    let ctorsOk := u.ctors.foldr (fun _ acc => s!"⟨fun _ => rfl, {acc}⟩") "trivial"
    let (projText, projOk) := match u.struct, u.ctors, pats with
      | true, [c], [(pat, tup)] =>
        (s!"some ⟨{ctorText c}, fun t => match (t : _root_.{u.name}) with | {pat} => {tup}⟩",
         s!"fun t => match (t : _root_.{u.name}) with | {pat} => rfl")
      | _, _, _ => ("none", "trivial")
    let text :=
      s!"noncomputable def leantoDenCtors{i} : List (Leanto.Denote.CtorInfo leantoDenM `{u.name}) :=\n" ++
      s!"  [{", ".intercalate (u.ctors.map ctorText)}]\n" ++
      s!"noncomputable def leantoDenDef{i} : Leanto.Denote.UDef leantoDenM `{u.name} where\n" ++
      s!"  ctors := leantoDenCtors{i}\n" ++
      s!"  elim := fun \{β} t as => (match (t : _root_.{u.name}), (as : Leanto.Denote.Arms leantoDenM `{u.name} β leantoDenCtors{i}) with\n" ++
      String.join (elimArms.map fun a => a.replace " => " ", as => ") ++ "    )\n" ++
      s!"  proj := {projText}\n" ++
      s!"theorem leantoDenOk{i} : Leanto.Denote.UDefOk leantoDenM `{u.name} leantoDenDef{i} :=\n" ++
      s!"  ⟨{ctorsOk}, fun t _ as => match (t : _root_.{u.name}) with\n" ++ String.join elimProofArms ++
      s!"    , {projOk}⟩\n" ++
      s!"#print axioms leantoDenOk{i}\n"
    let (env', res) ← elabChunk text env
    let v ← verdictOf (.mkSimple s!"leantoDenOk{i}") res
    if v.proved then
      env := env'
      defs := defs.push i
    else
      why := why.insert u.name s!"its constructors' facts are not proved: {oneLine v.detail}"
  let uText := "noncomputable def leantoDenU : Leanto.Denote.Univ := ⟨leantoDenM, [" ++
    ", ".intercalate (defs.toList.map fun i => s!"⟨_, leantoDenDef{i}⟩") ++ "]⟩\n" ++
    "theorem leantoDenUOk : Leanto.Denote.UnivOk leantoDenU :=\n  " ++
    defs.foldr (fun i acc => s!"⟨leantoDenOk{i}, {acc}⟩") "trivial" ++ "\n"
  let (envU, errU) ← elabErr uText env
  if let some e := errU then
    throw (IO.userError s!"the universe of user types does not elaborate: {e}")
  return (envU, why)

/-- The heartbeat bound (thousands of small allocations, Lean's
`maxHeartbeats`; the kernel counts them too) of each function's denotation
check. A right transcription's check is a few hundred; a check that runs
away ends as a deterministic timeout, so the function keeps the
transcription hypothesis, instead of taking the machine's memory (at
Lean's default, 200000, a kernel check can hold some 38 GB). Measured
2026-12-16: 20000 heartbeats hold about 2.3 GB above the process's own. -/
def denHeartbeats : Nat := 20000

/-- The functions of `printed` that the kernel accepts as the denotation of
their plain IR, and why each other one is not. `univText` defines
`leantoDenU`, the universe of the program's user types. -/
def denotedOf (env : Environment) (printed : Array (IR.FnDecl × Name))
    (types : List IR.TypeDecl := []) : IO (Std.HashMap Name String) := do
  let mut why : Std.HashMap Name String := {}
  -- the universe of user types
  let (envU, tyWhy') ← buildUniv env types
  let mut env := envU
  let inUniv : Name → Bool := fun n => (envU.find? (.mkSimple "leantoDenM")).isSome &&
    types.any (·.name == n) && !tyWhy'.contains n
  -- the candidates: covered types, and their IR, name and meaning in the environment
  let mut cands : Array (IR.FnDecl × Name × Nat) := #[]
  let mut k := 0
  for (f, g) in printed do
    k := k + 1
    let some ps := f.params.mapM (Denote.ofTy ·.2)
      | why := why.insert f.name s!"a parameter of {(f.params.find? (Denote.ofTy ·.2 |>.isNone)).map (tyWhy ·.2) |>.getD "?"}"
    let some r := Denote.ofTy f.ret
      | why := why.insert f.name s!"a result of {tyWhy f.ret}"
    let users := (r :: ps).flatMap userTysOf.userRefs'
    if let some m := users.find? (!inUniv ·) then
      why := why.insert f.name s!"the user type {m} is outside the universe: {tyWhy'.getD m "not a type of the program"}"
      continue
    let irTy := ToExpr.toTypeExpr (α := List (String × IR.Ty) × IR.Ty × List IR.Stmt)
    let r1 ← addDef env (.mkSimple s!"leantoDenIr{k}") irTy (toExpr (f.params, f.ret, f.body))
    let .ok env1 := r1 | why := why.insert f.name "its IR is not a term"
    let r2 ← addDef env1 (.mkSimple s!"leantoDenName{k}") (ToExpr.toTypeExpr (α := Name)) (toExpr f.name)
    let .ok env2 := r2 | why := why.insert f.name "its name is not a term"
    let args := " ".intercalate ((List.range f.params.length).map argProj)
    let fn := if f.params.isEmpty then s!"fun _ => {g}" else s!"fun x => {g} {args}"
    let semText := s!"noncomputable def leantoDenSem{k} : Leanto.Denote.FnSem leantoDenU := " ++
      s!"⟨[{", ".intercalate (ps.map (·.text))}], {r.text}, {fn}⟩\n"
    let (env3, res) ← elabChunk semText env2
    let err ← match res with
      | .ok msgs => pure ((← errorTexts msgs).head?)
      | .error e => pure (some e)
    if let some e := err then
      why := why.insert f.name s!"its meaning does not elaborate: {oneLine e}"
      continue
    env := env3
    cands := cands.push (f, g, k)
  -- the rounds: a function that fails leaves `G` with its callers
  let mut live := cands
  let mut round := 0
  let mut done := false
  while !done && !live.isEmpty do
    round := round + 1
    done := true
    -- a chain of small definitions, each deferring to the one before: one
    -- `if` per function in a single term exceeds the elaborator's recursion
    -- depth on a large program
    let mut gText := s!"noncomputable def leantoDenG{round}_0 : Leanto.Denote.Fns leantoDenU := fun _ => none\n"
    let mut prev := s!"leantoDenG{round}_0"
    for (_, _, j) in live do
      gText := gText ++ s!"noncomputable def leantoDenG{round}_{j} : Leanto.Denote.Fns leantoDenU := fun n =>\n" ++
        s!"  if n = leantoDenName{j} then some leantoDenSem{j} else {prev} n\n"
      prev := s!"leantoDenG{round}_{j}"
    gText := gText ++ s!"noncomputable def leantoDenG{round} : Leanto.Denote.Fns leantoDenU := {prev}\n"
    let (envG, resG) ← elabChunk gText env
    let errG ← match resG with
      | .ok msgs => pure ((← errorTexts msgs).head?)
      | .error e => pure (some e)
    if let some e := errG then
      for (f, _, _) in live do
        why := why.insert f.name s!"the meaning of the module's functions does not elaborate: {oneLine e}"
      live := #[]
      break
    env := envG
    let mut failed : Array Name := #[]
    let index : Std.HashMap Name Nat := live.foldl (fun m (f, _, j) => m.insert f.name j) {}
    for (f, g, j) in live do
      let args := " ".intercalate ((List.range f.params.length).map argProj)
      -- the part of `G` the body looks up: itself and its callees, so the
      -- denotation computes against a few names (`GOk` takes a part of `G`,
      -- Correctness/Transcription/Sound.lean); each entry is `G`'s, by the kernel
      let part := ((f.name :: Transcribe.callsS f.body).eraseDups).filterMap (index[·]?)
      let gPart := part.foldr (fun i acc => s!"(Leanto.Denote.Fns.cons leantoDenName{i} leantoDenSem{i} {acc})")
        "(Leanto.Denote.Fns.nil (U := leantoDenU))"
      let subProof := part.foldr (fun _ acc => s!"(Leanto.Denote.Sub_cons (by kernel_rfl) {acc})")
        "(Leanto.Denote.Sub_nil _)"
      let thm := s!"set_option maxHeartbeats {denHeartbeats} in\n" ++
        s!"theorem leantoDen{round}_{j} : ∃ G', Leanto.Denote.Sub G' leantoDenG{round} ∧ " ++
        s!"Leanto.Denote.FnOk G' leantoDenIr{j}.1 leantoDenIr{j}.2.1 leantoDenIr{j}.2.2 leantoDenSem{j} := by\n" ++
        s!"  refine ⟨{gPart}, {subProof}, ?_⟩\n" ++
        s!"  refine ⟨_, rfl, ?_⟩\n  intro x\n" ++
        s!"  first\n    | exact ({g}.eq_def {args}).trans (by kernel_rfl)\n    | kernel_rfl\n" ++
        s!"#print axioms leantoDen{round}_{j}\n"
      let (env', r) ← elabChunk thm env
      let v ← verdictOf f.name r
      if v.proved then
        env := env'
      else
        failed := failed.push f.name
        -- the first step fails when the denotation does not compute (a form,
        -- primitive or call outside it); the second when the kernel finds
        -- the unfolded `f_ir` is not the denotation
        let first := (v.detail.splitOn "denFn").length > 1
        why := why.insert f.name (if first then s!"outside the denotation: {(blockWhy f.body).getD "a call of a function not denoted"}"
          else s!"the kernel does not find f_ir to be its body's denotation ({v.detail})")
    unless failed.isEmpty do
      done := false
      -- the callers of a failed function fail with it
      let mut gone := failed
      let mut changed := true
      while changed do
        changed := false
        for (f, _, _) in live do
          if !gone.contains f.name && (Transcribe.callsS f.body).any gone.contains then
            gone := gone.push f.name
            why := why.insert f.name s!"calls a function that is not denoted"
            changed := true
      live := live.filter fun (f, _, _) => !gone.contains f.name
  let mut out : Std.HashMap Name String := why
  for (f, _, _) in live do out := out.insert f.name ""
  return out

/-- `verdicts` from given transcriptions: `parts` is `transcribeParts fns`, or
a changed one (the test of a wrong transcription, tests/validate/Mutant.lean). -/
def verdictsOf (env : Environment) (fns : Array IR.FnDecl)
    (parts : Array (IR.FnDecl × Except String String))
    (foldLemmas : Std.HashMap Name String := {}) (types : List IR.TypeDecl := []) : IO (Array Verdict) := do
  let mut env := env
  let mut byName : Std.HashMap Name Verdict := {}
  let mut todo : Array (IR.FnDecl × String) := #[]
  for (f, r) in parts do
    match r with
    | .ok t => todo := todo.push (f, t)
    | .error why =>
      byName := byName.insert f.name { fn := f.name, proved := false, why := "not transcribed: " ++ oneLine why }
  -- the printed definitions elaborate in rounds: one whose callee is not
  -- yet in the environment waits for the next round
  let mut printed : Array (IR.FnDecl × Name) := #[]
  let mut changed := true
  while changed && !todo.isEmpty do
    changed := false
    let mut rest : Array (IR.FnDecl × String) := #[]
    for (f, t) in todo do
      let (env', r) ← if t.startsWith "-- " then pure (env, .ok {}) else elabChunk t env
      let ok ← match r with
        | .ok msgs => pure (← errorTexts msgs).isEmpty
        | .error _ => pure false
      -- a function of a mutual block is printed with the block (its own
      -- text is a comment): it waits until the block is in the environment
      let inEnv := match Transcribe.irName f.name with
        | .ok g => env'.contains g
        | .error _ => true
      if ok && inEnv then
        env := env'
        changed := true
        if let .ok g := Transcribe.irName f.name then printed := printed.push (f, g)
      else
        rest := rest.push (f, t)
    todo := rest
  for (f, _) in todo do
    byName := byName.insert f.name { fn := f.name, proved := false, why := "the transcription does not elaborate" }
  -- the proofs, callees first (`printed` is in elaboration order): a proved
  -- equation is a simp lemma for the callers after it
  let mut proved : Array String := #[]
  -- the proved equations of library functions (`isLibrary`)
  let mut provedLib : Array String := #[]
  -- the proved equations of instances (`instInhabitedNode = instInhabitedNode_ir`)
  let mut provedInst : Array String := #[]
  -- an enum's `==` (derived `BEq`) is the comparison of constructor indices
  -- the transcription prints (`enum_eq`): proved per enum type, by `rfl` or
  -- by cases, and a normal-form lemma for every function
  let mut enumLemmas : List String := []
  for t in types do
    if let .enum n _ _ := t then
      let i := enumLemmas.length
      let thm := s!"theorem leantoEnumBeq{i} (a b : {n}) : (a == b) = decide (a.ctorIdx = b.ctorIdx) := by\n" ++
        "  first | rfl | (cases a <;> cases b <;> rfl)\n" ++ s!"#print axioms leantoEnumBeq{i}\n"
      let (env', r) ← elabChunk thm env
      if (← verdictOf n r).proved then
        env := env'
        enumLemmas := enumLemmas ++ [s!"leantoEnumBeq{i}"]
  -- a structure's or inductive's derived `BEq` (`instBEqEntry`, whose `beq`
  -- the transcription calls, `instBEqEntry.beq_ir`): `a == b` is that `beq`,
  -- by `rfl`, so a proved `beq = beq_ir` rewrites the source's `==`
  for t in types do
    let n := t.name
    let some last := n.components.getLast? | continue
    let inst := n.getPrefix.str s!"instBEq{last}"
    if !env.contains (inst.str "beq") || (t matches .enum ..) then continue
    let i := enumLemmas.length
    let thm := s!"theorem leantoEnumBeq{i} (a b : {n}) : (a == b) = {inst}.beq a b := rfl\n" ++
      s!"#print axioms leantoEnumBeq{i}\n"
    let (env', r) ← elabChunk thm env
    if (← verdictOf n r).proved then
      env := env'
      enumLemmas := enumLemmas ++ [s!"leantoEnumBeq{i}"]
  let mut k := 0
  -- each Lean mutual block's joint proof, by its first function: its index
  -- and the block, or none when it was not found
  let mut mutualProofs : Std.HashMap Name (Option (Nat × List Name)) := {}
  for (f, g) in printed do
    let lemmas := (hintLemmas.filter env.contains).map toString ++ proved.toList
    let mut verdict : Verdict := { fn := f.name, proved := false, why := "no proof of the transcription by the automation" }
    -- a helper lowering made has no Lean function to be equal to: its
    -- transcription is only what its callers' transcriptions call
    if !env.contains f.name then
      byName := byName.insert f.name
        { verdict with why := "a helper lowering made: no Lean function to prove it equal to" }
      -- a loop's helper: the fold it computes (`Transcribe.foldLemma`), proved
      -- here, is a simp lemma for its callers' proofs
      if let some l := foldLemmas[f.name]? then
        let (env', r) ← elabChunk l env
        let ok ← match r with
          | .ok msgs => pure (← errorTexts msgs).isEmpty
          | .error _ => pure false
        if ok then
          env := env'
          proved := proved.push s!"{g}_fold"
      k := k + 1
      continue
    -- a decision procedure (a derived `DecidableEq`'s `decEq`): the IR
    -- computes its `Bool`, so its equation is `decide (f a b) = f_ir a b`,
    -- proved by cases on the arguments; callers' proofs use it right to left
    -- (`f_ir a b` back to `decide (a = b)`), like a library function's
    if let some n := decidableArity env f.name then
      -- (a helper only: an exported function's verdict is `f = f_ir` itself)
      if n == f.params.length && n > 0 && !f.exported then
        let vs := " ".intercalate ((List.range n).map (s!"v{·}"))
        let cases := " <;> ".intercalate ((List.range n).map (s!"cases v{·}"))
        let set := ", ".intercalate ("Bool.beq_eq_decide_eq" :: lemmas)
        let mut got := false
        for tac in [s!"unfold {g}; simp_all [{set}]; done",
                    s!"({cases}) <;> unfold {g} <;> simp_all [{set}] <;> done"] do
          let text := "set_option maxRecDepth 2000 in
" ++
            s!"theorem leantoValidate{k} : ∀ {vs}, @Decidable.decide _ ({f.name} {vs}) = {g} {vs} := by
" ++
            s!"  intro {vs}
  {tac}
#print axioms leantoValidate{k}
"
          let (env', r) ← elabChunk text env
          let v ← verdictOf f.name r
          if v.proved then
            env := env'
            proved := proved.push s!"leantoValidate{k}"
            provedLib := provedLib.push s!"leantoValidate{k}"
            byName := byName.insert f.name v
            got := true
            break
          verdict := { v with why := "no proof of the transcription by the automation" }
        unless got do byName := byName.insert f.name verdict
        k := k + 1
        continue
    -- a function of a Lean mutual block: the block's equations, proved
    -- together by its `mutual_induct`, give this one's
    let group := match env.find? f.name with
      | some (.defnInfo d) => if d.all.length > 1 then d.all else []
      | _ => []
    if !group.isEmpty then
      let key := group.head!
      unless mutualProofs.contains key do
        let members := group.filterMap fun h => printed.find? (·.1.name == h)
        let res ← if members.length != group.length then pure none else do
          let m := mutualProofs.size
          let stmt := " ∧ ".intercalate (members.map fun (fd, gd) =>
            let vs := (List.range fd.params.length).map (s!"v{·}")
            if vs.isEmpty then s!"({fd.name} = {gd})"
            else s!"(∀ {" ".intercalate vs}, {fd.name} {" ".intercalate vs} = {gd} {" ".intercalate vs})")
          let unfolds := " | ".intercalate (members.map fun (_, gd) => s!"rw [{gd}.eq_def]")
          let defs := ", ".intercalate (members.map fun (fd, _) => toString fd.name)
          let extra := if lemmas.isEmpty then "" else ", " ++ ", ".intercalate lemmas
          let finishers := [s!"simp_all [{defs}{extra}]",
            s!"simp_all [{defs}, Bool.beq_eq_decide_eq, bne{extra}] <;> (try split) <;> (try simp_all) <;> (try omega)",
            s!"(simp [{defs}{extra}] <;> simp_all)",
            s!"(simp only [{defs}] <;> split <;> simp_all [{extra.drop 2}])"]
          let mut got : Option Nat := none
          for fin in finishers do
            let thm := "set_option maxRecDepth 2000 in\n" ++
              s!"theorem leantoMut{m} : {stmt} := by\n" ++
              s!"  apply {key}.mutual_induct <;> intros <;> (first | {unfolds}) <;> {fin}\n" ++
              s!"#print axioms leantoMut{m}\n"
            let (env', r) ← elabChunk thm env
            if (← verdictOf key r).proved then
              env := env'
              got := some m
              break
          pure got
        mutualProofs := mutualProofs.insert key (res.map fun m => (m, group))
      if let some (some (m, grp)) := mutualProofs[key]? then
        let i := grp.idxOf f.name
        let n := grp.length
        let proj := String.join (List.replicate i ".2") ++ (if i + 1 < n then ".1" else "")
        let args := " ".intercalate ((List.range f.params.length).map (s!"v{·}"))
        let (env', r) ← elabChunk (theoremText k f.name g f.params.length s!"exact leantoMut{m}{proj} {args}") env
        let v ← verdictOf f.name r
        if v.proved then
          env := env'
          proved := proved.push s!"leantoValidate{k}"
          byName := byName.insert f.name v
          k := k + 1
          continue
    let normal := (normalLemmas.filter env.contains).map toString ++ enumLemmas
    let bs := if f.typeParams.isEmpty then none
      else (env.find? f.name).map (Transcribe.binderKindsP ·.type)
    let explicit := bs.map fun bs => (bs.filter (fun b => b == .explicit || b == .proof)).length
    let dbgTac ← IO.getEnv "LEANTO_DEBUG_TAC" -- TEMP
    let isDbg := (← IO.getEnv "LEANTO_DEBUG_FN") == some (toString f.name) -- TEMP
    let normSetDbg := ", ".intercalate ("beq_iff_eq" :: normal ++ lemmas) -- TEMP
    for tac in (if isDbg && dbgTac.isSome then [((dbgTac.getD "").replace "NORM" normSetDbg).replace "FS" (toString f.name) |>.replace "GS" (toString g)] else -- TEMP
      tactics f.name g f.params.length lemmas (inlinedLib env f.name g) normal
        (isRecursive env f.name) explicit (provedLib.toList.filter lemmas.contains)
        (some (f.name.str "loopv1_ir") |>.filter env.contains)
        (env.contains `Correctness.Validate.Align.evalAlign) provedInst.toList) do -- TEMP paren
      let (env', r) ← elabChunk (theoremText k f.name g f.params.length tac bs) env
      let v ← verdictOf f.name r
      if (← IO.getEnv "LEANTO_DEBUG_FN") == some (toString f.name) then -- TEMP
        IO.eprintln s!"RUNG {f.name} {v.proved}\n{theoremText k f.name g f.params.length tac bs}" -- TEMP
        if let .ok ms := r then -- TEMP
          for m in ms.toList do IO.eprintln (← m.toString) -- TEMP
      if v.proved then
        env := env'
        proved := proved.push s!"leantoValidate{k}"
        if isLibrary env f.name then provedLib := provedLib.push s!"leantoValidate{k}"
        if (f.name.components.getLast?.map (·.toString.startsWith "inst")).getD false then
          provedInst := provedInst.push s!"leantoValidate{k}"
        verdict := v
        break
      verdict := { v with why := "no proof of the transcription by the automation" }
    byName := byName.insert f.name verdict
    k := k + 1
  -- link 1 without the hypothesis: which transcriptions are their IR's denotation
  let den ← denotedOf env printed types
  for (f, _) in printed do
    if let some v := byName[f.name]? then
      let w := den.getD f.name "not checked"
      byName := byName.insert f.name { v with denoted := w.isEmpty, denWhy := w }
  return fns.map fun f =>
    byName.getD f.name { fn := f.name, proved := false, why := "not validated" }

/-- The verdicts of the exported functions `fns` of a module: their plain IR
printed (`Leanto.Transcribe.transcribeParts`), each transcription elaborated
in `env`, and each equation proved. Returns one verdict per function of
`fns`, in order. -/
def verdicts (env : Environment) (fns : Array IR.FnDecl) (types : List IR.TypeDecl := []) :
    IO (Array Verdict) := do
  let ((parts, lemmas), _) ← (Transcribe.transcribeAll fns).toIO
    { fileName := "<leanto>", fileMap := default } { env }
  verdictsOf env fns parts lemmas types

/-- `mods` with each exported function's `validated` label set from `vs`
(one verdict per exported function). -/
def attach (mods : Array IR.Module) (vs : Array Verdict) : Array IR.Module :=
  let byName : Std.HashMap Name Verdict := vs.foldl (fun m v => m.insert v.fn v) {}
  mods.map fun m => { m with fns := m.fns.map fun f =>
    if f.exported then
      { f with validated := some ((byName[f.name]?.map Verdict.label).getD (labelTested "not validated")) }
    else f }

end Leanto.Validate
