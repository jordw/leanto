# Proved end to end (proofs-0.8, the composed chain)

What "proved end to end" means for a function, what is proved, what is
assumed, and how many functions it covers. The plan is
[proposals/proofs-0.8.md](../proposals/proofs-0.8.md); the links are its
milestones, composed here.

## The statement

A Lean function `f`, as the theorem sees it (`LeanFn`,
Correctness/EndToEnd/Common.lean): its arguments as one type, the Lean
function `fn`, the transcription `fnIr` that leanto prints from the plain IR
(`leanto dump-ir --lean`, Leanto/Transcribe.lean), and how Lean values are IR
values (`encA`, `encB`: the value correspondence the conformance vectors use).
`p` is the *plain* IR program (`leanto dump-ir --plain`), the one
`gen --validate` transcribes. Everything is stated against the total IR
evaluator, `Leanto.IR.Eval.evalCall`.

**TypeScript** (`Correctness.EndToEnd.TS.ts_end_to_end`,
Correctness/EndToEnd/TS.lean):

```lean
theorem ts_end_to_end (hok : tsE2eOk ty trees p f = true)
    (hval : F.fn = F.fnIr) (hT : TranscriptionFaithful p f F)
    (hdec : p.fns[f]? = some dec)
    (a : F.α) (hr : K.RepKL ty (K.sigKinds dec) (F.encA a) targs)
    (hrun : evalCall p f (F.encA a) fuel = .ok v) :
    ∃ n tv, tsCall ⟨trees⟩ n f targs = some tv ∧ Rep ty (F.encB (F.fn a)) tv
```

On host arguments `targs` that represent the encoded Lean arguments: whenever
the plain IR's evaluation of `f` returns within some fuel, the TypeScript
program (the semantics of its trees, Correctness/Target/TS/Sem.lean) returns,
within some depth, a host value that represents the Lean function's value.
The direction is the one link 3 gives: an IR run that returns is matched by a
TypeScript run that returns; nothing is claimed for an IR run that fails or
runs out of fuel.

**Rust** (`Correctness.EndToEnd.Rust.rust_end_to_end`,
Correctness/EndToEnd/Rust.lean):

```lean
theorem rust_end_to_end (hok : rsE2eOk p trees f = true)
    (hval : F.fn = F.fnIr) (hT : TranscriptionFaithful p f F) :
    ∃ rf, rsRP p trees f = some rf ∧
      (∀ a fuel, evalCallR p (rsRP p trees) rf (F.encA a) fuel = evalCall p f (F.encA a) fuel) ∧
      (∀ a fuel v, evalCallR p (rsRP p trees) rf (F.encA a) fuel = .ok v → v = F.encB (F.fn a)) ∧
      (∀ g ∈ reach p f, ∃ rg, rsRP p trees g = some rg) ∧
      (∀ op ∈ primsOf p (reach p f), RustLink op)
```

The Rust program's call of `f` (the semantics of its checked tree,
Correctness/Target/Rust/Sem.lean) gives exactly what the plain IR gives at
every fuel, the same value or the same fault; so a value it returns encodes
the Lean function's value. Every function the call can reach has a checked
tree (none is printed by the older, unproved path), and every primitive those
functions evaluate has its runtime link (below).

**Go** (`Correctness.EndToEnd.Go.go_end_to_end`, Correctness/EndToEnd/Go.lean;
the representations and the plan: [end-to-end-go.md](end-to-end-go.md)): the
statement of Rust's with the Go trees (`goGP`, `evalCallG`,
Correctness/Target/Go/Sem.lean, `go_eval_eq_ir`) and `GoLink`.

**With no hypothesis.** For a function whose transcription is a denotation
(link 1 below), `ts_end_to_end_den` and `rust_end_to_end_den` (same files)
state the same with `hT` replaced by `hG : GOk p G` and `hf : G f = some sem`,
for `fn : Ts sem.ps → sem.r.T`, the arguments encoded by `encs sem.ps` and the
result by `enc sem.r` (Correctness/Transcription/Basic.lean). `transcription_faithful`
(Correctness/EndToEnd/Transcription.lean) is what discharges it;
`go_end_to_end_den` (Correctness/EndToEnd/Go.lean) is Go's.

The theorems print `propext, Classical.choice, Quot.sound` under
`#print axioms` (checked by `#guard_msgs` in the files). None needs
`ProbeZero`.

## The check: `e2eOk`

`tsE2eOk` (Leanto/EndToEnd/TS.lean) and `rsE2eOk` (Leanto/EndToEnd/Rust.lean)
are `Bool` functions of the backend's trees and the plain program, computed by
`gen` for every exported function, and the theorems' first premise:

* TypeScript: `f` is in `tsOkSet`, the largest set of functions closed under
  calls whose trees (every body is printed from its tree; verdict `tree`)
  `chkFn` accepts against their *plain*
  declarations, calls checked against the set; and every member of the set
  checks (re-checked, so the theorem needs nothing about how the set was
  found).
* Rust: every function `reach p f` names (the call closure, calls inside
  lambdas included) has an accepted tree that `chkFn` accepts against its plain
  declaration, which carries no ownership annotation (`rsCheckedOne`); every
  primitive they evaluate is in `rustLinkedPrims`.
* Go (`goE2eOk`, Leanto/EndToEnd/Go.lean): as Rust, with `goCheckedOne` (the
  tree `chkFn` accepts against the plain declaration, and `capturesOk`: no
  function literal captures a variable the function assigns, since Go's
  closures share what they capture) and `goLinkedPrims`.

## The links, and what each rests on

1. **Lean source = transcription.** Two facts. `fn = fnIr` is proved per
   function at generation time by `gen --validate` (Leanto/Validate.lean); a
   function is labelled proved end to end only when that proof elaborated with
   the standard axioms. `TranscriptionFaithful p f F` (*whenever `evalCall p f`
   on the encoded arguments returns a value, it is the encoding of what `fnIr`
   returns*) is **proved** for every function whose transcription is a
   *denotation*, and stays a named hypothesis for the others:
   * `Leanto/Denote.lean` gives the IR a meaning in Lean: `denFn G params ret
     body` is the Lean function a body denotes, for the types `STy` (Nat, Int,
     Bool, String, Unit, lists, options, pairs) and the forms the printer
     writes for them (variables, literals, the Nat/Int/Bool/String/list
     primitives, calls of functions `G` gives a meaning, `return`, `let`, `if`
     on a Bool or a Nat/Int comparison, `match` on a list or an option).
     `FnOk G params ret body sem` says the body denotes `sem.fn`.
   * `Correctness.Transcription.evalCall_den`
     (Correctness/Transcription/Sound.lean), **proved once for every
     program**: if `GOk p G` (each function `G` names is `p`'s, and its body
     denotes `G`'s meaning of it), a call `evalCall p f (encs sem.ps a) fuel`
     that returns a value returns `enc sem.r (sem.fn a)`. By induction on the
     evaluator's depth index, one lemma per evaluator function (`E_step`,
     `B_step`, `C_step`).
   * `Correctness.EndToEnd.transcription_faithful`
     (Correctness/EndToEnd/Transcription.lean): from it, the hypothesis for
     `LeanFn.ofSem sem fn` (`encA := encs sem.ps`, `encB := enc sem.r`, `fnIr
     := sem.fn`), so `ts_end_to_end_den` and `rust_end_to_end_den` (below)
     have no hypothesis.
   * `gen --validate` establishes `GOk` for the module: one meaning `G` of
     every transcribed function whose types are covered, `G`'s `fn` being the
     printed `f_ir` uncurried, and per function `FnOk` with the plain IR as a
     Lean term (derived `ToExpr` instances: no IR printer), proved by one
     unfolding of `f_ir` and `kernel_rfl` (the kernel checks the unfolded
     `f_ir` *is* the denotation; `tests/validate/Denote.lean` checks a wrong
     IR is rejected). A function that fails leaves `G` with its callers, and
     the rest are proved again.
   What remains trusted in link 1 for a denoted function: that the IR term
   `gen` builds is the declaration `p` holds (both are the same plain IR value
   in one process, `ToExpr` derived), and the encodings `enc`/`encs` as the
   value correspondence of the conformance vectors. For any other function,
   the hypothesis assumes that the transcription printer (Leanto/Transcribe.lean)
   and the evaluator (Leanto/IR/Eval.lean, EvalPrim.lean) agree, on one
   program, for one function, and only for runs that return.
2. **Plain IR = the IR the backend reads.** Not needed by the theorems: the
   trees are checked against the plain declarations directly, so whatever the
   passes did, a tree that checks means what the plain IR means. A function a
   pass changed is not covered: its tree, built from the changed IR, does not
   check against the plain one (`gen` names the pass, bucket `passes`).
   One pass is covered: a function lowering made the self tail call loop of
   its plain declaration (the loop exactly, `cursorize` aside) is checked
   against the loop, not the plain declaration. `gen` checks that the
   lowered declaration is `loopDecl` of the plain one
   (Leanto/IR/TailLoopCheck.lean: distinct parameters no binder shadows; no
   statement assigns a parameter; a parameter the loop leaves as it is has
   been read before each self call; one it assigns has a type `coerce`
   keeps; no path falls off the end of the loop's body), and checks every
   tree against `withLoops plain gs`, the plain program with those loops.
   `withLoops_evalCall` (Correctness/Passes/TailLoopRel.lean) proves that a
   call of that program that returns, returns the same in the plain one, so
   link 1 moves to it (`transcriptionFaithful_withLoops`,
   Correctness/EndToEnd/Loops.lean) and every backend's theorem applies
   unchanged, with `p := withLoops plain gs`. The proof is a backward
   simulation across the two programs (Correctness/Passes/Rel/: every
   function of the evaluator related on the same syntax, by induction on the
   depth, `evalCall_rel`; the loop's own lemma, `fnsOk_withLoops`). A
   function the check rejects stays in `passes`, with the reason. The
   passes, from Leanto/Lower/Expr.lean, Leanto/Lower.lean and `Cli.gen`:

   | pass | runs | whole-pass theorem |
   |---|---|---|
   | simplifications in lowering (`simpBool`, `inlineTemps`, `dropDead`, `simpKnownMatch`, `cseFieldLets`, `reuseListCons`), `inlineEnumEq`, `inlineSmallLib` | before the plain IR is taken: the transcription is of their output, so link 1 covers them per function | Simplify's rules one by one (Correctness/Passes/Simplify.lean), not the pass |
   | self tail call loop (`tailLoopBody`, Leanto/TailLoop.lean), `for` loops kept as loops, `cursorize` | lowering, not in the plain IR | the self tail call loop with no `cursorize`: `withLoops_evalCall` (Correctness/Passes/TailLoopRel.lean), for the program with the loops in place of the functions, when `loopDecl` accepts the function; `cursorize` and `for` loops: none (`tailLoop_sound`, Correctness/Passes/TailLoop.lean, is the forward direction, for the loop beside the original) |
   | `dropUnusedTypeParams`, `renameTyVars` | every language | none |
   | `eraseOptionBoxes` | Java, Go, Rust | none |
   | `dropUnitLets`, `dropEmptyMatches`, `tailLoops` | Rust | none (`tailLoops` as the tail call loop) |
   | `Own.run` | TypeScript, Ruby, Java, Go, Python | none |
   | `InPlace` | all but Rust | none |
   | the backend's own preparation (TS `uniqueLocals`, `eraseFixed`; Rust `uniqueLocals`, `normB`, `inlineProjections`, hoisting, `liveBlock`) | in the backend | none; Rust's "prepared" trees (checked against a prepared body) are not counted |

3. **IR = target.** `ts_call_rep` (Correctness/Target/TS/Check.lean) and
   `rust_eval_eq_ir` (Correctness/Target/Rust/Check.lean), with their premises
   from the check (`checked_of_tsE2eOk`, `valid_rsRP`).
4. **Runtime = Lean.** TypeScript's semantics evaluates a runtime call as the
   function Correctness/Runtime/TS*.lean transcribes from runtime.ts and
   proves; an unmodelled one is a fault, outside the theorem. A lambda has no value in
   it, except one written in place as the function of `rt.listMap`, `rt.listFoldl`,
   `rt.listFilter`, `rt.listFind`, `rt.listFilterMap`, `rt.optionMapT`, `rt.listAll`
   or `rt.listAny` (a `hof` node): the semantics runs the runtime's loop, quoted and transcribed in
   Sem.lean, with the arrow's body evaluated in the environment of the call (Hof.lean
   relates it to the IR's closure, which binds the parameters after the captured
   environment: the checker gives a lambda's parameters the kind `unbound` outside
   its body). Rust's semantics
   evaluates a primitive with `evalPrim`; `RustLink op`
   (Correctness/EndToEnd/RustPrims.lean) says that whenever `evalPrim` returns a
   value on the values the runtime's arguments denote, the runtime function
   (Correctness/Runtime/Rust*.lean's transcription of rt.rs, over `N`/`Z` with
   their invariants) returns a value denoting it. Linked, 110 (Leanto/EndToEnd/RustPrims.lean's
   `rustLinkedPrims`): `nat_add sub mul div mod eq lt le max min pow shl shr repr`,
   `int_add sub mul div mod eq lt le neg repr of_nat to_nat nat_abs`, `list_nil cons`, `bool_not and
   or`, tuples (`prod_mk fst snd`), `string_append eq push length`, `char_eq lt le to_nat of_nat`,
   `list_map foldl filter all any sum length append head head_d last reverse take dropn erase_idx
   range`, `option_none some get_d is_none map`, `except_ok error`, `array_push get_d extract`, and
   the unsigned `uint8/16/32/64` `add sub mul div mod eq lt le to_nat of_nat`. Where the runtime has
   no function (a Rust operator, a tuple, `Some`), the link is to a `-- model:` definition citing the
   Rust reference; a function that takes a closure (`map`, `fold`, `filter`, `all`, `any`,
   `option_map`) is linked for every host closure that *denotes* the IR closure (agrees with it
   wherever the IR's application returns), so the link says nothing if the IR's application of one
   closure to equal arguments could return two values. A length or a size the host bounds (`Vec`
   at `isize::MAX`, a `BigUint` at `2^(2^64)`) is a hypothesis of the link (`HostLen`, `Huge`); a
   runtime function that panics past a host limit (`pow`, `shl`, `List::range`) is linked as
   partial correctness (the values it returns). `list_sum` is linked for `Nat` and `Int` lists. The
   link is per primitive: a Rust
   semantics that calls the runtime functions in place of `evalPrim` (as
   TypeScript's does) is not written, so the step from "each primitive agrees"
   to "the program agrees" is the semantics' modelling, not a theorem.
   Go is the same: `GoLink op` (Correctness/EndToEnd/GoPrims.lean) over
   Correctness/Runtime/Go.lean's `GoNat`/`GoInt` and Correctness/Runtime/GoStd.lean
   (the slice, list and string functions, each quoted from runtime/go/rt/rt.go
   with its loop modelled by `goRange`/`goRangeRet` and proved equal to the
   Lean function), linked 244 (34 before the 2026-12-15 and 2026-12-16 rounds):
   the Nat, Int and `uintN` arithmetic, comparisons and bit operations, `list_map foldl foldr
   filter find partition all any zip zip_with merge_sort filter_map head last
   head_d reverse take dropn erase_idx range sum`, `array_push get_d set modify
   extract size foldl all any filter` (the whole array and the `[a, b)` range
   spellings), `option_map`, `except_ok error`, `nat_repr int_repr
   string_length string_push string_intercalate string_to_utf8`, the `char_*`
   comparisons and conversions, `nat_max min pow shl shr land lor xor`, the
   `sintN` arithmetic and comparisons and conversions (`to_sintM`, `to_int`,
   `to_nat`, `of_nat`, `of_int`), `string_singleton`, and the IEEE float operations (`add sub mul
   div neg abs sqrt floor ceil eq lt le is_nan is_inf to_bits of_bits` and the
   integer-to-float conversions). The closure helpers (`Denotes1`, `Denotes2`,
   `DenotesP`, ...) are Rust's (RustPrims.lean), the Go statements restate them
   with Go's own functions. Floats: a `float64` is a Lean `Float` (both IEEE 754
   binary64: a `-- model:` clause), the runtime's NaN-canonicalising wrappers
   (`floatCanon`) are proved to return the Lean value or a NaN when it is one
   (`FDen`), assuming the canonical NaN is a NaN. Not linked, so a function that
   reaches one is `runtime`: the hash and tree maps (`map_*`, `tmap_*`: a heap
   handle, not a value), `float_round pow min max of_nat of_int of_scientific
   to_string is_finite` and `float_to_int*`/`float_to_uint*` (the runtime's
   algorithm against Lean's opaque C one: nothing to prove it against), and the
   `sintN` shifts, `pow`, `abs`, `neg`, `not`, `and`, `or`, `xor` and `to_uint`.

## What stays trusted

The transcription hypothesis, for a function whose transcription is not a
denotation (labelled so, bucket `hypothesis`); for one that is, that the IR
term `gen --validate` states `FnOk` of is the plain declaration (one value, in
one process); the `-- model:` host clauses of the target
semantics and of the runtime proofs (Correctness/Runtime/HostTS.lean,
HostRust.lean, RustStd.lean, RustPrims.lean); the Rust semantics' model
(values immutable; a clone, borrow or move denotes its value; rustc's borrow
checker rejects a wrong move); the Go semantics' model (values immutable; a
function literal is the IR closure of its body, true of Go's shared captures
because `capturesOk` admits no captured variable the function assigns; the
`-- model:` clauses of Correctness/EndToEnd/GoPrims.lean); the printers (the text `gen` writes is the
tree's printed text: TypeScript keeps a tree only when its text equals the old
printer's, Rust only when it is the very text, Go always: its trees are the
only body path, and tests/go-ast parses every printed body back with
`go/parser`); the Rust runtime proofs are
of the `bigint` feature's code. TypeScript entry points wrap the body in
`try`/`catch` to rename a stack overflow (`rt.tooDeep`); the semantics does
not model it, and it changes nothing when the body returns. Argument checks on
entry pass on represented arguments.

## In `gen`

* Every `gen` prints one line: `leanto: <n> of <m> exported functions not
  proved end to end (<Language>): <k> <link>, ...`, bucketed by the first
  failing link: `transcription` (no `--validate`, or its proof failed),
  `passes`, `hypothesis` (every link holds, but the first only under the
  transcription hypothesis: the printed `f_ir` was not shown to be its IR's
  denotation), `target`, `runtime` (Rust, Go, Java, Ruby, Python: a primitive with no
  link).
* With `--validate`, a function proved end to end is labelled
  `leanto: proved end to end (TS)`, `(Rust)`, `(Go)`, `(Java)`, `(Ruby)` or `(Python)` in its
  doc comment; one proved only under the transcription hypothesis, `leanto: proved end to end
  under the transcription hypothesis (TS)` (or `(Rust)`, `(Go)`, `(Java)`, `(Ruby)`,
  `(Python)`); the others keep `leanto: translation proved (…)` or
  `leanto: translation tested only (…)`.
* `--require-proved` (opt-in; implies `--validate`) refuses, writing nothing,
  if any exported function is not proved end to end: one located error per
  function, with its first failing link.
* With `--validate`, a second line after the summary splits the functions not
  proved: `outside the provable subset` (by root cause) and `in the subset,
  not proved yet` (by first failing link); `--require-proved`'s errors say the
  same per function. The [provable subset](provable-subset.md) is a rule on
  the Lean source (`leanto list --subset <Module>`): a function in it that is
  not proved is a gap in leanto, one outside it uses something leanto does not
  promise to prove. It changes no label and no refusal.
* `LEANTO_E2E_LOG=<file>` appends each function's verdict;
  `bin/dev bash tests/e2e/coverage.sh [--lang rs,go] [<Module>]` counts them
  ("Measuring it fast", below).

## Measuring it fast

`tests/e2e/coverage.sh` used to prove every transcription of Fixtures in one
`leanto batch` per language (1 h 47 min on the maintainer's machine; the Go job
alone took 85 minutes here, `validate Fixtures` once 3 h 19 min on this 2-core
box), so nobody knew the current numbers. Where the time goes, profiled by
timing `Lean.Elab.process` around each chunk `Validate.verdictsOf` elaborates:

* **Almost all of it is `--validate`** (92% on Examples/; lowering 6%, the
  target checks and passes under 2%).
* Inside it, **the proof attempts of the functions that end "tested only"**:
  `Validate.tactics` tries up to seven tactics, each running to its heartbeat
  limit, and a function none of them proves is paid for in full every run.
  On Examples.Money 29 failing proofs took 78.9 s of 82.3 s; on Validators 112
  failed attempts 50 s of 67 s; the successful proofs 2%. On the whole of
  Fixtures (non-TypeScript lowering): 3,758 theorem elaborations took 11,753 s
  of 11,913 s (99%), the printed definitions 79 s, `denotedOf` 642 s (5%; on
  modules whose functions all prove quickly, such as Paxos, it is most of the
  rest: 16.5 of 22.7 s).
* Two modules are most of the rest: Fixtures.Cases (3,535 s) and
  Fixtures.Replay.All (3,280 s) of 7,914 s of cold jobs; Fuzz, GoHost, Trees
  and Batch14 follow at 50 to 140 s.
* TypeScript's lowering differs from the others' (`seqKinds`), so it is
  validated again, but a function nothing of whose transcription differs has
  the same key (below) and is read, not proved.

What changed:

* **A verdict cache** (Leanto/E2eCache.lean), consulted only by `gen
  --e2e-count <dir>`, which writes no generated code: `gen --validate` never
  reads it, so no label comes from it. Each exported function's link-1 verdict
  (proved, why not, denoted) is stored under the SHA-256 of what it depends
  on: the toolchain; the validator's own sources (Validate.lean, this file and
  every `Leanto` module they import, transitively: Transcribe.lean,
  Denote.lean, ...); the bytes of every imported library `.olean` (the `Leanto`
  runtime, the hint lemmas of Correctness/Validate/Hints.lean, ...: any module
  that is neither the toolchain's nor a `Fixtures`/`Examples` one); the user
  modules' theorems and instances, by statement (what `simp_all` may use); the
  module's type declarations; and, for the function and each function it calls
  (and its Lean mutual block), transitively, its printed transcription, its
  fold lemma, and a structural digest of the statement and body of each
  constant its Lean source uses in a user module. A miss proves the function
  with its callees (`Validate.verdictsOf`, unchanged, on that closure) and
  stores it. It over-invalidates: any change to the validator or a library
  module misses everything. Not tracked: a `macro` or `notation` declared in a
  user module; and a proof in the full run also sees the lemmas of unrelated
  functions proved before it, which the key does not name (checked below).
  `tests/e2e/cache.sh` checks that a changed callee misses (it and its caller,
  not an unrelated function), that a changed theorem, validator source or
  imported validator module (Denote.lean) misses, that a library `.olean` and
  the toolchain's version are in the key (`tests/e2e/CacheUnit.lean`), that
  nothing changed hits, that `--e2e-count` writes no code and that `gen
  --validate` does not touch the cache.
* **Modules in parallel**: Fixtures is measured as the modules `Fixtures.lean`
  imports and Examples/ as its files, one `leanto batch` each, `-j` at a time
  (default: the cores, and what `--mem` (5 GB per job) allows of the machine's
  memory; a job above it is killed and reported). A function several modules
  export counts once.
* **`--lang rs,go`** measures only those languages; `--raw FILE` writes every
  function's verdict (`lang module function verdict reason`); `--profile` prints
  where the jobs' time went; `--no-cache` proves everything, as before.
* **Reports**: Fixtures per language (proved with no hypothesis, under it,
  total, and the first failing link of the rest), and Examples/ per module,
  with the modules proved completely.

Measured 2026-12-16 on commit ff294e73 (main adda4c82 and this change), Fixtures:

| | proved, no hypothesis | under the hypothesis | proved end to end | first failing link of the rest |
|---|---|---|---|---|
| TypeScript | 218 | 122 | **340 of 984** (34.6%) | target 339, transcription 281, passes 24 |
| Rust | 197 | 179 | **376 of 961** (39.1%) | transcription 269, runtime 231, target 57, passes 28 |
| Go | 267 | 253 | **520 of 984** (52.8%) | transcription 292, runtime 132, passes 40 |
| Java | 229 | 211 | **440 of 984** (44.7%) | transcription 292, runtime 212, passes 40 |

Examples/ (each module's own exported functions; no hypothesis + under it, of the
module's functions), Go: Cart 2+0 of 2 (completely proved, with no hypothesis),
Consent 3+1 of 19, FeatureFlags 0 of 3, Money 4+3 of 14, ORSet 0 of 10, Paxos
0+4 of 12, Raft 0+5 of 18, RaftKit 8+4 of 17, Semver 0+1 of 6, Validators
1+10 of 24; 18+28 of 125. Only Cart is proved completely in Rust, Go and Java
(none in TypeScript, whose Cart has one function proved). `coverage.sh` prints
every language's table.

Times on this 2-core machine (2026-12-16): a first run with an empty cache,
72 modules, 2 at a time, about 3 hours of CPU (it was interrupted once by a
move of the machine and resumed from the cache); **a rerun with nothing
changed, 116 s**; Examples/ and six Fixtures modules, uncached 263 s, cached
22 s. The cached count was compared with the uncached one: those 16 modules'
1,382 verdicts (four languages) are identical, and so are the Examples modules
sharded against `Examples` as one module (420 of 420). The whole of Fixtures
was not run uncached (it takes hours), so the rest of its verdicts are not compared.

## Coverage (Fixtures, which imports Examples)

Measured 2026-12-15 by `bin/dev bash tests/e2e/coverage.sh` (Fixtures, which
imports Examples; 84 minutes with the denotation check, almost all of it
`--validate`).

Before this branch (main's measurement, all under the transcription hypothesis):

| | proved end to end | first failing link of the rest |
|---|---|---|
| TypeScript | **246 of 984** | transcription 439, target 279 (274 not taken by the tree translator, 5 trees rejected), passes 20 (12 lowering's loops, 6 InPlace, 1 Own, 1 dropUnusedTypeParams) |
| Rust | **347 of 961** (was 143 before the 2026-12-15 links) | transcription 416, runtime 160 (a primitive with no link: `float_*` 53 (`float_to_bits` 4, `float_mul` 3, `float_div` 3, ...), `sint8/16/32/64_*` 66 (`sint64_add` 3, `sint64_eq` 3, ...), `list_merge_sort` 3, `array_modify` 2, `array_size` 2, `list_zip_with` 2, `list_find` 2, `string_intercalate` 2, ...), target 20 (no tree), passes 18 (15 lowering's loops, 2 dropUnusedTypeParams, 1 tailLoops) |
| Go | **178 of 984** | transcription 439, runtime 342 (a primitive with no link: `list_foldl` 20, `nat_repr` 17, `list_map` 15, `string_length` 7, ...), passes 25 (14 lowering's loops, 8 InPlace, 2 dropUnusedTypeParams, 1 Own), target 0 |

With link 1 proved for denoted functions (this branch, before the merge with
Go and Rust's 2026-12-15 links):

| | proved end to end (no hypothesis) | under the transcription hypothesis | first failing link of the rest |
|---|---|---|---|
| TypeScript | **43 of 984** | 254 | transcription 439, target 228 (223 not taken by the tree translator, 5 trees rejected), passes 20 |
| Rust | **39 of 961** | 104 | transcription 416, runtime 364, target 20, passes 18 |

Go, after its links of 2026-12-15 and 2026-12-16 (this branch; the same command,
`bin/dev bash tests/e2e/coverage.sh` restricted to its Go job, 84 minutes):

| | proved end to end (no hypothesis) | under the transcription hypothesis | first failing link of the rest |
|---|---|---|---|
| Go, main before this round (362 of 984, 36.8%) | **44** | 318 | transcription 439, runtime 158, passes 25 |
| Go, now | **44** (4.5%) | **427** | transcription 439, runtime 49 (a primitive with no link: `float_of_scientific` 5, `float_to_int64` 3, `float_to_int32` 2, `float_pow` 2, `float_of_nat` 2, `sint8_and` 2 (the `sint8/16/32` shifts, `pow`, `abs`, `neg`, `not`, bit operations, `to_uint`), `i53_*` 2, `float_min`/`max`/`round`/`is_finite`/`to_uint*`/`of_int`/`to_string`, 1 each), passes 25 |

That is **471 of 984** (47.9%; measured 2026-12-16 on branch commit 7e213e4a, main 3f8dfe2d's tree plus the transcription work not yet merged): 178 before the 2026-12-15 round, 362 on main, 471 now.
The 109 functions this round freed are all in the hypothesis bucket: their types
(`Float`, `intN`, `Array`) are outside the denotation of link 1, so none of them
moved the no-hypothesis count. No hash or tree map primitive appears among the unlinked primitives of any
function in the `runtime` bucket (a map function is refused earlier, or its
other primitives are what is missing), so linking the maps would not change this
count; they are not linked (a map is a heap handle in the IR, not a value). Left at the runtime
link are float algorithms with no Lean statement to prove them against
(`of_scientific`, `round`, `pow`, `to_int*`, `to_uint*`, `of_nat`) and the
`sint8/16/32` shifts and bit operations.

Why the rest keep the hypothesis (the `hypothesis` bucket): a parameter or
result type the denotation does not cover (structures, inductives other than
List and Option, Float, fixed-width integers, Char: 214 TypeScript, 92 Rust),
a form, primitive or call outside it (35 TypeScript), and 5 TypeScript / 12
Rust whose kernel check reached the elaborator's maximum recursion depth.

TypeScript counts 23 more exported functions: the consuming entry points
`Own` adds (`stepConsume`), which are not in the plain IR, so not validated.
The transcription bucket is link 1's (`--validate`): printer refusals
(`declare` before the end of a block 41, `Map` types 30, `map_empty` 17, `USize`
16, ...), and 26 proofs the automation did not find. Go measured 2026-12-15
(its job alone, the same command; 2026-12-16 for the table above); Java, Ruby and Python
below (their sections).

## Java

Java follows Rust's shape (Leanto/Backend/JavaAst.lean, JavaCheck.lean;
Correctness/Target/Java/; Correctness/EndToEnd/Java.lean, JavaPrims.lean).

**Values mirror the IR's** inside generated code; nothing needed a
representation relation:

| IR | Java | |
|---|---|---|
| `Nat`, `Int` | `BigInteger` | one value each; `int_of_nat` is no code |
| `UInt8`..`UInt64`, `IntN`, `USize`, `Nat53`, `Int53` | `long` (the IR's residue) | arithmetic: Correctness/Runtime/Java.lean |
| `Float`, `Char`, `String`, `Bool` | `double`, `int` code point, `String`, `boolean` | |
| `List`, `Array` | an immutable `java.util.List` (`List.of`, `Rt.Frozen`) | |
| `Option`, `Except`, `Prod` | `Optional`, `Result.Ok`/`Err`, `Pair` (records) | |
| `HashMap`, `TreeMap` | `java.util.Map`, `leanto.rt.TreeMap` | not linked |
| structures, inductives | records; sealed interfaces of records, enums | |
| closures | lambdas (`Function`, `BiFunction`, `FnN`) | |

At the API boundary nothing changed: exported signatures, codecs and
tests/abi are as before (the generated Java is byte-identical to the
previous printer's for Fixtures and Fixtures.ApiJson), so there is no new
boundary conversion to prove.

**The tree.** Every function body is built as a `JFn` tree and printed from
it (`Ast.blockText`); a body the tree cannot carry stops `gen` with a
location and a reason. The tree keeps the IR's local and call names
(renaming is a map applied when printing) and Java's decorations: an unboxing
`cast`, `pre` (copies of captured locals into effectively final ones),
`ifNot` (`if (!c)` with its negation's template), how a `match` is spelled
(`switch` form, two-way `if`/`instanceof`), and a `continue` at a loop's end
that the printer leaves out. `chkFn` (JavaCheck.lean) compares the tree with
the IR declaration through those decorations.

**Coverage** (measured 2026-12-16, `gen Fixtures --to java --validate` with
`LEANTO_E2E_LOG`, 113 linked primitives): of 984 exported Fixtures functions,
**44 (4.5%) proved end to end with no hypothesis** and **309 (31.4%) under the
transcription hypothesis**, 353 (35.9%) in all (2026-12-15, with 44 linked
primitives: 44 and 180). The first failing link of the rest:

| link | functions | largest reasons |
|---|---|---|
| hypothesis | 309 | `f_ir` not shown to be its IR's denotation: a parameter type 175, a result type 59, a form, primitive or call 58, kernel recursion depth 17 |
| transcription | 439 | `declare` before the end of a block 41, `Map` types 30, no proof found 26, does not elaborate 24, not validated 23, `map_empty` 17, `USize` 16, `TreeMap` types 14 |
| runtime | 167 | unlinked primitive: `array_size` 5, `float_to_bits` 4, `list_merge_sort` 3, `float_mul` 3, `float_div` 3, `string_intercalate` 2, `sint64_div` 2, `sint64_mod` 2, `sint64_of_nat` 2, `sint8_add` 2 |
| passes | 25 | lowering's loops 14, InPlace 8, dropUnusedTypeParams 2, Own 1 |
| target | 0 | every Java tree `chkFn` sees checks |

**Statement** (`Correctness.EndToEnd.Java.java_end_to_end`): as Rust's, with
`evalCallJ`, `jvRP`, `jvE2eOk` and `JavaLink`. Link 3 is `java_eval_eq_ir`
(Correctness/Target/Java/Check.lean): a checked tree evaluates as the IR does,
value, fault and fuel alike. Link 4 (`javaLink_of_linked`), 298 primitives:
`nat_add sub mul div mod eq lt le`, `int_add sub mul div mod eq lt le`,
`int_of_nat to_nat nat_abs neg`, `nat_max min repr`, `int_repr`, `char_to_nat eq lt le`, `string_length`, `list_length`, `array_get_d` (the last two on lists of at most `Integer.MAX_VALUE` elements), `option_get_d`, `list_nil cons append foldl map reverse
is_empty`, `option_none some is_some is_none`, `bool_not and or`,
`string_append eq push`, `prod_mk fst snd`, `except_ok error`, `list_any all
filter sum head_d`, `char_of_nat`, `option_map`, `nat_shl shr pow`,
`array_push foldl extract`, `uint8/16/32/64_add sub mul div mod eq lt le to_nat
of_nat and or xor shl shr not` (64, at every width the IR evaluates;
Correctness/EndToEnd/JavaUInt.lean, JavaUIntCmp.lean, JavaUIntDiv.lean,
JavaUBits.lean; a literal shift count `k` is printed as the number `k % w`) and `sint8/16/32/64_add sub mul div
mod eq lt le to_int to_nat of_nat of_int to_sint8 to_sint16 to_sint32 to_sint64`
(64; JavaSInt.lean, JavaSIntW.lean, JavaSIntConv.lean: the `long` result, sign-extended
by `Rt.sintSignExtend`, keeps the `bmod 2^w` Lean's `IntN` computes); `float_add sub mul div neg floor ceil abs sqrt eq lt le is_nan is_inf is_finite to_bits of_bits
from_uint8..64 from_int8..64` (JavaFloat.lean: as Go's, a result up to a NaN's identity, under
the hypothesis that `Float.ofBits 0x7ff8000000000000` is a NaN, and for `neg` that `-x` keeps a
NaN a NaN); `enum_eq bool_eq array_get list_get_bang panic_unless string_to_list string_of_list
string_to_utf8 char_val array_empty sint8..64_neg` (JavaMisc.lean), `index_zero add lt list_done
list_at array_erase_idx_bang n53_to_nat` (JavaIndex.lean; `index_add` for a sum within `int`) and
`string_lt` (JavaString.lean: `Rt.stringLt`'s code point walk is Lean's lexicographic order); `n53_add sub min max eq lt le lit of_nat to_i53`, `i53_add sub min max eq lt le lit of_int
of_nat to_n53 to_int neg` (JavaBounded.lean: the `long` templates on values within `2^53 - 1`,
which a literal always is, since the IR clamps it before it becomes `n53_lit`); `panic
list_replicate array_to_list list_zip_idx` (JavaMore.lean); `float_to_int8..64` (JavaFloatInt.lean: Lean's
`Float.toIntN` is `Float.Model`'s clamp of `UnpackedFloat.roundToInt`, proved to be truncation;
Java's `>=`, `<` and `(long)` are modelled on the same IEEE decoding); `float_of_scientific` (JavaFloatSci.lean: Lean's
`Float.ofScientific` and `Rt.floatOfScientific` take the same two paths; `pow10_exact` checks
Lean's table of `10^0..10^22` by `decide`, the doubles `Math.pow(10, k)` returns exactly); `array_size`, `list_head last take dropn erase_idx range zip`,
`array_set`, `nat_land lor xor`, `string_singleton intercalate`
(JavaLists.lean); `list_find zip_with foldr partition filter_map`,
`array_modify` (JavaClosures.lean); `array_any all filter` (JavaArrays.lean);
`list_merge_sort` (JavaSort.lean: `Rt.mergeSort` run in the evaluator's monad
is `mergeSortM`, the same comparator calls in the same order, for lists of
fewer than `Integer.MAX_VALUE` elements, since `xs.size() + 1` is an `int`).
A primitive the code spells two ways states both: `nat_shl`,
`nat_shr`, `nat_pow` (a literal count below 2^31 inline, else `Rt` through
`smallCount`, whose `OutOfMemoryError` is a `none` result), `array_foldl` and
`array_extract`, `array_any`, `array_all`, `array_filter` (the whole array, or
`Rt.arrayFoldl`/`Rt.extract`/`Rt.arrayAny`/... between clamped bounds). `foldl`, `map` and `filter` are stated as the same run of
the evaluator's monad as `evalPrim`'s; `Rt.any` and `Rt.all` stop at the
first decisive element, so their links say that when the evaluator's run
returns, Rt's returns the same value after a prefix of the same closure
calls. A `UIntN` value is the `long` of its number (the bit pattern for
`UInt64`); a link says the template (`+ - *` then `& mask` below 64 bits,
`Long.compareUnsigned` at 64, `Rt.uintDiv`/`uint64Div`/..., `Rt.uint64ToNat`)
returns the `long` of the evaluator's result.

**Tests.** `tests/java-ast/ParseBack.java` (java lane): javac's own parser
reads every printed body and its fully parenthesised form
(`Ast.canonText`); with parentheses dropped the two syntax trees must be the
same (1562 Fixtures bodies). `leanto-ir-eval --java-ast` (java lane) runs
the conformance vectors with every checked Java tree evaluated by the Java
semantics: all agree with Lean (1504 functions as trees).

**Trusted, Java.** The Java semantics' model (Sem.lean: values immutable,
operands left to right, a cast or a copy denotes its value); each primitive's
template spells the operation its link names, and its arguments are
evaluated in the IR's order; a fact the builder knows (`known`, an
`AlreadyChecked` literal) is printed as that literal; the names (the map is
injective); the entry checks of an exported function (`f` calling
`f.unchecked`, whose tree is `f`'s) pass on encoded arguments; the
`StackOverflowError` catch of an entry point changes nothing when the body
returns. A size the host bounds is a hypothesis of the link, as Rust's
`HostLen`: `list_length` and `array_get_d` read `List.size()`, an `int`, and
are linked for lists of at most `Integer.MAX_VALUE` (2^31 - 1) elements
(`JHostLen`, Correctness/EndToEnd/JavaPrims.lean); the theorem says nothing
about a longer list. The `long` operators the fixed-width templates use are
`-- model:` definitions citing the JLS (`+ - *` wrap modulo 2^64, `& mask`
keeps the low bits, `Long.compareUnsigned` compares the unsigned values). `nat_shr`'s link assumes its operand is below `2^Integer.MAX_VALUE`
(`JHostBits`), the range `BigInteger`'s javadoc says it supports: `Rt.shiftRight`
returns 0 for a count past `Integer.MAX_VALUE`, which is Lean's answer only there.

## Ruby

Ruby takes TypeScript's design for values and Java's shape for the proof
(Leanto/Backend/RubyAst.lean, RubyCheck.lean; Correctness/Target/Ruby/;
Correctness/EndToEnd/Ruby.lean, RubyPrims.lean).

**Values mirror the IR's**, with one host form per kind, nested values included:

| IR | Ruby | |
|---|---|---|
| `Nat`, `Int`, `UInt8`..`UInt64`, `IntN` | `Integer` (the IR's residue for a fixed width) | |
| `Float`, `String`, `Char`, `Bool`, `Unit` | `Float`, `String`, one-character `String`, `true`/`false`, `nil` | |
| `List` | a chain of `Rt::Cons` cells (`head`/`tail` readers, never written after construction) ending in `nil` | `==`, `hash`, `inspect` walk it without recursion |
| `Array` | `Array` | |
| `Option` | `Rt::NONE` or `Rt::Some` | |
| `Except`, `Prod` | `Rt::Ok`/`Rt::Err`, a frozen two-element `Array` | |
| structures, inductives | `Data` classes | |
| closures | lambdas | |

Idiomatic forms appear only at the API boundary: exported signatures, codecs and
tests/abi are unchanged, and the wrapper converts (`list_in`/`list_out` between an
`Array` and a chain, `opt_in`/`opt_out` and `boxed_in`/`boxed_out` between `nil` and the
tagged option), each pair proved to round-trip (Correctness/Runtime/RubyBoundary.lean).

**Bindings, proved.** The IR converts a value where it binds it at a type (a parameter,
a `let`, a `var`, a `return`: `Eval.coerce` turns a list into an array and back, and wraps
a `Nat` at a fixed width); Ruby binds it as it is, or converts it where the tree says
(`Rt.as_list`, `Rt.as_array`, quoted in Sem.lean). `RubyCheck.bindsOk` accepts a tree only
where the two agree: a binding converts by its type's function, or binds a value
*stable* at its type (`coerce t v = v`: `stableR`, over the locals `Γ` every value of which
is stable). Check.lean proves the Ruby run equal to the IR's for a tree `chkFn` and `bindsOk`
accept (`ruby_eval_eq_ir`), with Bind.lean (`stableR_sound`, `seqR_sound`: what the check
accepts is stable, or a sequence) and Inv.lean (the IR keeps `Γ` stable). No conversion is
trusted. The builder converts where the kinds it knows say and then keeps a conversion at
a binding exactly where `bindsOk` needs one (`fixBinds`).

Not proved, so such a function is **not counted** (`target`: "a binding the check cannot
prove the IR's"): a value bound at an `Array` type that the check cannot prove stable or a
sequence (`Rt.as_array(nil)` is `[]`, but `nil` is also `()`, at which the IR's `coerce`
does nothing); a fixed-width binding of a value not known to be of a fixed width; a record
field the builder converts (the IR does not convert a constructor's fields); a lambda with
a parameter of an `Array` or fixed-width type.

**Lambdas.** A lambda value is represented by the IR closure of its erased body, which a
primitive taking a function applies with `applyValD`. `ruby_lambda_eq_ir` proves, for every
lambda the check accepts, that a call of it as Ruby runs it (`runLamR`: arity, parameters
bound as they are, its `x = Rt.as_list(x)` lines, its body) is that application.

**Trusted** (the model, Sem.lean's header): a Ruby value is the IR value it mirrors; a
primitive is the IR's, its spelling tied to its runtime proof per primitive (link 4; the
`xs.nil?` form of `list_is_empty` only where the check proves `xs` not an `Array`); control
flow, scoping and calls are Ruby's as written out there; returns and closures as `trustOk`
checks them (`retsOk`: an implicit return only at the end of a body; `capturesOk`: no
lambda reads a local the function assigns); the printer (tests/rb-ast parses every printed
body back with Prism and compares it with its tree).

**Statement** (`Correctness.EndToEnd.Ruby.ruby_end_to_end`): as Java's, with `evalCallR`
(the arguments at their parameters' types, as the wrapper passes them), `rbRP`, `rbE2eOk`
and `RubyLink`. Axioms: `propext`, `Classical.choice`, `Quot.sound`. Link 4
(`rubyLink_of_linked`), 179 primitives: `nat_add sub mul div mod eq lt le max min repr`,
`int_add sub mul div mod eq lt le of_nat to_nat nat_abs neg repr`, `bool_not and or`,
`string_append eq length lt to_list of_list intercalate to_utf8`, `char_to_nat eq le
of_nat val`, `prod_mk fst snd`, `except_ok error`, `option_none some is_some is_none get_d
map`, `list_nil cons length is_empty reverse append foldl map all any filter filter_map
head_d take dropn last erase_idx range at done get_bang find merge_sort`, `array_get_d to_list
extract size get set push foldl all empty modify erase_idx_bang`, `bool_eq`, `nat_shr`, `index_zero add`, `panic_unless`, `enum_eq`, `n53_to_nat`,
`sint64_add sub mul div mod lt le neg of_nat to_sint8/16/32`, `sint8/16/32_to_sint64`,
`sint<w>_eq`, and at every width `uint<w>_add sub mul div mod and or xor shl shr not eq lt
le to_nat of_nat` (Correctness/EndToEnd/RubyPrims.lean's header names the files). Fixed
widths are stated for operands in range; `enum_eq` for constructors whose Ruby Symbols
differ (`localId` injective, as the lowering's `checkDistinct` ensures).

Maps: the runtime's `PMap` is proved persistent (Correctness/Runtime/RubyPMap.lean: every
version keeps reading as its map, up to lookups, across `own`, `insert!`, `update!`), and
`map_insert`, `map_erase`, `map_union`, `map_get_d`, `map_get`, `map_contains` are
specified over it, and proved against the IR's `Std.HashMap.Raw` (Correctness/EndToEnd/RubyMaps.lean,
`MRep`) under two hypotheses the theorem does not discharge: the evaluator's map is `WF`, and its
keys are of one kind (`mapKeyIn` converts nothing). So they are **not in the link table**, and a
function using a map is not counted, until both are proved of the evaluator. Iteration (`map_keys`, `set_filter`, ...) is
not linked: Ruby's order is not `Raw`'s (findings, 2026-12-16).

## Python

Python follows TypeScript's shape: generated code mirrors the IR, and the
semantics of the tree runs IR values (Leanto/Backend/PyAst.lean,
PyCheck.lean; Correctness/Target/Py/; Correctness/EndToEnd/Python.lean,
PyPrims.lean; Correctness/Runtime/PyCons.lean).

**Values mirror the IR's** inside generated code: a `List` is a chain of the
runtime's immutable `Cons` cells ending in `NIL`, an `Array` a tuple, an
`Option` `rt.Some(v)` or `None` at every type (nested options included).
Host code keeps tuples and `T | None`; an exported function converts at the
boundary (`convFn`: `rt.list_of`, `tuple_of`, `list_of_map`, `tuple_of_map`
and the option forms), and Correctness/Runtime/PyCons.lean proves those
conversions inverse to each other. tests/abi is unchanged.

**The tree and its checker.** Every body is built as a `PFn` tree and printed
from it; tests/py-ast parses each printed body back with Python's `ast`.
`chkFn` (PyCheck.lean) checks a tree against the function's *plain* IR, with
kinds: a local of a `List` type holds a list (`KV .lst v`: `v` is an IR
list), of an `Array` type an array; a match's `tail` binder on a list is a
list. Without the kinds the theorem is false: a `.rec_ _ "cons"` value whose
tail is an array is converted by the IR when bound at a `List` parameter and
not by Python. Calls are checked against the set of functions whose trees
check (`pyOkSet`, the largest such set closed under calls, as `tsOkSet`), so a
call's result has its type's kind. `capturesOk` refuses a closure that
captures a variable the function assigns (Python's closures read a variable
when they run, the IR's copy it when made).

**Conversions at a binding.** Where the IR converts a list to an array or
back at a binding (`Eval.coerce`: a `let`, a `var`, an argument, a field, a
`return`), the tree has a `coerce` node, printed `rt.list_of(x)` or
`tuple(x)` when the printer knows `x`'s kind, else `rt.as_list(x)` or
`rt.as_array(x)`. `pyCoerceLink` (PyPrims.lean) proves each spelling computes
`Eval.coerce` on a tuple and on a chain alike, so no proof rests on the
printer's knowledge of a kind; `py_end_to_end` concludes it. A primitive the
printer spells by the kind of an argument (`len(x)` or `rt.cons_length(x)`, a
tuple slice or `rt.cons_…`, a bare array or `rt.as_array(x)`) records that kind
in the tree (`PExpr.prim`'s `ak`), and `chkE` requires the argument to have it,
so a checked tree never holds a spelling for the wrong kind.

**Statement** (`Correctness.EndToEnd.Py.py_end_to_end`): for `f` that
`pyE2eOk` accepts, with every tree of the set checked (`pyOkSetValid`), on
arguments whose every `List`/`Array` parameter gets a list or an array,
converted at their types as the wrapper does: the Python call means what
`evalCall` on the plain IR means, value, fault and fuel alike
(`py_eval_eq_ir_conv`), so its value is the Lean function's (link 1); every
function a call reaches has its checked tree; every primitive evaluated has
its link (`PyLink`); and the conversions' spellings compute `Eval.coerce`
(`PyCoerceSpelled`). `py_end_to_end_den` drops the transcription hypothesis
for a denoted function and discharges the premise on sequences from the
encoding (`encs_seq`). Both depend on `propext`, `Classical.choice` and
`Quot.sound` only. Link 4, 51 primitives: `nat_add sub mul div mod max min pow
eq lt le`, `int_add sub mul div mod eq lt le neg of_nat to_nat nat_abs`,
`bool_not and or`, `string_append eq`, `char_eq`, `prod_mk fst snd`,
`list_nil cons length is_empty` (lists as chains, arrays as tuples), `option_none some is_some is_none get_d` (`None`, `rt.Some(v)`), `list_foldl`
and `list_map` over a lambda (the same run of the evaluator's monad, as Java's),
`bool_eq`, `char_lt le to_nat`, `option_map`, `list_range`, `string_to_list`, `string_of_list`.

**Coverage**: to be measured (the run was lost to a host move;
`bin/dev bash tests/e2e/coverage.sh --lang py`). On
Fixtures.Validate, 5 of 6 exported functions are proved end to end
(tests/validate/run.sh; the sixth is refused by the printer, as in every language).

## Link 1 without the hypothesis: what the denotation covers (2026-12-16)

`Leanto/Denote.lean` covers `Nat`, `Int`, `Bool`, `String`, `Unit`, `List`,
`Option`, pairs, the program's structures and inductives without parameters
(a universe generated by `gen --validate`, its facts `UnivOk` checked by the
kernel; nested and mutual types left out), and `UInt8`..`UInt64`,
`Int8`..`Int64` (Correctness/Transcription/Fixed.lean). Statically, 244 of 961
(25.4%) exported Fixtures functions are inside it (57 before user types, 129
with them); an upper bound, as the transcription and the kernel step are
not checked by that count.

Since then (2026-12-16, second batch) it covers `Array` (`push`, `set!`,
`getD`, `size`, `extract`, `toList`, `xs[i]!`), a lowered loop's cursor
(`index_*`, `list_done`, `list_at`, and its test printed as `i < k`,
`xs.size ≤ i`), the primitives that take a lambda (`List.map` on a List or
an Array, `Option.map`, `List.filter`/`all`/`any`/`foldl`, `Array.foldl`/
`all`/`any`/`modify`: the lambda's body denoted in the context
`Γ ++ params`, as the evaluator applies a closure), `Float` and `Char`
(values and the primitives whose evaluator arm is one Lean function).
Statically 347 of 961 (36.1%). On a 17-module subset (222 exported
functions) the functions really proved with no hypothesis went 41 → 102
(fixed width) → 107 (lambdas) → 113 (cursor tests, Float, Char).

Third batch (2026-12-16): maps are values in the evaluator now
(`Val.map` holds a `Std.HashMap.Raw Key Val`), and the denotation covers
`Std.HashMap` and `Std.HashSet` keyed by `Nat`, `Int`, `String`, `Bool`,
`Char`, the fixed widths and pairs of them, with any covered value type:
`empty`, `insert`, `erase`, `get?`, `getD`, `contains`, `size`, `isEmpty`. A
Lean map is encoded as itself relabelled bucket by bucket (keys by
`KTy.toKey`, values by their encoding, the layout kept), so iteration order
is the same by construction; each operation commutes with the encoding
(Correctness/Transcription/MapRelabel.lean, MapKeys.lean, Maps.lean). Also
`max`, `min`, `Nat.repr`, `Int.neg`, `String.length`, `List.range`/
`reverse`/`append` on a List, and `Option.some`/`getD`/`isSome`/`isNone`
(Misc.lean). Statically 431 of 961 (44.8%; 371 with maps alone). Measured on
Examples (10 modules, 138 exported functions), proved with no hypothesis:
24 → 36 (Raft 0 → 4, RaftKit 8 → 15, Money 5 → 6, Cart 2, Consent 3,
Validators 6; ORSet, Paxos, Semver, FeatureFlags 0).

Not covered, and why:
- Maps keyed by a user type (ORSet's `String × Tag`): the evaluator reads a
  structure key through the program's layouts (`Val.toKeyL`), which the
  universe does not relate to its types yet. `TreeMap`, and the map
  primitives that take a lambda or iterate (`fold`, `filter`, `toList`,
  `union`): not yet.
- `Examples.Raft.Node.init`: its `log : Array Entry := #[]` is lowered to
  `list_nil` and the evaluator's `construct` does not coerce fields, so the
  value holds a List where the Lean value has an Array; the encodings differ
  and the function stays under the hypothesis until lowering or `construct`
  changes.
- Function values other than a lambda passed straight to a primitive, and
  type parameters: by the denotation's design (a value is encoded as the IR
  value it is, and an IR closure carries IR code; the types are closed).
  `Fixtures/ValidateHyp.lean` (`pick`, `twiceLocal`) is the test of the
  label these keep: `tests/validate/hypothesis.sh`.

## Where link 1 stops (bucketed 2026-12-15)

Of the exported Fixtures functions in the plain IR (961), by the first
reason link 1 fails. Two measurements, because the printer moved during
the day:

* `leanto validate --verbose Fixtures`, the whole run (86 minutes), with the
  printer as of the merge of 02ea702e plus the `declare`, type-parameter,
  `panic`, map and `@`-instance changes: **545 of 961 (56.7%)** have
  `f = f_ir` proved. Of the other 416: 366 not transcribed, 26 transcribed
  and elaborated but not proved by the automation, 24 transcribed but the
  printed definition does not elaborate.
* `leanto dump-ir --lean Fixtures` at 2dea99a5 (after the loop helpers,
  their fold lemmas and `tmap`): **801 of 961 (83.4%)** transcribed; the 160
  not transcribed, by the root refusal (a function refused for a callee is
  counted under the callee's reason):

| functions | reason |
|---|---|
| 26 | mutual recursion: the printer emits no `mutual` block yet (Fixtures.Trees, Fixtures.TreeRec) |
| 18 | `USize`: lowered as `uint 64`, which the printer cannot tell from `UInt64` |
| 14 | `var` before the end of a block: a `while` loop's state (e.g. Examples.Raft.mergeEntries) |
| 13 | a private declaration (its name is not printable) |
| 10 | erased arguments: the Lean function has explicit arguments the IR drops (proofs, `Inhabited`) |
| 9 | `set_of_list` (a `HashSet`) |
| 8 | a constructor with an erased proof field (`PosNat.mk`) |
| 6 + 2 | `declare` not followed by the branch that assigns it |
| 5 + 3 | `n53_lit` / `i53_lit` (Nat53/Int53 literals) |
| 5 | a type that is not a Lean structure or inductive |
| 5 | `string_utf8_size` |
| 4 | `set_filter`; 4 `option_some_boxed`; 4 a lowering helper other than a loop's |
| 4 | a `match` arm form not transcribed |
| 18 | other primitives with no Lean function in Lower/Prims.lean, 1 or 2 each (`string_contains`, `option_get_d_boxed`, `map_keys`, `list_elem`, ...) and type arity mismatches |

The 26 transcribed functions the automation does not prove, by the shape of
the goal left: string↔`List Char` conversions (`toList` against
`toListImpl`, `String.mk`, 6), fixed-width and `Char` operations against
their `_ir` (`toUpper_ir`, `Int64.ofNat`, 4), instance methods against the
printed instance (`instBEq…beq`, `instOrd…ord_ir`, 3), folds whose step is a
`match` (3), `splitOn` and other library lemmas the rungs do not have (4),
case splits left open on a recursive helper (4), and 2 type mismatches
(`Vector`, `Array UInt8`). The 24 that do not elaborate are
polymorphic positions (`Prod.mk`, `Option.getD`) given a `List` where the
function wants an `Array`, `HashSet` against `HashMap _ Unit`, `Vector`/`Fin`,
and an instance's field read as `beq_ir`.
