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
  calls whose trees (the ones the backend printed from: verdict `tree`, text
  equal to the old printer's) `chkFn` accepts against their *plain*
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
   check against the plain one (`gen` names the pass, bucket `passes`). The
   passes, from Leanto/Lower/Expr.lean, Leanto/Lower.lean and `Cli.gen`:

   | pass | runs | whole-pass theorem |
   |---|---|---|
   | simplifications in lowering (`simpBool`, `inlineTemps`, `dropDead`, `simpKnownMatch`, `cseFieldLets`, `reuseListCons`), `inlineEnumEq`, `inlineSmallLib` | before the plain IR is taken: the transcription is of their output, so link 1 covers them per function | Simplify's rules one by one (Correctness/Passes/Simplify.lean), not the pass |
   | self tail call loop (`tailLoopBody`, Leanto/TailLoop.lean), `for` loops kept as loops, `cursorize` | lowering, not in the plain IR | `tailLoop_sound`/`tailLoop_evalCall` (Correctness/Passes/TailLoop.lean) for the rewritten function beside the original; not the program with the function replaced, nor `cursorize`: not usable |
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
   proves; an unmodelled one is a fault, outside the theorem. Rust's semantics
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
   Correctness/Runtime/Go.lean's `GoNat`/`GoInt`, linked 34: Rust's 21 and
   `option_some none is_some is_none get_d`, `prod_mk fst snd`,
   `list_length is_empty append`, `string_append eq`.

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
  denotation), `target`, `runtime` (Rust, Go: a primitive with no link),
  `backend` (Python, Ruby, Java: no backend proof yet).
* With `--validate`, a function proved end to end is labelled
  `leanto: proved end to end (TS)`, `(Rust)` or `(Go)` in its doc comment; one
  proved only under the transcription hypothesis, `leanto: proved end to end
  under the transcription hypothesis (TS)` (or `(Rust)`, `(Go)`); the others
  keep `leanto: translation proved (…)` or `leanto: translation tested only (…)`.
* `--require-proved` (opt-in; implies `--validate`) refuses, writing nothing,
  if any exported function is not proved end to end: one located error per
  function, with its first failing link. In Python, Ruby and Java it
  refuses every function (`backend: no proof of the <Language> backend yet`).
* `LEANTO_E2E_LOG=<file>` appends each function's verdict;
  `bin/dev bash tests/e2e/coverage.sh [<Module>]` counts them.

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
(its job alone, the same command). Python, Ruby and Java: 0 (no backend proof).

### Where link 1 stops (bucketed 2026-12-15)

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
