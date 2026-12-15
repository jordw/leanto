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

**With no hypothesis.** For a function whose transcription is a denotation
(link 1 below), `ts_end_to_end_den` and `rust_end_to_end_den` (same files)
state the same with `hT` replaced by `hG : GOk p G` and `hf : G f = some sem`,
for `fn : Ts sem.ps → sem.r.T`, the arguments encoded by `encs sem.ps` and the
result by `enc sem.r` (Correctness/Transcription/Basic.lean). `transcription_faithful`
(Correctness/EndToEnd/Transcription.lean) is what discharges it.

Both theorems print `propext, Classical.choice, Quot.sound` under
`#print axioms` (checked by `#guard_msgs` in the files). Neither needs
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
   their invariants) returns a value denoting it. Linked, 21:
   `nat_add sub mul div mod eq lt le`, `int_add sub mul div mod eq lt le`,
   `list_nil cons`, `bool_not and or`. The link is per primitive: a Rust
   semantics that calls the runtime functions in place of `evalPrim` (as
   TypeScript's does) is not written, so the step from "each primitive agrees"
   to "the program agrees" is the semantics' modelling, not a theorem.

## What stays trusted

The transcription hypothesis, for a function whose transcription is not a
denotation (labelled so, bucket `hypothesis`); for one that is, that the IR
term `gen --validate` states `FnOk` of is the plain declaration (one value, in
one process); the `-- model:` host clauses of the target
semantics and of the runtime proofs (Correctness/Runtime/HostTS.lean,
HostRust.lean, RustStd.lean, RustPrims.lean); the Rust semantics' model
(values immutable; a clone, borrow or move denotes its value; rustc's borrow
checker rejects a wrong move); the printers (the text `gen` writes is the
tree's printed text: TypeScript keeps a tree only when its text equals the old
printer's, Rust only when it is the very text); the Rust runtime proofs are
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
  denotation), `target`, `runtime` (Rust: a primitive with no link), `backend`
  (Python, Ruby, Go, Java: no backend proof yet).
* With `--validate`, a function proved end to end is labelled
  `leanto: proved end to end (TS)` or `(Rust)` in its doc comment; one proved
  only under the transcription hypothesis, `leanto: proved end to end under the
  transcription hypothesis (TS)` (or `(Rust)`); the others keep `leanto: translation proved (…)` or `leanto: translation tested only (…)`.
* `--require-proved` (opt-in; implies `--validate`) refuses, writing nothing,
  if any exported function is not proved end to end: one located error per
  function, with its first failing link. In Python, Ruby, Go and Java it
  refuses every function (`backend: no proof of the <Language> backend yet`).
* `LEANTO_E2E_LOG=<file>` appends each function's verdict;
  `bin/dev bash tests/e2e/coverage.sh [<Module>]` counts them.

## Coverage (Fixtures, which imports Examples)

Measured 2026-12-15 by `bin/dev bash tests/e2e/coverage.sh` (Fixtures, which
imports Examples; 84 minutes, almost all of it `--validate`), after link 1 was
proved for denoted functions:

| | proved end to end (no hypothesis) | under the transcription hypothesis | first failing link of the rest |
|---|---|---|---|
| TypeScript | **43 of 984** | 254 | transcription 439, target 228 (223 not taken by the tree translator, 5 trees rejected), passes 20 |
| Rust | **39 of 961** | 104 | transcription 416, runtime 364 (`prod_mk` 37, `list_foldl` 24, `string_append` 17, `list_map` 13, ...), target 20, passes 18 |

Before, the 297 TypeScript and 143 Rust functions in the first two columns
were all labelled proved end to end, each under the hypothesis (an earlier
measurement on 2026-12-15 gave 246 for TypeScript; the tree translator took
more since). Why the rest of them keep it (the `hypothesis` bucket):
a parameter or result type the denotation does not cover (structures,
inductives other than List and Option, Float, fixed-width integers, Char:
214 TypeScript, 92 Rust), a form, primitive or call outside it (35
TypeScript), and 5 TypeScript / 12 Rust whose kernel check reached the
elaborator's maximum recursion depth (`G` is a chain of one definition per
function; not fixed).

TypeScript counts 23 more exported functions: the consuming entry points
`Own` adds (`stepConsume`), which are not in the plain IR, so not validated.
The transcription bucket is link 1's (`--validate`): printer refusals
(`declare` before the end of a block 41, `Map` types 30, `map_empty` 17, `USize`
16, ...), and 26 proofs the automation did not find. Python, Ruby, Go and Java:
0 (no backend proof).
