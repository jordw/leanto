# proofs-0.8: prove as much of the runtimes and generated code as we can

Status: research/spike (2026-12-10), not a spec. Spike files:
`docs/spikes/proofs-0.8/{Stage0FuelEval,Stage1Translation,ModelRuntime}.lean`,
`docs/spikes/proofs-0.8/KaniNat53.rs`. Nothing in `Leanto/`, `runtime/`,
`tests/`, `Specs/` or generated code was changed (verified: `git status`
shows only this file and `docs/spikes/proofs-0.8/`).
Machine: 2 cores, 3.8 GiB (aarch64), Lean v4.36.0. Every number below was
measured here unless labelled *(guess)* or *(brief)*.

## Verdict in one paragraph

The reviewer's plan is mostly right, with three corrections from evidence:
(1) Stage 0 works but **not** by the obvious "thread fuel through `mapM`"
rewrite — it works by bundling the interpreter at each fuel level
(spike A, 307 lines, no `partial`); (2) `leanto dump-ir` does **not** print
pre-pass IR (it prints post-`Machine` IR, §B.0), so Stage 1 needs a new
internal dump before it can start at all; (3) Rust code-level proving is
the *hardest* runtime, not the easiest: `rt.rs` is 4,858 lines, 232 `pub fn`,
25 lines mentioning `unsafe` concentrated in raw-pointer type-erasure
machinery that neither Aeneas nor Kani will handle; the *model-based*
route (spike C) proved TS `intDiv`/`intMod`/`natSub`/`UInt64` wrap against
Lean in ~190 lines. Recommendation for 0.8: Stage 0 → Stage 1 (typed
transcription, pre-Machine) → per-pass partial correctness for
Simplify/Unrecurse → model-based runtime proofs for the five non-Rust
runtimes' arithmetic cores. Rust: prove the safe arithmetic islands
(Nat53 etc.) with Kani *in CI on a glibc≥2.39 image* — unverified here (§C.2).

---

## A. Stage 0 spike — fuel as an argument (`Stage0FuelEval.lean`, 307 lines)

**What exists.** `Leanto/IR/Eval.lean` (252 lines) is 7 `partial def`s in a
mutual block over `EvalM = ReaderT Program (StateT EvalState (Except Fault))`
(`Value.lean:158`); fuel is `EvalState.fuel`, spent by `tick`
(`Value.lean:181`). `EvalPrim.lean` (1,137 lines) takes the higher-order
callback as a parameter: `evalPrimArms (apply : Val → List Val → EvalM Val)`
(line 423). `Value.lean` itself has 3 more `partial`s (`Key.hash`,
`Key.toVal`, `Val.toKeyL`) — 17 `partial def`s across the three files
(measured `grep -c "partial def"` = 17).

**Spike design.** A standalone mini-IR (let/var/declare/assign/if/match/
loop/return/continue, closures, `call`, `apply`, 12 prims incl. higher-order
`listMap`/`listFoldl` and `floatAdd`) with a *bundled* interpreter

```lean
structure Interp where
  expr    : Env → Expr → Option Val
  block   : Env → List Stmt → Option Flow
  stmt    : Env → Stmt → Option Flow
  call    : String → List Val → Option Val
  applyFn : Val → List Val → Option Val
  prog    : Prog

def interp (prog : Prog) : Nat → Interp   -- structural recursion on fuel only
  | 0     => { ... fun _ _ => none ... }
  | n + 1 => let prev := interp prog n
             { expr := exprStep prev, block := blockStep prev, ... }
```

At level `n+1` every recursive evaluation goes through level `n` (`prev`).
List traversals (args, assign targets, map/fold elements) are ordinary
structural recursion on the list taking `prev`'s functions as parameters.
A loop iteration re-enters via `prev.stmt env (.loop body)`, spending one
level per iteration — the analogue of `tick` per iteration. No `partial`,
no `termination_by` anywhere.

**Evidence.**

```
$ bin/dev lake env lean docs/spikes/proofs-0.8/Stage0FuelEval.lean   # exit 0, no output, ~2 s wall
$ grep -c "partial def" docs/spikes/proofs-0.8/Stage0FuelEval.lean   # 0
```

Tests in-file (kernel `rfl` examples, expected values are the mirrored
source functions' — `sumList [1,2,3]=6`, loop `0+1+2=3`, `map (·+1)`,
`foldl (+) 100`, `1.5+2.25` as `Float.add` on both sides, fuel-1 ⇒ `none`)
all pass.

**What breaks for higher-order primitives (the real finding).** Nothing
*structural* — `listMap`/`listFoldl` work because the closure application
is `prev.applyFn`, a parameter. What breaks is the *naive* rewrite:
if `evalPrim` instead took `fuel` and returned remaining fuel, every
higher-order prim would need a proof that fuel decreases through its
element fold (a `List.foldl` over `Option (Nat × Val)`) — the termination
checker cannot see through that fold, and the monotonicity lemma
(fuel-independence of successful results) becomes a precondition of the
definition itself. The bundled design defers that lemma to a theorem:
`interp prog n` succeeding at `n` ⇒ same result at any `m ≥ n`, by
simultaneous induction over the five bundled fields (stated in the spike
as a comment; **not proved in the spike** — estimated 2–5 days *(guess)*).
Two further real-evaluator complications the spike exposes but does not
solve: (a) the heap (`Value.lean` map handles allocated from `EvalState.next`)
must become part of the bundled state threaded through `prev`, and handle
allocation order is observable via `toList` order — the bundled state must
thread the *same* heap through every level, which the `Interp` structure
can carry but the step functions must thread explicitly; (b) `Key.hash`/
`Val.toKeyL` are `partial` over nested `Val` (lists of fields) — structural
recursion on `Val` likely needs a size measure (`Val → Nat` first), a
separate small proof.

**Size extrapolation.** Spike core: 307 lines for ~12 prims + 9 stmt forms.
Real evaluator: 252 + 1,137 + 258 lines and 296 `Prim` constructors
(`Prim.all.length = 296`, measured; the brief's "468 primitives" counts
expanded `uint/sint/float/tmap` names). Stage 0 for the real evaluator is
estimated **3–6 weeks** *(guess)*, dominated by EvalPrim's 296 arms
(mechanical but each needs the fuel threading audited) and the heap.

## B. Stage 1 spike — translation validation (`Stage1Translation.lean`, 208 lines)

### B.0 Correction to the plan: `dump-ir` is post-Machine

`leanto dump-ir` runs `Lower.lowerAll`, which runs `machinePass`
(`Leanto/Lower/Driver.lean:201`): the dumped `Fixtures.Deep.sumList` is
already a `stack_new`/`stack_top`/`loop` machine (excerpt in session log;
`sumList`, `evens`, `triangle` all dumped in machine form). The plain
pre-Machine body *is* computed and stored (`s.plain`, `Lower/Expr.lean:2416`)
but never printed. **Stage 1 therefore starts with a small compiler change:
expose the plain body (e.g. `leanto dump-ir --plain`) or emit `f_ir` from
inside lowering.** The hand transcriptions below of `sumList_ir` etc. are
*reconstructions* of the plain body from source shape + Driver code —
labelled as such in the spike; trusting that reconstruction is exactly the
residual trust a real printer would carry (see B.2).

### B.1 Approach chosen for weakness (1): typed transcription, not `Val` relation

`f_ir = f` through untyped `Val` is ill-typed, as the brief says. Spike
choice: **typed transcription** — `f_ir` is a Lean definition with `f`'s
exact signature, hand-written from the IR body, with each prim replaced by
the Lean function `Lower/Prims.lean` maps it to. The theorem is ordinary
funext equality. The alternative (a per-type relation `Rel : Ty → Val → Type`
plus `Rel`-preservation for the evaluator) was not spiked; it would move
trust into `Rel` and an agreement lemma, and automation (`rfl`/`fun_induction`
on `f` vs `f_ir`) largely disappears because `Val` has no dependent eliminator
that lines up with `f`'s cases. Typed transcription keeps the automation the
spike measures below. **Residual trust: the transcription printer.** That is
unavoidable in either approach; typed at least confines it to one function
per backend-independent printer, written once, diffable against the IR JSON.

### B.2 Results (16 functions, automation only: `rfl` / `fun_induction`+`simp`)

Command (all pass; failures documented in-file):

```
$ bin/dev --dev lake env lean ../docs/spikes/proofs-0.8/Stage1Translation.lean   # exit 0
```

| # | function (real `@[leanto]`) | category | evidence |
|---|---|---|---|
| 1 | `Deep.sumList` (structural rec.) | **auto** | `fun_induction` (plain reconstruction, B.0) |
| 2 | `Deep.triangle` (Nat rec.) | **auto** | `fun_induction` |
| 3 | `Deep.evens` (Nat `%`, if) | **auto** | `fun_induction` with case split on the `if` hypothesis |
| 4 | `Deep.addDigits` (Nat `%` and `/`, 4-pattern) | **cannot (auto)** | `fun_induction + simp_all` hits maxRecDepth; explicit cases misalign (Lean makes 5 cases, splits on `carry = 0`). Needs case hints. No theorem claimed. |
| 5 | `ArrayLoops.sumArr` (do-loop, mutable acc) | **cannot (auto)** | IR is an index loop; transcribed as fold. `simp` leaves `List.foldl … = (do forIn xs …).run`; the proved accumulator lemma `foldl_add_acc` does not rewrite it. Needs a forIn/Array fold lemma. No theorem claimed. |
| 6 | `Numbers.udiv` (UInt32 div/mod) | **auto** | `rfl` |
| 7 | `UserInstances.keyEq` (user BEq) | **auto** | `rfl` (instance unfolds to the IR body) |
| 7w | `keyEq_wrong` (derived BEq, deliberate) | **refuted** | `¬ ∀ a b, keyEq_wrong a b = keyEq_ir a b`, counterexample `⟨"Ab"⟩, ⟨"aB"⟩`. A wrong-instance lowering FAILS validation. |
| 8 | `UserInstances.revCompare` (reversed Ord) | **auto** | `rfl` |
| 8w | `compare a.v b.v` (wrong direction) | **refuted** | `¬ ∀ a b, compare a.v b.v = revCompare a b` by `decide` on `⟨1⟩,⟨2⟩` |
| 9 | `Float.pow2`, `Float.add` | **auto** | `rfl` both (opaque Lean Float both sides; `float_of_scientific 20 true 1` defeq to `2.0`) |
| 10 | `Collections.lookup` (HashMap `map_get`) | **auto** | `rfl` |
| 11 | `Collections.tally` (HashMap, HO `list_foldl`) | **auto** | `rfl` |
| 12 | `Refined.Range.width`, `Refined.posFact` (proof fields erased) | **auto** | `rfl` (typed transcription keeps structure/proof; equality on Nat/Bool result) |
| 13 | `Bounded.Lease.endsAt` (Nat53→Int53) | **auto** | `rfl` (range hypothesis is in the types) |
| 14 | VERINA `hasOppositeSign` (proof arg erased) | **auto** | `rfl` after dropping the Prop arg, matching the IR |

**Honest percentage: 14 of 16 proved by automation alone (87.5%), 2 need
hints (rows 4–5), 0 claimed that are not proved**, plus 2 deliberate
wrong-instance transcriptions correctly refuted. Sample bias: this is a
deliberately small/prim-shaped sample; most rows are one-prim bodies where
transcription = source text, so `rfl` measures transcription fidelity, not
deep proof. A random corpus sample would score lower *(guess: 40–60%,
unverified)*. The failures are the informative part: multi-pattern recursion
with an internal split (`addDigits`) and do-loops (`sumArr`) need hint
infrastructure (case-splitting simp sets, loop/forIn lemmas), not more
automation retries. Weakness (2) confirmed: validate **before**
Unrecurse/Machine — dumped post-Machine `sumList` cannot be proved by
`fun_induction` on `sumList`; the plain reconstruction can. Weakness (4)
confirmed: Float lowering is `rfl`-provable (opaque Float both sides); only
runtime `float_to_string` is test-only. Weakness (7): `partial` sources have
no equation lemmas, so `fun_induction` has nothing to induct on — refuse
proof, label tested (already the behaviour in `docs/limitations.md`).

## C. Runtimes

Sizes (measured): ts 3,262 lines; rb 2,511; py 3,870; java ~4,300 over
13 files (Rt.java 1,985); go 4,540 (rt.go 2,760 + json.go 1,780); rs 4,858
(232 `pub fn`). All six re-implement: Nat/Int arithmetic (truncating sub,
Euclidean div/mod), fixed-width wrap, Nat53/Int53 saturation, string
byte-offset ops, HashMap/TreeMap, Float `%f` formatting (six decimals of
the exact binary value, present in every runtime), JSON codecs.

### C.1 Ranking: code-level / model-level / test-only

- **Code-level: Rust only, partially.** The arithmetic islands
  (`sat53`, `div_i53`, `mod_i53`, `add_n53`…, `rt.rs:2388–2473`) are safe,
  dependency-free, pure — ideal Kani/Aeneas targets. The rest is outside
  any safe subset: 25 `unsafe` mentions concentrated in `Deep`/`Rec`
  type-erasure machinery (`unsafe fn(*const ())` pointers, `Arc::from_raw`,
  `ManuallyDrop::take`, lines 1043–1885), a global `static DEEP: RefCell`,
  `LazyLock` codec statics, and the `bigint` feature (`num-bigint`,
  `num-integer`, `num-traits`). Aeneas (safe-Rust→Lean) cannot touch the
  `unsafe` core that implements deep-value stack safety *(guess from
  Aeneas's documented subset; Aeneas unverified here, C.2)*.
- **Model-level: ts/rb/py/java/go arithmetic cores; all six for string
  offsets and map ordering.** Spike C is the template. Go additionally
  needs a representation invariant (`small/big` dual representation,
  `rt.go:278ff`) in its model — harder than the others.
- **Test-only for 0.8:** Float formatting/parsing in all six (provable in
  principle over an exact-rational binary64 model, but no Lean model of
  C `%f` rounding exists yet — weeks per language *(guess)*), `Float.pow`
  (host libm, already documented non-bit-identical), JSON codec surface,
  HashMap iteration order (refused by design already).

### C.2 Rust tooling: what was tried (evidence)

```
$ bin/dev bash -c 'which cargo rustc kani cargo-kani aeneas charon opam'
#   only cargo/rustc present (dev image, rustc 1.99.0)
$ cargo install kani-verifier        # OK: v0.68.0 …
$ cd kanitest && cargo kani          # …but in dev image:
#   cargo-kani: /lib/aarch64-linux-gnu/libc.so.6: version `GLIBC_2.39' not found
$ docker run rust:slim-trixie … cargo install kani-verifier && cargo kani
#   Kani 0.68.0 first-time setup OK (nightly-2026-08-21, CBMC 6.11.0);
#   reached compiling the extracted harness (our stray `}` — fixed).
#   Two reruns timed out (900 s) at Kani bundle re-download. UNVERIFIED.
$ docker pull ghcr.io/aeneasverif/aeneas:latest   # denied (needs auth)
$ docker pull aeneasverif/aeneas:latest           # denied / does not exist
```

`docs/spikes/proofs-0.8/KaniNat53.rs` = verbatim `rt.rs` lines 2382–2396 +
2429–2473 (`MAX53`, `sat53`, `satn53`, `mod_n53`, `add_i53`, `sub_i53`,
`mul_i53`, `neg_i53`, `div_i53`, `mod_i53`, `n53_to_i53`, `i53_to_n53`) plus
three Kani harnesses stating independent specs (Euclidean decomposition and
remainder bounds under `|a|,|b| ≤ 2^53−1`, `b≠0`; saturating-add spec).
**No Kani result is claimed.** Kani needs a glibc≥2.39 image (not the leanto
dev image) and a pinned/cached bundle in CI; Aeneas could not be obtained
here at all. Both unverified; Kani is the cheaper bet for the islands.

### C.3 Worked model proof (`ModelRuntime.lean`, 187 lines, compiles clean)

Host model = trusted definitions on `Int`, labelled H1–H3 in-file:
H1 JS BigInt `>`,`−` are exact unbounded Int ops; H2 JS `/` truncates toward
zero, `%` takes the dividend's sign = Lean core `Int.tdiv`/`Int.tmod`
(ECMAScript spec); H3 `BigInt.asUintN(64,x) = x mod 2^64`.
Theorems, all proved (`#print axioms`: standard only):
`jsNatSub_correct` (ts `natSub` = `Nat.sub`, by `omega`),
`jsNatDiv_correct` (`b=0` guard), `jsIntDiv_correct` (ts correction =
`Int.ediv`, via core `Int.ediv_eq_tdiv`, `Int.tmod_nonneg`, `Int.sign_tmod`),
`jsIntMod_correct` (via `Int.emod_eq_tmod`),
`jsU64Add_correct` (wrap = `UInt64` add, via `UInt64.toNat_add`, `Nat.add_mod`).
Porting template: per-host H2 differs (Python/Ruby floor — correction shape
differs; Java `BigInteger` truncates like JS; Go `big.Int.Div` is Euclidean
directly, so no correction). What stays trusted is exactly the H-clauses,
auditable against each host spec in an afternoon per language *(guess)*,
instead of ~1,000 lines of arithmetic runtime per language.

## D. Plan for 0.8

Ordered by trust removed per unit effort. Sizes are labelled estimates
(human-weeks, one strong Lean prober; *(guess)* throughout).

| # | milestone | size | claim unlocked (exact doc wording) |
|---|---|---|---|
| M0 | Expose plain IR (`dump-ir --plain` from `s.plain`) + typed-transcription printer skeleton (one prim→Lean-function table, checked against `Lower/Prims.lean`) | 1–2 wk | “`leanto dump-ir --plain` prints the IR Stage-1 validation reads; no generated code changes.” |
| M1 | Stage 0: bundled-fuel evaluator for the real IR (spike A design; heap threaded; `Key.hash`/`toKeyL` de-partialised; monotonicity lemma) | 3–6 wk | “The Core IR evaluator terminates by construction on its fuel argument; results are independent of fuel above the needed bound.” |
| M2 | Stage 1 validation in the pipeline: per-function label emitted into generated doc comments; failures fall back to tested, never to silent trust | 4–8 wk | Proved: `leanto: translation proved (pre-pass IR = source, mechanically checked)`. Unproved: `leanto: translation tested only (conformance vectors)`. Wrong-instance lowering is *refuted* by proof failure and the function is labelled tested, not proved (spike B rows 7w/8w). |
| M3 | Pass proofs: Simplify, then Unrecurse, then Machine — partial correctness modulo fuel, stated against M1's evaluator | 6–10 wk | “Simplify/Unrecurse/Machine preserve IR meaning wherever the evaluator terminates within fuel.” Explicitly NOT claimed: host stack finiteness (weakness 5) — deep-recursion stack behaviour stays tested via `Fixtures.Deep`/`Cases` vectors. Own/InPlace deferred (they are post-IR representation passes; their primitives are already refused by the evaluator). |
| M4 | Model-based runtime proofs: arithmetic cores for ts/rb/py/java/go (template = spike C), String offset ops, TreeMap ordering | 1–2 wk/language | “`nat_sub`/`int_div`/… in `@leanto/runtime` are proved equal to Lean's primitives over the modelled host operations (model assumptions listed in `docs/proofs.md`).” Float formatting stays: `Float.toString` runtime: tested only. |
| M5 | Rust islands: Kani harnesses (spike file) in CI on glibc≥2.39 image; Aeneas only if obtainable | 2–4 wk | “Nat53/Int53 arithmetic in `leanto-runtime` is Kani-verified against its spec.” Everything else in rt.rs: tested only, with the `unsafe` core named as trusted. |

**What stays trusted after 0.8 (stated in docs):** the transcription printer
(M2's table), the host-operation models H1–H3 per language (M4), EvalPrim's
per-prim Lean meanings (each is already “the Lean function it stands for” —
M1 makes them total, not automatically right), Kani/CBMC (M5), and the
generated-code printers per backend (out of scope here; per-function labels
must say *translation* proved, never *generated code* proved).

**Refused or labelled:** `partial` sources (no equations — tested only);
post-Machine shapes as validation targets (validate plain, M0); range-bound
prims (Nat53/Int53/refined) are proved only under their type hypotheses —
the label must carry the hypothesis; Float *lowering* proved, Float
*runtimes* (`toString`, `pow`) tested only.

**Delegation.** Free-model agents can do: M0 printer skeleton (mechanical,
diffable against IR JSON), M4 template ports per language (spike C is the
pattern; each is days of omega/simp work with a spec-clause audit), M5
harness maintenance, Stage-1 hint lemmas (accumulator/forIn lemmas are
standard induction shapes). Needs a human (or a strong-model agent with a
human reviewer) who knows Lean proofs: M1's monotonicity induction over
bundled fields + heap threading, M3's pass invariants (Machine's stack
invariant is the hard one), and any `Val` representation relation if M2's
typed approach is later replaced.

**Swift and C# backends (0.8 targets).** Shape them proof-first:
(1) printer kept *dumb* — prims print as calls to named runtime functions
(no inline operator cleverness), so the M4 model template applies verbatim
(Swift `Int64`/`BigInt` choice and C# `long`/`BigInteger` fix H2 per
language at design time); (2) runtime arithmetic written as small pure
functions mirroring the ts shape (guard-then-truncating-op-then-correct),
each landing with its model proof in the same commit; (3) validate Swift/C#
lowering with M2 from day one (labels in doc comments), so new backends
never accumulate an unlabelled trust debt; (4) avoid a `double`-based Nat53
shortcut that forces a second model — pick representation to match the
model, not vice versa.

**Costs (weakness 6).** Spike compiles: Stage0 307 lines ~2 s, Stage1
208 lines ~2 s (warm imports, 2-core/3.8 GiB here). A full-corpus Stage-1
run is *unmeasured* *(guess: minutes, dominated by lowering, not proofs;
proof-checking `rfl`/`fun_induction` goals is cheap)*. M1/M3 proof files are
the memory risk on 4 GB — keep them import-light and split per pass.

## 2026-12-10 FINDINGS entry (for docs/findings.md, not edited here)

- `leanto dump-ir` is post-Machine IR; the plain pre-Machine body exists
  (`State.plain`, Lower/Expr.lean:2416) but is unprintable today. Any
  translation-validation work must expose it first.
- Bundled-interpreter fuel (spike A) removes `partial` from a core-subset
  evaluator with no termination_by; the cost is a simultaneous
  monotonicity induction, deferred in the spike.
- Typed transcription + `fun_induction` proved 14/16 sampled functions;
  do-loop and multi-pattern-split recursions are the automation boundary.
  Wrong BEq/Ord transcriptions are refuted by proof, as hoped.
- Kani 0.68 installs but its binary needs GLIBC 2.39 (fails in the leanto
  dev image; works on rust:slim-trixie up to harness compile; reruns timed
  out re-downloading the bundle — unverified). Aeneas: no obtainable image
  here (registry denied). Do not plan 0.8 Rust claims on either until CI
  has run them.
- Model-based runtime proof (spike C) is the cheapest trust removal per
  line: 5 ts arithmetic theorems over an explicit BigInt model, standard
  axioms only.

## Status 2026-12-15: the chain composed (TypeScript, Rust)

The links are composed into one theorem per language,
`ts_end_to_end` and `rust_end_to_end` (Correctness/EndToEnd/), for every
function the decidable check `tsE2eOk`/`rsE2eOk` (Leanto/EndToEnd/) accepts.
The statement, its one remaining hypothesis (`TranscriptionFaithful`: the
printed transcription computes what the IR evaluator computes on the plain
IR), the passes and their status, what stays trusted, and the coverage are in
[docs/end-to-end.md](../docs/end-to-end.md). Deviation from the plan above:
the passes between the plain IR and the backend need no whole-pass proof,
because the backends' trees are checked against the plain IR itself.
