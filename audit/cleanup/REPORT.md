# Cleanup audit: how to make leanto smaller without losing anything

Audit of `main` at `efa0ee2d` (2026-12-05). This is a report only: no code
was changed. Numbers marked **measured** come from a script or a timed run.
Numbers marked **est.** are estimates, and the method is given next to each.
The scripts and raw data were in the audit session's scratchpad (`sizes.tsv`,
`arms.txt`, `units.json`, `test.log`) and were not committed. The commands
are reproduced where it matters.

## 0. Headline

* **77% of tracked lines are generated or vendored.** The repo tracks 310,758
  lines (13.3 MB). About 240k of them are snapshots, vectors, copies of the
  runtime, or the vendored corpus. The hand-written core is much smaller: the
  compiler is 16,280 lines (Leanto/ + Main.lean), the runtimes 10,147, and the
  hand-written tests about 9,500.
* **The big, safe cuts are in committed generated files.** Four changes could
  remove about **113k committed lines (36% of the repo)** without touching the
  compiler:
  * stop committing the runtime copies inside the snapshots: −14.1k;
  * print the IR snapshot as compact text instead of pretty JSON: −53k (est.);
  * generate the conformance vectors at test time instead of committing them:
    −45.6k lines and 3.4 MB.
* **The compiler can shrink by about 10–12%, not dramatically.** That is
  about 1,750 lines: roughly 950 net from a shared backend layer, 280 from
  duplicated core traversals, and 90 of dead code. The gain that matters is
  not the line count. Today Go and Rust each have a hand-written table of
  primitive result types, and the two tables have already drifted apart; one
  shared table would remove that risk.
* **The runtimes are already pruned.** Only about 7 lines are dead. About 85%
  must stay native (bignum, persistent maps, JSON parsing, UTF-8 caching).
  Generating list/array algorithms from Lean would save about 1,000–1,200
  lines (est.), but it carries real performance and bootstrapping risk. Do it
  last.
* **`bin/test` takes 640 s (measured), all of it sequential** on 2 cores:
  * lake build: 179 s;
  * Rust: 96 s, of which `cargo test` is 82 s;
  * apps/billing: 91 s;
  * Go: 66 s.
  Running the six languages as parallel lanes and reusing one container
  should bring it to about 5–7 min (est.).
* **The clone is small.** After `git gc`, `.git` is 6.1 MB (29 MB before:
  33 loose packs). History is 257 commits. Nothing bloats clones, and no
  history rewrite is needed.

## 1. Measurements

### 1.1 Tracked lines and bytes per directory (measured)

Measured with `git ls-files -z -- <dir> | xargs -0 cat | wc -l -c`.

| dir | files | lines | bytes | what it is |
|---|---:|---:|---:|---|
| tests/ | 416 | 205,908 | 8.6 MB | snapshots, vectors, hand tests |
| corpus/ | 1,088 | 54,492 | 1.44 MB | VERINA benchmark (vendored) and results |
| Leanto/ | 23 | 16,082 | 784 KB | the compiler |
| runtime/ | 25 | 10,147 | 312 KB | six runtimes |
| apps/ | 60 | 8,502 | 1.36 MB | apps/billing; 1 MB of it is `vectors/billing.json` |
| Fixtures/ | 25 | 3,289 | 132 KB | test inputs |
| docs/ | 7 | 3,117 | 203 KB | |
| Proofs/ | 8 | 2,633 | 116 KB | |
| demo/ | 14 | 2,491 | 138 KB | demo site (built by bin/test) |
| Examples/ | 11 | 1,611 | 63 KB | |
| Specs/ | 7 | 381 | 17 KB | |
| bin/ | 4 | 390 | 18 KB | test 266, release 67, dev 33, corpus 24 |
| Main.lean | 1 | 198 | 10 KB | |
| other (README, CHANGELOG, CONTRIBUTING, .github, docker, dev/) | | ~1,500 | | |
| **total** | 1,715 | **310,758** | **13.3 MB** | |

### 1.2 Inside tests/ (measured)

| part | lines | note |
|---|---:|---|
| `tests/ir/Fixtures.json` | 61,600 (2.7 MB) | pretty-printed JSON of 687 fns and 84 types |
| `tests/vectors/*.json` | 45,562 (2.4 MB) | Lean's results; recomputed and diffed by bin/test anyway |
| `tests/{ts,rb,py,java,go,rs}/gen` | 13,348 / 12,848 / 12,995 / 15,331 / 15,964 / 14,695 = **85,181** | of which 14,117 lines (23 files, with host and billing) are byte-identical copies of `runtime/` |
| `tests/host/gen` | 2,111 | |
| hand-written tests per language | ts 1,284, rb 1,178, py 1,178, java 1,747, go 1,965, rs 2,214 = **9,566** | the same expectations replayed six times |
| vectors generators (`tests/vectors/*.lean`) | 899 | |

### 1.3 Compiler files: lines, and elaboration time on a clean build (measured)

Clean `lake build` of leanto alone took **140 s** on 2 cores, in a scratch
copy with an empty `.lake`. A no-op build takes 0.2 s. The per-file numbers
below are `lake env lean <file>` (elaboration only); together they add up to
88 s. The rest of the 140 s is C compilation and linking.

| file | lines | elab s |
|---|---:|---:|
| Lower.lean | 2,962 | 15.6 |
| Backend/Rust.lean | 2,394 | 11.6 |
| Backend/Go.lean | 1,711 | 9.3 |
| Backend/Java.lean | 1,238 | 7.6 |
| Backend/Python.lean | 1,184 | 6.2 |
| IR.lean | 1,103 | 2.6 |
| Own.lean | 947 | 3.1 |
| Backend/Ruby.lean | 829 | 4.5 |
| Backend/TS.lean (+TSCodec 206, TSImports 58) | 747 | 6.9 (+1.6, +1.1) |
| InPlace.lean | 502 | 1.1 |
| Explore/Core.lean | 453 | 1.6 |
| Unrecurse.lean | 354 | 1.1 |
| Impl.lean | 348 | 0.5 |
| Json, Bounded, Specs, Summary, Host, Lcnf, Check, Attr | 1,106 | 9.5 |
| Main.lean | 198 | 1.7 |

The backends are 8,367 lines, 51% of the compiler. They also build one after
another: Go, Java, Ruby and Rust import `Backend.TS` (and most also
`Backend.TSCodec`), Python imports `Backend.Ruby`, and Rust imports
`Backend.Ruby` too. A neutral `Backend/Common.lean` would let them build in
parallel (§2).

### 1.4 Generated output size (measured, Fixtures root)

* **Fixtures as a whole.** 1,611 lines of Lean in Examples, plus the fixtures,
  become 12.8k–16.0k lines per language, including the runtime.
* **The Examples alone** come to 3.0k–3.7k lines per language: TS 3,046,
  rb 3,033, py 3,139, java 3,568, go 3,698, rs 3,383. That is about **2× the
  Lean source**.
* **The runtime shipped with the output:** TS 1,248, rb 898, py 1,294,
  java 1,987, go 2,577, rs 2,530.

### 1.5 Git (measured)

* **Size.** `git count-objects` showed 33 packs and 19.9 MB of packs (29 MB
  `.git`). After `git gc` it is **6.1 MB**.
* **What dominates history: `tests/ir/Fixtures.json`.** It has 60 revisions
  of about 2.7 MB each, 68 MB uncompressed. It deltas well, so it is only
  about 0.5 MB packed.
* **The rest of history, packed:**
  * `audit/` (on rw branches): 0.6 MB;
  * `Leanto/`: 0.46 MB;
  * the vectors: 0.34 MB;
  * the snapshots: about 0.2–0.3 MB each;
  * `corpus/upstream`: 0.18 MB.
* **No binaries.** The largest tracked file is a JSON snapshot.

**Verdict:** clones are small. The cost of the generated files is in review
noise and churn: snapshot diffs repeat every runtime change, and an IR change
produces a diff of thousands of JSON lines. Disk is not the problem.

### 1.6 Where bin/test's 640 s goes (measured, one run, timestamps per section)

This run was on 2 cores while three read-only agents were also running, so it
is slightly pessimistic. The lake build rebuilt leanto (136 s) because this
was a fresh machine. An incremental run after a change to `Lower.lean` costs
about 15–40 s there instead.

| section | s | | section | s |
|---|---:|---|---|---:|
| lake build: leanto 136, dev/ 43 | 179 | | Rust: cargo test | 82 |
| specs check | 3 | | Rust: snapshot, clippy, plain-numbers | 14 |
| snapshots: dump-ir, gen ts/rb/go, 10× `lean --run` vectors | 47 | | Java: snapshot, javac, junit | 26 |
| explore | 11 | | Python: snapshot, pyright, import, pytest | 35 |
| TS: tsc×2, node --test, import styles, demo | 41 | | visibility | 1 |
| Ruby: -wc, minitest | 17 | | host project | 26 |
| Go: gofmt, vet, staticcheck, build | 51 | | apps/billing: lake, all six languages | 91 |
| Go: go test | 15 | | **total** | **640** |

* **Every step runs in its own container.** Each `bin/dev` call is a
  `docker run`, about 45 of them in all.
* **leanto loads the environment once per call.** There are 9 `lake exe
  leanto` calls, and each one loads the whole Fixtures environment again.

## 2. Proposals

Each proposal has its lines saved, method, risk, effort, and whether it
collides with the fixes now in flight (Lower.lean and every backend, until
v0.3.0).

### 2.1 Committed generated files (quick wins: they collide with nothing in Leanto/)

**G1. Stop committing the runtime copies inside the snapshots.**
* **What:** remove the 23 files, −14,117 lines (measured with `cmp` against
  `runtime/`).
* **How:** `bin/test` copies `runtime/<lang>` into each `gen/` before diffing
  and compiling. It then checks only that the generator wrote a copy
  byte-identical to `runtime/`, which is one `cmp`. The copies go in
  `.gitignore`.
* **Gain:** a runtime change no longer shows up two or three times in a pull
  request.
* **Risk:** low. Running a language's tests outside bin/test then needs the
  copy step first; give it a target, `bin/test --prepare`.
* **Effort:** ½ day. Touches bin/test, `.gitignore`, `apps/billing/run.sh`
  and `tests/host/run.sh`.

**G2. Snapshot the IR as compact text, not pretty JSON.**
* **What:** −53k lines (est.). `tests/ir/Fixtures.json` is 61,600 lines.
* **How:** add a `leanto dump-ir --text` printer that writes one line per
  statement, one per match arm, and a header per function and per type. Keep
  JSON for `corpus/run.mjs`, which reads it.
* **Method:** the snapshot holds about 5,300 statements, 258 matches, 687
  functions and 84 types. At about 1.3 lines per node that is ~8k lines.
* **Gain:** IR diffs become readable in review.
* **Risk:** low. The printer is new code, about 120–150 lines in a new file
  (`Leanto/IR/Pretty.lean`), so it does not touch the files being edited.
* **Effort:** 1 day.

**G3. Generate the conformance vectors at test time.**
* **What:** −45,562 lines and 2.4 MB (`tests/vectors/*.json`), plus the 1 MB
  `apps/billing/vectors/billing.json`.
* **Why it is safe:** bin/test already recomputes every vector with
  `lean --run` and diffs it against the committed copy. The committed copy only
  detects a change in Lean's own results, for example after a toolchain bump.
* **How:** commit a `tests/vectors/SHA256SUMS` instead, which keeps that
  signal, and write the JSON to `tests/vectors/` as a gitignored file.
* **Risk:** low. The language tests then need the vectors built first (same
  `--prepare` as G1).
* **Effort:** ½ day.

**G4. Make bin/test parallel and leave it in one container.**
* **What:** 640 s → about 6–7 min on 2 cores, about 4–5 min on 4 or more
  (est.).
* **Method:** after the build and the snapshot phase (about 230 s), run the
  six language lanes plus host and billing in parallel. On 2 cores the gain
  comes from overlapping I/O and container start-up. With more cores, the
  lower bound is the longest lane: Rust, about 100 s.
* **Other changes:**
  * run the lanes inside one `bin/dev` container, which saves about 45
    container start-ups;
  * add one `leanto gen-all Fixtures --to ts,rb,...` call, so the
    environment is loaded once instead of 9 times;
  * add `bin/test --lang rs` for local iteration;
  * move apps/billing's six-language re-run (91 s) and `go vet` +
    staticcheck (51 s) to a `--full` tier that CI always runs.
* **Risk:** low. Interleaved output needs a log per lane.
* **Effort:** 1 day. Touches only bin/test.

**G5. Hygiene of corpus/, audit/ and demo/.**
* **corpus/:** 54k lines, 17% of tracked lines, not part of bin/test.
  * `corpus/upstream` (31.6k lines) is reproducible from VERINA at a pinned
    commit through `vendor.mjs`.
  * Options: keep it (0.18 MB packed, and reproducible offline), or move
    corpus/ into its own repository after v0.3.0. Recommendation: keep it
    until v0.3.0, then decide. It is not a clone-size problem.
* **audit/<backend>/:** on the rw branches, 3.5 MB of probes, drivers and
  REPORTs.
  * Promote the repros that found bugs into `Fixtures/Regress` and the
    language tests, with the fixes.
  * Keep each `REPORT.md` under `docs/history/audits/`.
  * Delete the probe and driver trees when their fixes land. Do not merge
    them into main.
  * This report follows the same rule: it moves to `docs/history/` once acted
    on.
* **demo/ and dev/:** both are used (bin/test builds demo; dev/ is the dev
  package). Keep them.
* **The `.lake/*.log` files** (about 40) are local only and gitignored.
  Nothing to do in git.

### 2.2 Dead code (high confidence; small, but do it before the shared refactors)

Verified by a reachability script, plus reading each candidate.

| # | what | lines |
|---|---|---:|
| D1 | `InPlace` array rules: always off (`Main.lean:81` passes `arrays := false`; Own.lean replaced them). `borrowsOnly`, `isUpdate`, `loopOk`, `ownUpdates`, `ownInit`, `loopVars`, `arrays : Kind`, the `l.arrays` branches, and the constant `Langs.arrays` and `conses` fields. Also rewrite the stale module doc (InPlace.lean:3–31). | ~52, +~20 doc |
| D2 | `Ty.boxesOption` (IR.lean:666) and its stale mention at IR.lean:650 | 6 |
| D3 | unreachable `string_le` / `string_is_empty` arms (Lower.lean:1729, 1732, 1752). No printer or runtime has them; drop their costs.md rows too. | 3 (+2 rows) |
| D4 | `list_at_drop` arm in Go.lean:543; the prim is never produced | 1 (+1 row) |
| D5 | Main.lean: unreachable `[] =>` arms (171, 180); a duplicated `--no-codecs` arm; one option parser for `gen`; the misplaced docstring at line 30 | 2–10 |
| D6 | duplicates in core: `isFold` (InPlace and Own), `moduleOf` (Lower and Specs), `mapExprsM`/`mapStmtM` (Lower.lean:2728, a monadic copy of IR's) | ~21 |
| D7 | runtime: Python `set_eq`, Go `UNat` | 7 |
| D8 | bin/test: the "Before dev/ existed" cleanup (66–71) and the `# --- go ---` section markers | 6–20 |
| D9 | `Property.trivial` (Explore/Core.lean:58): unused, but it is API | 1 (optional) |
| | **total** | **~100–140** |

Not a flag: `--no-codecs` and `--module` (go) are documented but have no
test. Add one test each rather than removing them. `dump-lcnf` is a developer
tool with no test; keep it.

### 2.3 Backend duplication (Leanto/Backend/*, 8,367 lines)

Measured per category, with every def's lines assigned to one category.

| category | TS+Codec+Imports | Ruby | Python | Java | Go | Rust |
|---|---:|---:|---:|---:|---:|---:|
| names, escaping, fresh names | 47 | 73 | 61 | 56 | 149 | 59 |
| state (Symbol/Ctx/St/useSymbol) | 47 | 44 | 60 | 73 | 88 | 88 |
| literals | 3 | 26 | 21 | 52 | 42 | 34 |
| type synthesis / Ty utils | 35 | 0 | 48 | 92 | 249 | 319 |
| prims (`prim`, `uintPrim`, tables) | 317 | 210 | 304 | 315 | 418 | 387 |
| statements / if / match | 117 | 125 | 198 | 180 | 185 | 313 |
| IR traversals re-implemented | 0 | 0 | 0 | 84 | 84 | 497 |
| codecs | 172 | 117 | 100 | 114 | 103 | 159 |
| modules / imports / files | 94 | 77 | 158 | 98 | 105 | 142 |

**The shared layer already exists, in the wrong place.** About 25 shared
helpers live in one language's printer:
* every backend imports `TS.sanitize`, `TS.declIdent` and `TS.fieldId`;
* four import `TSCodec.codable`, `fieldTys` and `params`;
* Python and Rust import `Ruby.snake`, and Python also imports more of Ruby.

**Copies that are identical, or identical except for whitespace (measured):**
* `fullRange`: 5 byte-identical copies.
* `padOf`: 4 copies; only the indent string differs.
* `paren`: 5 copies.
* `armOf`: 6 copies.
* `Ty` substitution: 5 copies (Go `subst`, Rust `subst`, Java `substTy`,
  Python `substTy`, Own.lean:100).
* `unify` and `hasVar`: 2 copies each.
* the `uint<bits>_<op>` name parse: 6 copies.
* string literals: 5 copies that differ only in how a control character is
  escaped.
* the "codable types" fixpoint: 5 copies.
* `codecOf : Ty → codec expr`: 6 copies with the same case split.
* the collection of every binder in a block: 3 copies (`IR.localsOfBlock`,
  Java `namesB`, Rust `bindsB`).
* the collection of locals with their types: Go `collectLocals` and Rust
  `collectEnv`.
* `TSCodec.mentions` and `fieldTys` duplicate `IR.Ty.mentions` and
  `IR.TypeDecl.fieldTys`.

**Prim arms (measured by script).**

| | TS | Ruby | Py | Java | Go | Rust |
|---|---:|---:|---:|---:|---:|---:|
| total arms | 191 | 123 | 162 | 200 | 169 | 204 |
| (a) call runtime fn | 92 | 35 | 64 | 94 | 69 | 17 |
| (b) infix/prefix op | 12 | 8 | 10 | 16 | 18 | 37 |
| (c) method call | 14 | 17 | 3 | 39 | 12 | 75 |
| (d) bespoke | 65 | 58 | 68 | 48 | 60 | 75 |
| **arms identical to the backend's own fallback** (`\| op, as => rt op …`) | 1 | 8 | 32 | 22 | – | – |

The last row is 63 arms that can be deleted with no change to the output.
They are one line each, so the saving is ~63 lines. Every backend except Rust
already ends in a fallback that calls the runtime function named after the
prim.

**Drift that can silently produce wrong output.** Go `synth`/`synthPrim`
(Go.lean:460–604) and Rust `typeOf`/`primTy` (Rust.lean:793–943) are two
hand-written copies of the same result-type table, and they already disagree:
* `list_foldl`: Go falls back to `fnRet`, Rust does not.
* `list_get_bang`: Go handles it, Rust does not.
* unknown prims: Rust takes the first argument's type, Go takes none.

A single prim registry with signatures would remove this whole class of
error. That matters more for the release gate "no silent wrong output" than
the lines it saves.

**Proposed layout:**

```
Leanto/Backend/Common.lean     sanitize, snake/camel/pascal, escapeIfIn, freshFrom, declIdent,
                               fieldId, strLitWith/charLitWith, mask, paren, padWith, relPath,
                               declSymbols (the generate skeleton), MatchPlan, armOf,
                               usedBinds, terminates
Leanto/Prims.lean              prim registry: name, arity, signature, result type, uintOp?
                               (later also Lower's const→prim tables and the docs/costs.md rows)
Leanto/Backend/PrimTable.lean  template engine: rt F | infix op prec | prefix | method m |
                               builtin f | text template, plus per-language hooks
Leanto/IR/Visit.lean           generic fold/map/children over Expr/Stmt; Ty.subst/unify/hasVar;
                               localTypes; assignTargets; BEq Expr (replaces the toJson
                               comparisons in fullRange and Go exprKey)
Leanto/Backend/Codec.lean      codable fixpoint, codecShape : Ty → CodecTerm
```

**Lines saved per backend (est.).** Method: measured duplicate sizes, minus
the hooks each backend keeps. Prim tables count 50% of the simple one-line
arms. The shared code is counted separately.

| | TS | Ruby | Py | Java | Go | Rust | Σ |
|---|---:|---:|---:|---:|---:|---:|---:|
| names, fresh, symbols | 10 | 11 | 16 | 23 | 18 | 13 | 91 |
| literals | 0 | 13 | 12 | 18 | 21 | 20 | 84 |
| prims (63 measured dead arms, then tables) | 55 | 29 | 56 | 80 | 56 | 76 | 352 |
| statements / match (MatchPlan) | 28 | 21 | 21 | 21 | 18 | 11 | 120 |
| codecs | 46 | 35 | 23 | 32 | 32 | 45 | 213 |
| types and analyses | 0 | 0 | 22 | 57 | ~197 | ~250 | ~526 |
| module / misc | 12 | 9 | 15 | 10 | 9 | 10 | 65 |
| **total** | ~151 | ~118 | ~165 | ~241 | ~351 | ~425 | **~1,450** |

* **Gross:** −1,450 lines in the backends.
* **New shared code:** about +490 lines.
* **Net:** about **−950 lines (11%)**.

**Not recommended:** a shared layout tree for statements. Rust is
expression-oriented, Go has its own precedence AST, Python hoists, and Ruby
has tail returns. `MatchPlan` captures the part that really is shared.

**Risks:**
* **Precedence numbers and escaping differ per language.** The tables must be
  per-language data.
* **Coverage gap.** 19 of the 205 produced prims never appear in any
  snapshot. Before converting prim arms to tables, add a fixture that uses
  them, or a test that dumps every prim per backend.
* **Merge conflicts with in-flight work:** very high until v0.3.0.

### 2.4 Core passes and Lower.lean (2,962 lines, 15.6 s, the largest file)

Lower.lean's structure (measured). Its largest definitions are:
* `lowerTy` 292 lines
* `lowerConst` 226
* `lowerCode` 174
* `lowerCases` 146
* the `prims` table 109
* `scanInsts` 77
* `lowerPosConst?` 70
* `lowerFnAt` 59
* `instCall?` 57

**Proposed split** (no behaviour change; about −40 lines from the D6
duplicates):

| module | contents (current lines) | ~lines |
|---|---|---:|
| `Lower/Prims.lean` | const → prim tables, map prims, value-key checks (26–434) | 410 |
| `Lower/Basic.lean` | errors, state, names (435–644) | 210 |
| `Lower/Types.lean` | `lowerTy`, instance/`BEq` analysis (644–1016) | 370 |
| `Lower/Const.lean` | `instCall?`, string/Pos functions, `tablePrim`, `applyConst`, `lowerConst` (1016–1865) | 850 |
| `Lower/Code.lean` | `lowerCode`, `lowerCases`, `lowerLetValue` (1865–2236) | 370 |
| `Lower/Insts.lean` | instance-argument scan (2236–2395) | 160 |
| `Lower/Driver.lean` | `lowerFnAt`, the pass pipeline, `lowerRoots`, `lowerAll` (2395–2595, 2860–2962) | 300 |
| `IR/Simplify.lean` | `inlineLib`, `inlineSmallLib`, `inlineEnumEq`, `irCalls` (2595–2860), plus IR's `inlineTemps`/`simpBool`/`dropDead`/`peephole` | 270 + ~300 from IR.lean |

* **Why split:** several agents can work on lowering at once without
  conflicts. Editing `lowerConst` would rebuild about 2 s of `Const` instead
  of 15.6 s of `Lower`.
* **Do it right after v0.3.0,** while no fix is in flight. It is a pure move,
  and every open branch that touches Lower.lean would conflict with it.

**Overlapping passes.**
* **InPlace vs Own.** Own replaced InPlace's array rules (D1). After D1,
  InPlace holds only lists built by `::` and strings. It should be renamed
  (`Builders.lean`), and its shared helpers (`ownedOp`, `toOwned`, `borrows`,
  `isFold`) moved into Own or IR.
  * **Main.lean's per-language gates differ:** Own runs for ts/rb/java/go,
    InPlace for everything except rs.
  * **Document the gates in one place:** move them into one table,
    `passesFor lang`.
* **Unrecurse.** It is separate in purpose (non-tail recursion to explicit
  stacks). It has its own `usesExpr`/`Stmt`/`Block` walker and its own
  `freshName`. Both fold into the IR visitor and `freshFrom`.
* **simpBool, inlineTemps and dropDead.** `inlineTemps` runs twice around
  `simpBool` (Lower.lean:2428). That is fine, but all three, plus `peephole`,
  belong in `IR/Simplify.lean` with a documented order. They do not overlap
  in function.
* **Generic traversals.** The 7-case recursion over `Expr` children is
  written out about 38 times in core: IR 14, Own 8, Lower 7, InPlace 6,
  Unrecurse 3.
  * There are 6 variable-occurrence walkers: IR `usedIn` and
    `countExpr`/`Stmt`/`Block`, InPlace `uses`, Unrecurse `uses*`, Lower
    `usesIn`, and Lower `varsOf`.
  * There are 4 name-numbering loops.
  * With an `Expr.children`/`mapE`/`foldE` visitor in IR: **−165 to −280
    lines (est.)**, with medium risk. Done together with the backend visitor
    (§2.3), the two savings add up.

### 2.5 Runtimes (10,147 lines; about 7 dead lines)

Measured by category; each file was split at definition starts.

| category | TS | rb | py | Java | Go | Rust | Σ |
|---|---:|---:|---:|---:|---:|---:|---:|
| JSON (codecs, parser, errors) | 272 | 334 | 489 | 753 | 901 | 801 | **3,550 (35%)** |
| list/array helpers | 207 | 138 | 191 | 340 | 405 | 447 | 1,728 |
| persistent map/set | 321 | 185 | 211 | 290 | 354 | 231 | 1,592 |
| bignum (native by necessity) | 33 | 0 | 0 | 0 | 415 | 662 | 1,110 |
| String/Char/UTF-8/Pos | 210 | 97 | 162 | 229 | 164 | 156 | 1,018 |
| fixed width / Nat53 | 24 | 12 | 53 | 86 | 108 | 76 | 359 |
| other | 116 | 74 | 125 | 194 | 151 | 54 | 714 |

What could come from one source:

| candidate | lines saved | verdict |
|---|---|---|
| **R1** list/array algorithms (zip, foldr, partition, eraseIdx, ranges, take/drop, filterMap…) written once in Lean (`Leanto/Impl.lean` style, loop-shaped) and compiled by leanto into a generated `rt_gen` per language | ~550 hand lines → ~150–200 Lean lines (est.) | **Best candidate.** Gains least in rb/py, which use host idioms. |
| **R2** boxed-Option wrappers (`*_boxed`) | ~77 | cheap; TS, py and rb only |
| **R3** `mergeSort` from Lean | ~120 | must stay O(n log n) (`docs/costs.md`, `tests/perf`); check the constant factor in Python and Ruby |
| **R4** map/set derived operations (union, filter, insertMany, …) | ~300 | keep the batched native `insertMany`/`union`; risk to constant factors |
| **R5** catalog of JSON error messages (the TS text, word for word) | ~150–250 | low risk; keep `tests/vectors/Codecs.lean` as the spec |
| not recommended | String.Pos (515), JSON combinators, bignum, PMap cores | they need native byte access, or generating them would change the app-facing API |

* **Realistic total:** about −1,000 to −1,200 lines (10–12%).
* **Risks:**
  * **Bootstrapping:** a backend regression would break every runtime. This
    needs a checked-in generated `rt_gen` plus a regenerate-and-diff check.
  * **Performance:** costs.md.
  * **Readability:** the runtime is copied into users' repositories.
* **Order:** do this **last**, after the prim registry. Then the runtime
  surface itself is a table.

Inconsistencies seen along the way (not cleanup, but worth a ticket):
* `strFindStr` with an out-of-range start differs by language: TS and Go
  return `len`, Rust and Python return `none`, Java wraps at 2³¹, and Ruby
  raises. This is only reachable if Lower's "valid position" invariant
  breaks.
* Non-ASCII `strFindStr` is O(n·m) in TS and Java, and native in the other
  four. Check costs.md.

### 2.6 Tests

* **T1 (G1–G4 above)** cover the snapshot volume and the run time.
* **T2. The same assertions are hand-written six times.** The hand-written
  tests total 9,566 lines. `regress`, `semantics`, `cases`, `numbers` and
  `collections` each hard-code Lean's `#eval` results in all six languages.
  * Move those expected values into Lean vector generators, as
    `tests/vectors/Semantics.lean` already does.
  * Then let each language replay the vectors through a generic runner that
    decodes arguments and encodes results with the generated codecs.
  * **Saving:** −4k to −5k lines (est.: about 50% of the hand tests). Codec,
    boundary and ownership tests stay hand-written.
  * **Risk:** low. Effort: 2–3 days.
  * **Timing:** after v0.3.0, because the fix agents add regression tests to
    these files now.
* **T3. No redundant fixtures found.** Each Fixtures module feeds a distinct
  test. `Examples` is reached through `Fixtures`, so it is generated once, not
  twice. The overlap is apps/billing: it re-runs every language's toolchain
  (91 s) on code shaped like the Examples. Keep it, but in the `--full` tier
  (G4).
* **T4. Add the missing coverage before any table refactor.** 19 prims are
  never exercised. `--no-codecs` and `--module` have no test. `summary`
  output is discarded.

### 2.7 Docs (3,117 lines in docs/, plus README 288, CONTRIBUTING 146, CHANGELOG 291)

**What to move or merge:**
* **`findings.md` (1,301 lines)** is a dated log, newest first: 32 entries,
  15 of them from 2026-11-28. Move it to `docs/history/findings.md` and stop
  linking it from user docs. New findings go in commit messages and the
  CHANGELOG. The few entries that explain a current design rule get folded
  into design.md.
* **`design.md` (1,030 lines)** mixes the current architecture with history:
  * §6 Milestones (93 lines)
  * §7 Decisions log (27)
  * §3.2 "the original sketch" (56)
  * "Prior art, surveyed 2026-11-27" (83)

  Move these, about 260 lines, to `docs/history/`.
* **Overlap with CONTRIBUTING:** design.md §4 repository layout (84 lines)
  and §5 development workflow (115 lines) overlap CONTRIBUTING's "Repository
  layout" and "The bar: bin/test". Keep one copy, in CONTRIBUTING. Saves
  about 120 lines.
* **`docs/costs.md` stays as it is:** bin/test checks it.

**Result:** about −1,500 lines out of the active docs, and design.md at about
600 lines.

**Overlaps that are fine (no change):**
* README "How it works" and "What it can't do yet" are short pointers to
  design.md and limitations.md.
* `guide.md` and `typescript.md` do not overlap much: typescript.md covers
  import styles and Nat53; guide.md covers commands.
* One gap: guide.md does not mention `--ts-imports`. Add a one-line pointer.

Risk: none for code. Effort: ½ day.

## 3. Top 10, ranked (quick wins first)

| # | proposal | lines saved | risk | effort | when |
|---|---|---|---|---|---|
| 1 | **G1** stop committing runtime copies in snapshots | −14,117 committed (measured) | low | ½ d | **before v0.3.0** (bin/test only) |
| 2 | **G3** vectors generated at test time, checksums committed | −45,562 lines, −3.4 MB (measured) | low | ½ d | **before v0.3.0** |
| 3 | **G4** parallel bin/test, one container, `--lang`, `--full` | 640 s → ~5–7 min (est.) | low | 1 d | **before v0.3.0** (speeds up every fix agent) |
| 4 | **G2** IR snapshot as text | ~−53,000 committed (est.) | low | 1 d | before v0.3.0 (new file only) |
| 5 | **Docs** archive findings.md and design history; dedupe layout/workflow | ~−1,500 active doc lines | none | ½ d | before v0.3.0 (onboarding test is a release gate) |
| 6 | **D1–D9** dead code, plus the 63 prim arms that equal the fallback | ~−160 to −200 (measured) | low | ½ d | in one quiet window just before or after v0.3.0; touches Lower, InPlace and backends |
| 7 | **Backend Phase 0/1:** `Backend/Common.lean`, move shared helpers out of TS/Ruby/TSCodec, identical copies, literals, fresh names, MatchPlan, codec plan | ~−500 net (est.) | low–medium | 2–3 d | **after v0.3.0** |
| 8 | **Prim registry and tables** (`Leanto/Prims.lean`: signatures and result types; replaces Go `synthPrim` and Rust `primTy`; per-language prim tables) | ~−450 net (est.) | medium; fixes the drift | 4–5 d | after v0.3.0, after #7 and T4 coverage |
| 9 | **Split Lower.lean into 8 modules, plus IR visitor** (generic Expr/Stmt fold; replaces about 38 hand recursions in core and Rust's 7 fold pairs) | ~−400 (est.; the split is ~0, the visitor and duplicates make the rest) | medium | 3–4 d | right after v0.3.0, before #8 lands in Lower |
| 10 | **T2** vector-driven test replay, plus later **R1–R5** runtime from Lean | tests ~−4,500 (est.); runtimes ~−1,000 to −1,200 (est.) | low (tests), high (runtimes) | 2–3 d, 1–2 wk | after v0.3.0; runtimes last |

**Totals if all ten land:**
* **Committed generated or vendored lines:** about −113k (−36% of the repo).
* **Compiler:** about −1,750 (16.3k → about 14.5k, −11%).
* **Runtimes:** about −1,100 (−11%).
* **Hand tests:** about −4,500 (−47%).
* **Active docs:** about −1,500.

## 4. Order of work against the in-flight fixes

**Before v0.3.0** (touches none of Leanto/Lower or the backends, so no
collisions):
1. G4, the bin/test parallelism. Every fix agent benefits immediately.
2. G1 and G3, with a shared `bin/test --prepare`.
3. G2: a new `Leanto/IR/Pretty.lean` file plus one Main.lean flag. The only
   edit to an existing compiler file is a few lines in Main.lean.
4. Docs moves (docs/history/). The onboarding gate benefits.
5. audit/ policy: REPORTs go to docs/history/audits/, probes are deleted when
   their fixes land.

**At the v0.3.0 freeze** (one short window with no fix branches open):

6. Dead code D1–D9 and the 63 fallback arms. Output is byte-identical, so
   `bin/test` with unchanged snapshots is the proof.

**After v0.3.0**, one change at a time, each with byte-identical snapshots:

7. Split Lower.lean, and move IR's simplifier into `IR/Simplify.lean`.
   This is a pure move.
8. Backend Phase 0: `Backend/Common.lean`, de-duplicate exact copies, IR
   visitor (`IR/Visit.lean`).
9. Backend Phase 1: literals, fresh names, MatchPlan, codec plan. Do one
   backend per change, starting with Python, which has the most dead arms.
10. T4 coverage, then `Leanto/Prims.lean` (signatures and result types).
    Replace Go and Rust type synthesis first, reviewing the drift cases by
    hand. Then the per-language prim tables.
11. T2 vector-driven tests.
12. Runtime generation (R1–R5). Only if the prim registry made the runtime
    surface a table, and behind a perf check against costs.md.

## 5. What was not verified

* No change was built or tested. Every "byte-identical output" claim (dead
  arms, dead code) still needs a `bin/test` run when it is applied.
* Estimates are marked **est.** in each place they appear: the IR text size,
  parallel test time, the backend and runtime savings, and the T2 test
  saving. Backend category sizes count each def up to the next def, so they
  include the next doc comment (±10%).
* The bin/test timing comes from a single run, on a fresh machine (which is
  why leanto rebuilt), with three read-only agents running at the same time.
* The reachability scan for dead definitions matches on the last component of
  each name. A dead def that shares its short name with a live one (the
  per-backend `prim`, `stmt` and `Ctx` copies) would be missed.
