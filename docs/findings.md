# leanto: findings

A dated log of what was learned building leanto: spikes, backend notes,
measurements, bugs and open questions, newest first. Section numbers (§N)
refer to [design.md](design.md). Paths are as they were when an entry was
written: before 2026-11-28 the test inputs (Spike, Lib, Classes, Numbers,
Collections, Regress, Edge, EdgeClosures, Unsupported) lived in `Examples/`
and the explorer in `Explore/` (`lake exe explore`); see the "Layout" entry.

- **The repository did not check out cleanly on macOS (2026-12-09).** Four
  tracked paths differed only in case: `Fixtures/PyClash/HTTPUtil.lean` and
  `HttpUtil.lean`, and audit probes in `audit/go`, `audit/py` and `audit/rs`.
  On a case-insensitive file system git writes both to one file, so a fresh
  clone showed four files as modified, and `bin/test --stamp`, which refuses
  a dirty tree, could not stamp it. Fixtures/ModuleClash.lean had already met
  this and tested the case-only clash on module names alone; PyClash and the
  probes had not. The second module of each pair is now `Http_Util` /
  `Http_Server`: Python and Rust snake-case it to the same file, so the
  refusal they test still happens. Go lower-cases without snake-casing, so
  an underscore twin does not clash there; its probe (`Probe.Casea`,
  `CaseClash`) is removed. test.yml now fails a push whose tracked paths
  differ only in case (`git ls-files | sort -f | uniq -di`).

- **A README edit no longer invalidates the stamp (2026-12-09).** `bin/stamp
  tree` hashed all of HEAD but `.verified`, so any commit, a one-word doc fix
  included, made the 30-minute stamp stale and the per-push `test` check red
  until `bin/test --stamp` ran again. Over this release that cost several
  restarts: a README rewrite, a docs correction about what leanto reads, and
  a logo would each have needed one. The hash now also leaves out the prose
  no lane reads (`bin/stamp excluded`: the top-level documents, `docs/*.md`,
  `changes/*.md`, `docs/logo*.svg`). What stays in, and why: `docs/costs.md`
  (tests/perf/check_costs.py, costs.py and compare.py parse it), `templates/`
  (`leanto init` embeds its `.md` files), and everything under `tests/`. The
  documents that machines read (CHANGELOG, the version pins in README and the
  guides, the fragments) are checked on every push without a build
  (`bin/changelog`, `bin/bump-version --check`), so excluding them from the
  hash costs no check. `tests/stamp/run.sh`, run by test.yml, edits each kind
  of file in a throwaway worktree and asserts which edits move the hash. The
  cost: every stamp made before this change names a hash computed the old
  way, so the first stamp after it is a full run again. The trust model
  (CONTRIBUTING.md) is unchanged: a stamp is a claim by whoever ran the
  tests, and the nightly full run is the backstop.

- **`--leanto-path` writes a path relative to the lakefile (2026-12-09).**
  The checkout path was written verbatim, so a project set up from a local
  checkout built only where that absolute path existed. Lake resolves a
  relative `path = "…"` in `[[require]]` from the lakefile's own directory,
  whatever the working directory: checked with a two-package probe outside
  the repository (`app/logic` requiring `../../dep`; `lake update`, `lake
  build Logic`, and `lake -d app/logic build Logic` from the parent all
  succeed, and `Logic` evaluates `Dep`'s definition). So init writes the
  relative path (`../../leanto` for a checkout beside the project), and warns
  from both `leanto init` and init.sh about any absolute path in a lakefile
  (for example one an earlier run wrote). A lakefile that already requires
  leanto is never rewritten. On POSIX every checkout can be expressed
  relative to the lakefile, so an absolute path is written only by hand or
  by an older run. init.sh also resolved a relative `--leanto-path` against
  `logic/` rather than the directory the user ran it in; it is absolute
  before `leanto init` runs now. Tests: `tests/init/path.sh`. Not verified:
  Windows drive letters (no relative form across drives), and a checkout
  that reaches the host through a symlink in one component only (both paths
  are resolved physically before the relative one is computed).

- **Constants are functions in all six languages, computed at each call
  (2026-12-09).** Generated `Fixtures.Lib`'s `three : Nat := adder 1 2`:
  TypeScript `export function three(): bigint`, Python `def three() -> int`,
  Go `func Three() rt.Nat`, Java `public static BigInteger three()`, Rust
  `pub fn three() -> Nat`, and Ruby a `module_function` method `three` (called
  `Fixtures::Lib.three`, no parentheses). Each body rebuilds the value with
  the call to `adder` on every call. Ruby memoizes a zero-argument definition
  only when host code does not call it (`Leanto/Backend/Ruby.lean`, `memo`),
  so no host-callable constant is cached in any language. The committed ABI
  snapshots (`tests/abi/`) have no constant, so this was read from generated
  code. The call forms are in [guide.md](guide.md#constants).

- **Types with no constructors generated invalid code (2026-12-09).**
  `@[leanto] inductive Never : Type where` (and `Empty`, `PEmpty`, or a
  type that only appears inside another one: `Option Never` in a field,
  `List Empty`, `Except Empty Nat`) was lowered as an enum with no
  constructors, since `irCtors.all (·.fields.isEmpty)` holds vacuously. The
  outputs were invalid in every language: TypeScript `export type Never =
  ;`, Python `Literal[]`, Java, Go and Rust empty declarations that do not
  parse or compile, and an empty RBS enum for Ruby. Nothing caught it: no
  fixture used an empty type, and the snapshots and tests check only what
  the fixtures contain. Fixed in lowering, not in one backend: `ensureType`
  refuses any inductive with no constructors, with a located error naming
  it and what to use instead (`Unit`, or a type with a constructor). Every
  way it is reached is refused at the `@[leanto]` line that reaches it
  (`Fixtures/UnsupportedEmpty.lean`, `tests/errors/UnsupportedEmpty.txt`). A
  declared empty type that no exported function reaches still lowers to
  nothing, as before. `bin/gen-diff 7117b1bbe` is byte-identical: no
  existing module used an empty type.

- **Ordered maps grow as log n in all six languages, as costs.md says
  (2026-12-09).** Eight benchmarks now time `Std.TreeMap` (Fixtures/
  OrderedMapPerf.lean; tests/perf/benches.tsv, n = 2,000 to 16,000): builds
  by n inserts in sorted, reverse and pseudo-random key order
  (`tmapInsert*`), `getD` and `contains` on 2n keys, half absent (`tmapGet`,
  `tmapContains`), n erases in order (`tmapErase`), and one `toList` and one
  `foldl` pass (`tmapToList`, `tmapFold`). Each includes its build, which is
  O(n log n), so the exponents are a little above 1: compare.py fits 1.05 to
  1.28 in every language (Lean 1.12 to 1.15) and judged all eight "same", so
  no `tmap_*` cell changed. Seconds per call at n = 16,000 (Lean is
  interpreted, `lake env lean --run`, so only its growth compares):

  | benchmark | Lean | TS | Ruby | Python | Java | Go | Rust |
  |---|---|---|---|---|---|---|---|
  | `tmapInsertSorted` | 0.169 | 0.0065 | 0.285 | 0.179 | 0.0025 | 0.0174 | 0.0142 |
  | `tmapInsertReverse` | 0.154 | 0.0064 | 0.319 | 0.175 | 0.0029 | 0.0175 | 0.0140 |
  | `tmapInsertRandom` | 0.121 | 0.0082 | 0.310 | 0.177 | 0.0044 | 0.0185 | 0.0145 |
  | `tmapGet` | 0.261 | 0.0147 | 0.520 | 0.207 | 0.0061 | 0.0217 | 0.0156 |
  | `tmapContains` | 0.255 | 0.0148 | 0.506 | 0.203 | 0.0061 | 0.0218 | 0.0153 |
  | `tmapErase` | 0.259 | 0.0134 | 0.480 | 0.295 | 0.0050 | 0.0288 | 0.0242 |
  | `tmapToList` | 0.172 | 0.0088 | 0.287 | 0.184 | 0.0029 | 0.0187 | 0.0144 |
  | `tmapFold` | 0.173 | 0.0103 | 0.296 | 0.188 | 0.0033 | 0.0184 | 0.0145 |

  Not measured: `tmap_min_key`/`tmap_max_key`, `tmap_of_list` (its build uses
  `insert`, not `ofList`), `filter`/`all`/`any`, `size`/`isEmpty`, `empty`.
  The new names are replayed in tests/vectors/Cases.lean, which
  check_costs.py requires of every benchmark; that changed `cases.json`'s
  line in tests/vectors/SHA256SUMS (the checksum of Lean's output moved).
- **0.5.0's npm job failed on a path, and the package was published by
  hand (2026-12-09).** `release.yml` ran `npm publish "dist/leanto-runtime-
  0.5.0.tgz"`. npm reads a spec without a leading `./` that is not an
  existing registry name as a GitHub `owner/repo` shorthand, so it ran `git
  ls-remote ssh://git@github.com/dist/leanto-runtime-0.5.0.tgz.git` and died
  with "Permission denied (publickey)" (exit 128) before authenticating
  at all. So Trusted Publishing was never exercised, and what it does when
  the Trusted Publisher connection is missing or wrong is still unknown.
  Reproduced locally with `npm publish --dry-run` against the released
  tarball: the bare path fails identically, `./dist/...` reaches a normal
  publish. Every other job (the three binaries, `publish`, the Go tag)
  succeeded, so the GitHub release and `runtime/go/v0.5.0` were live and only
  npm was missing; generated code requires the runtime of exactly its own
  version, so a project using the `@leanto/runtime` package could not
  install 0.5.0 meanwhile (the release tarball URL worked). Fixed by
  publishing the release's own tarball by hand (SHA256 checked against the
  release's `SHA256SUMS`; `npm publish ./dist/leanto-runtime-0.5.0.tgz
  --access public` with a token, no `--provenance`, which needs the OIDC
  token only CI has). npm showed it about 3 minutes after the command
  printed `+ @leanto/runtime@0.5.0` (a per-version GET returned 404 until
  then; `npm view` and a fresh install agreed once it appeared). A clean
  `npm install @leanto/runtime@0.5.0` prints `VERSION 0.5.0`.
  Consequences: (1) 0.5.0 has no provenance attestation, and neither has
  0.4.0 (its registry record has no `dist.attestations`), so the docs'
  "published with provenance at every release since 0.4.0" was never true
  and is reworded; (2) `release.yml` now publishes `"./$tgz"`; (3) the
  `release` rehearsal job in `slow.yml` runs the same `npm publish` form as a
  `--dry-run` (without auth or provenance), so a path or packaging error
  fails the weekly rehearsal, not the release. How the preflight missed it:
  the npm job was read for its auth, not run; nothing ran the publish
  command's shape until the tag. The next release is the first real test of
  Trusted Publishing.

- **Rust's `Float.sqrt` of a negative number gave the x86-64 default NaN,
  not Lean's NaN: the NaN check around `sqrt` was optimised away (2026-12-08).**
  The fuzzer's `floatProbe` failed on x86-64 CI only: `sqrt` of a negative
  input came out as 0xfff8000000000000, Lean's answer is 0x7ff8000000000000.
  `sqrtsd` of a negative number returns the "default NaN", whose sign bit is
  set on x86-64. The runtime normalised it with `canon`, which tested
  `r.is_nan()` and returned the constant. For `sqrt`, rustc 1.99 (LLVM, at
  opt-level 1 and 3) removed that branch: the x86-64 assembly of
  `fixtures::rt::float_sqrt` was a bare `sqrtsd %xmm0,%xmm0; retq`, and the
  fuzz driver's `float_probe` stored that result straight into its `sqrt`
  field. A constant argument was not affected (`case% sqrt (-1.0)` passes:
  the compiler folds it), which is why the replayed cases passed. The other
  Rust `canon` sites kept their NaN test in the x86-64 asm (`add`, `sub`,
  `mul`, `div`, `neg`, `abs`, `floor`, `ceil`, `round`, `pow`, and `min`/`max`
  by their own branches); the same minimal `canon` shape compiled to a bare
  `fsqrt` on aarch64 too, but there the default NaN is positive, so
  it did not show. Only x86-64 CI sees it, and the fuzz lane is where.
  The fix: `canon` tests the bits (`(bits & 0x7fff…) > 0x7ff0…`), an
  integer compare the optimiser keeps (checked in the x86-64 and aarch64 asm
  at opt-level 1 and 3). Regression: `Fixtures/Replay/Float.lean` (literal
  cases, all six languages) and `tests/rs/tests/float_nan.rs` (runtime values
  read from `tests/vectors/floatnan.json`, Lean's results). Audit: Go's
  `floatCanon` keeps its NaN branch on amd64 (`SQRTSD`, `UCOMISD` with
  `JPC`, then the constant); Java's `canonNaN`, TypeScript's `canon`, Python's
  `_canon` and Ruby's `canon` are NaN checks returning a constant
  (`Double.NaN`, `math.nan`, `Float::NAN` all have bits 0x7ff8…), and their
  `toBits` encodings are raw, so each relies on its operations' check; no
  change, as CI's other five languages passed the same fuzz cases on x86-64.
- **The release path is rehearsable, and `v0.4.0`'s Java runtime cannot be
  installed from JitPack (2026-12-08).** `bin/verify-release <version>`
  installs a published release in every language, from its tag (docs/releasing.md,
  step 8); `slow.yml`'s `release` job runs `bin/release` on a fresh runner
  with no tag and checks what it packs; `verify-release.yml` runs the
  install after a release, by hand. Run against 0.4.0 in the dev image
  (`bin/dev bin/verify-release 0.4.0 --strict`): the binary (checksum,
  `leanto --version`), TypeScript (the tarball and `@leanto/runtime` on npm),
  Go (`runtime/go/v0.4.0`), Rust, Python, Ruby and the Lake host project all
  print `0.4.0`. Java failed: JitPack has no `leanto-v0.4.0.pom`, because its
  build of `v0.4.0` failed: `maven-compiler-plugin` 3.1, the default JitPack
  resolves, targets source 5, which JDK 21 rejects. That is a defect of the
  0.4.0 pom, not of the install. Commit 4d930fbcc (after 0.4.0) pins the
  plugin, so `main` should build on JitPack's JDK 21; not confirmed on
  JitPack here (no tag, and no Maven in the dev image). A failed JitPack
  build is cached, so 0.4.0's Java runtime will not install from JitPack;
  the fix needs a new tag, not a moved one. Open: the docs give the install
  coordinates `com.github.jordw:leanto:v<v>`, while the pom says
  `com.github.jordw.leanto:leanto-runtime` (an older entry in this file
  records that JitPack's module form); which one JitPack serves for a built
  tag is not yet tested, since 0.4.0 never built.
  Also: the dev image sets `GOPROXY=off` and `GOFLAGS=-mod=mod`, so a Go
  install inside it needs the defaults restored (`verify-release` does).
- **Two breaking changes to Rust host code passed every test (2026-12-08).**
  0.4.0 made `&T`/`&str` borrowing of read-only parameters the default, and
  the next minor version made it opt-in again. Each changed what host code
  calls, and nothing flagged either: the tests regenerate their own host code,
  so they followed the change silently, and only a diff of generated code
  (`bin/gen-diff`) showed it. `tests/abi/` now snapshots the public API that
  generated code shows host code (four modules, six languages, Rust by value
  and with `--borrow-params`), compared by the build lane, so such a change is
  a reviewed diff. The snapshot is read from generated code, not the Core IR,
  because the backend chooses the Rust ABI. Its extraction uses each
  language's printer where one is exact (`tsc --declaration`, `javac
  -Xprint`, the RBS the generator writes) and small printers elsewhere. Three
  things the first draft got wrong: `javac -Xprint` wraps long declarations
  onto continuation lines; `tsc`'s declarations keep docstrings that cite
  Lean's line numbers, so an edit above a function changed its snapshot until
  comments were removed; and the RBS the generator writes has no parameter
  names, so a renamed Ruby parameter did not show until the names came from
  Ruby's `Method#parameters` on the loaded module. Not covered: the runtimes, the `Lean` helper modules
  (`lean`, `Lean`), and any module beyond the four. Open: the generated Rust
  crate exposes `pub mod lean` and `pub mod rt` (`src/lib.rs`), so those are
  public to host code though outside the snapshot; whether that is intended is
  a question for the Rust backend.
- **Ordered maps (`Std.TreeMap`, `Std.TreeSet`): implemented (2026-12-08).**
  The design above, built in all six languages (docs/design.md §3.3.1):
  `Ty.tmap`, `tmap_*` primitives (Leanto/Lower/Prims.lean `orderedPrims`,
  `lowerOrderedPrim`), a persistent AVL tree per runtime (`treeMapOf`,
  `TreeMap` in Java, `rt::TreeMap` in Rust, `rt.TreeMap` in Go, …), and the
  key-ordered JSON with strictly increasing keys on decode (Lean's
  `EncodeJson`/`DecodeJson` too). Things learned on the way:
  - `Std.TreeMap` has no default `Ord` for pairs (`Ord (Nat × Nat)` fails
    to synthesize), and a user's `TreeMap (Nat × Nat) V` without an explicit
    comparator is a Lean elaboration error, not a leanto one; a `#guard_msgs`
    for pair keys must give `lexOrd.compare`.
  - The comparator is an `autoParam (α → α → Ordering) _` in an explicit
    `ofList cmp` argument, not a bare function type: the skip test must strip
    `autoParam` (Expr.lean `lowerOrderedPrim`).
  - Lowering reached the library definitions of `TreeMap.size` and friends
    (`unsupported type β k`, from `DTreeMap`'s dependent value type): every
    operation is a primitive, and a `for` loop over a map lowers to a loop over
    `toList` (Do.lean `classifyCollection`).
  - `m[k]!` lowers to `Std.TreeMap.get!`, which is not a primitive: rejected in
    v1 (its panic text is Lean's library text, which leanto would have to copy).
  - Lean's `TreeMap` values that are `Option` or `Unit` share a `null` with
    the absent key in TypeScript, Python and Ruby, so they are refused.
  - Rust: `clippy::redundant_clone` in the runtime's own tree code counts
    against tests/rs/redundant-clones (two `left.clone().expect(…)`: a move).
  - Java: `TreeMap.get` returns `V` or `null`, and a Lean `Option` is
    `Optional`, so `tmap_get`/`min_key`/`max_key` wrap `Optional.ofNullable`.
  Open: `==` (`TreeMap.beq`), `union`/`inter`/`diff`, `alter`/`modify`,
  `insertIfNew`, `insertMany`, `toArray`, `keysArray`, `get!`, pair/option/list
  keys (each needs its Lean order tested before a host copies it), and
  performance: the tree is O(log n) per update as Lean is, but its constants
  are not measured yet (`tests/perf`, `Fixtures/Perf.lean`, not added).

- **Ordered maps (`Std.TreeMap`, `Std.TreeSet`): design (2026-12-08).**
  The fix for the iteration-order gap in docs/limitations.md. Checked in Lean
  4.36 (`lean` in the dev image, scratch files outside the repository):
  `TreeMap α β cmp` takes its comparator as a parameter of the type, and the
  default is `@compare K inst` (`TreeMap String Nat` is
  `TreeMap String Nat (@compare String String.instOrd)`), so a comparator
  is checkable from the type. Core has `Ord` for `Nat`, `Int`, `String`,
  `Char`, `Bool` and `UIntN` (`instOrdNat`, `String.instOrd`, `instOrdChar`,
  `instOrdBool`, `UInt8.instOrd`, …), `Option` and `List`, but no `Ord` for
  pairs (`Ord (Nat × String)` fails to synthesize), so a pair key needs an
  explicit comparator; v1 rejects those. Orders observed by `#eval`:
  `compare "" "a"` is `lt`; `compare "é" "z"` is `gt`; `compare "😀" ""`
  is `gt` (code points: U+1F600 above U+E000, where UTF-16 says the
  reverse); `compare "ab" "a"` is `gt`; `compare (-3 : Int) 2` is `lt`;
  `compare false true` is `lt`; `compare (some 1) none` is `gt`;
  `compare [1,2] [1,2,3]` is `lt`; `ofList` keeps the last of two equal
  keys; `TreeMap` `==` compares contents. The library has `TreeMap.forIn`,
  `foldl`, `keys`, `values`, `keysArray`, `minKey?`/`maxKey?`,
  `minEntry?`/`maxEntry?`, but no `TreeMap.fold`, `min?`, `max?`, and no
  `TreeSet.keys`; `m[k]?`, `m[k]!` and `k ∈ m` elaborate. Lowering today
  reaches the library definitions (`unsupported type β k`, from
  `DTreeMap`'s dependent value type), so every operation must be a
  primitive. The design is docs/design.md §3.3.1: a persistent AVL tree in
  all six runtimes (O(log n) per update, shared or not, as in Lean),
  primitives `tmap_*`, JSON as key-ordered pairs with strictly increasing
  keys checked on decode. Open: `==` for non-scalar values, pairs and
  options as keys (both need their orders tested first), and whether Lean's
  `TreeMap` iteration order matches `compare` on every host for `UInt64`
  values above 2^63 (Java's `long`; tested in the fixture).

- **`bin/dev`'s Lake cache volume broke CI and the release, and was not
  needed: removed (2026-12-08).** Since 7eaad9fcb, `bin/dev` mounted a
  named volume over `/work/.lake` and `/work/dev/.lake`, so Lake's output
  went to the volume, not the checkout. Everything inside one container
  still agreed (so `bin/test --stamp` passed), but every step that reads
  `.lake` from the host broke: `slow.yml`'s build job failed packing its
  artifact (`tar: .lake/vectors.key: Cannot stat`, run 48113635715) and
  its lanes would have unpacked into a directory the volume then hid; and
  `bin/release` checked `--version` on the volume's binary (0.5.0) but
  copied the checkout's (a stale 0.4.0 here), so a local release would have
  packed 0.4.0 under the name 0.5.0, and the release workflow's fresh
  runner would have failed at the `cp`. The volume's premise, that the
  session disk loses `.lake` when the machine sleeps or restarts, did not
  hold here: the checkout's own 17G `.lake` survived every sleep and was
  carried into new sessions from their clean point. The volume only kept a
  second (and third: one per checkout path, plus the original shared one)
  copy, about 31G on a disk at 89%. `bin/dev` is back to its 0.4.0 form;
  `bin/release` now checks that the binary it packs is byte-identical to
  the one Lake built (`cmp`, in the container) and still reports the
  version after `strip`. Not reproduced: whatever cold rebuild motivated
  the volume.

- **Java's `==` on a boxed `Double` is reference equality: a collection's
  `BEq` on `Float` must unbox (2026-12-08).** `float_eq` in the Java
  backend printed `a == b` straight from `expr`, so inside a generic
  `BEq` lambda — printed with the boxed element type (`new Lean.BEq<>
  ((Double a, Double b) -> a == b)`) — `==` compared references, not
  values. Every Java `Double` is a fresh reference, so `[0.0].contains
  (-0.0)` was `false` (Lean: `true`), `[0.0, 0.0].count (-0.0)` was `0`
  (Lean: `2`), `[-0.0, 1.0].erase 0.0` left the `-0.0` (Lean: `[1.0]`),
  `[0.0, -0.0, nan, nan].eraseDups` kept both zeros (Lean: `[0.0, nan,
  nan]`), and `[nan] == [nan]` was `true` (Lean: `false`). Every #eval
  above is Lean's, and TS/Python matched Lean where Java did not. No
  fixture had a `Float` inside a collection (the Float suite compares
  scalars, whose operands are primitive `double`s), so the bug never
  surfaced. The fix is the same pattern the IntN/UInt comparisons use,
  `unboxed a "double" .float`: a primitive operand stays bare, a boxed
  one prints `(double) a`, and `(double) a == (double) b` is a value
  comparison. Nice confirmation: the java lane's Error Prone *rejects*
  the buggy output (`[BoxedPrimitiveEquality]`), because its `Objects.
  equals` suggestion would be wrong for `Float` anyway (NaN). New
  regression: `Fixtures/FloatColl` + `Fixtures/Replay/FloatColl`
  (List/Array/Option `==`, `contains`, `count`, `erase`, `eraseDups` on
  `0.0`/`-0.0`/`NaN` and a one-value-two-boxes pair, `third`/`twoSixths`),
  plus a `Float`-in-a-list shape in the fuzz probe (`FloatOut` gains
  `listEq`/`contains`/`count`/`erase`/`dups`). The java lane failed the
  new replay (compile, in the generated code) before the one-line fix and
  passes after.

- **Docker named volumes are machine-global: `bin/dev`'s cache volume is
  now keyed by the checkout path (2026-12-08).** `bin/dev` persisted the
  Lake build output in one named volume, `leanto-lake-build`, for every
  checkout on the machine, so a clone or a `bin/gen-diff <rev>` worktree
  saw the canonical checkout's `.lake` mounted over their own: the
  worktree's copied `.lake` (bin/gen-diff copies it so only what differs
  rebuilds) was shadowed, concurrent checkouts thrashed one cache, and a
  marker written into the volume was visible from an unrelated worktree.
  Worse for correctness, not just isolation: the compiled `leanto` in the
  shared volume embeds the runtimes via `include_str`, so a `bin/gen-diff
  557b20b6a` run generated a tree carrying the *current* checkout's
  `runtime.ts` bytes (its `floatPow`) — the worktree's generation silently
  used the canonical checkout's build, not the revision's. A cache volume
  must therefore be keyed by checkout path: `bin/dev` now names it
  `leanto-lake-build-<cksum of the checkout path>` (an exact
  `LEANTO_DEV_CACHE_VOLUME` still names a deliberate shared cache, and
  empty still disables it). The first build after the change uses a new,
  empty volume (a cold build). The old volumes are left in place.
  A new named volume starts root-owned (nothing in the image seeds its
  mount point), and the build runs as the host user, so the first cold
  build died with "Permission denied" on `/work/.lake`; `bin/dev` now
  creates a missing volume itself and gives it to the host user once.

- **VERINA corpus rerun after the Float fix: 167/170 lowered, 164/164
  runnable tasks behaviour-correct (2026-12-08).** `bin/corpus` at commit
  f9ac63179 (2 cores, default `--jobs 2`, no lean `--run` aborts on this
  7-GiB machine): **167/170 lowered (98.2%)**, the harness can build and
  run 164, and all 164 reproduce Lean in every language (0 behaviour
  mismatches, 963 test cases). That reconciles the docs, which had drifted
  (corpus/REPORT.md said 164 lowered / 161 correct from b53203d8 and
  "Float is not supported", while README said 162 and docs/limitations.md
  said 166/170): the mapsinks change already added verina_advanced_29
  (162/162 runnable), and the Float task work landed verina_basic_25
  (`sumAndAverage`) and verina_basic_63 (`has_close_elements`), the last
  two Float-blocked tasks — both now lower and pass in all six languages,
  with their Lean-computed vectors committed for the first time
  (`corpus/vectors/verina_basic_25.json`, `verina_basic_63.json`, Floats
  as their IEEE-754 bits). The commit that let them through is 2b7ac10f8
  ("Corpus: the two Float tasks lower…", cherry-picked from calm-fox
  ae4b48674): it added the missing `Corpus.Enc Float` instance (the
  vectors' previous error was `synthInstanceFailed` — Lean could not
  encode a `Float` result) and the harness' Float-bits decode, but
  deliberately left results.json and the two vector jsons for "a fresh
  corpus regeneration"; this run is that regeneration. Only 3 tasks stay
  unlowered, all order-dependent table output: verina_advanced_35,
  verina_advanced_55, verina_basic_22 (`toList`/folds of
  `Std.HashMap`/`HashSet`). The report's per-language numbers (164 / 0 / 6
  skip) are the same in every language; the skips are the 3
  lowered-but-not-runnable (verina_advanced_10, verina_basic_70,
  verina_basic_104: no Lean results because the vectors cannot encode a
  function or a user structure) plus the same 3 counted in each
  language's "not run". Also updated the number-quoting docs (README
  "162 programs", docs/limitations.md "166 of 170", the mapsinks
  changelog fragment) to 164/167.

- **`Float.pow`'s `±1` special values were wrong in two runtimes, fixed;
  and `pow`'s portability caveat documented (2026-12-08).** Lean's
  `Float.pow` is its C runtime's `pow`, whose special values are
  `pow 1 nan = 1`, `pow (-1) nan = NaN`, `pow (±1) (±inf) = 1` (each
  `#eval`ed before being committed). TypeScript's and Java's wrappers had
  one over-broad special case: `(x == ±1 && (y == ±inf || nan)) -> 1`, so
  `pow (-1) nan` returned `1` instead of `NaN` (`Math.pow(-1, NaN)` and
  `Math.pow(-1.0, Double.NaN)` already return `NaN`, so falling through is
  the fix). The special case is now `x = 1` with a non-finite `y`
  (JS/Java's `Math.pow(1, NaN)` is `NaN` where C gives `1`), plus
  `x = -1` with a `±Inf` `y`. Cases `pow (-1.0) nan`, `pow (-1.0) inf`,
  `pow (-1.0) (-inf)` added to `Fixtures/Replay/Float.lean`; Go, Python,
  Ruby and Rust never had the bug (they leave `pow` to the host: Go's
  `math.Pow` and the other runtimes' libm `powf`/`**`/`math.pow`). To say
  the other runtimes need no change I checked each one's special values, and
  none special-cases `x = -1`.
  **The pow caveat, stated where users see it.** `pow` follows the host's
  `pow` (libm where there is one) and is *not* bit-identical across
  platforms: Go's `math.Pow` is its own software implementation that
  disagrees with glibc's libm at the last ulp on ~0.15% of random inputs (3
  of 2000 at seed 12; the other five languages call libm and agreed on
  10,000 cases). So "edge for edge" in the user docs now says exactly that:
  `Float`'s edges (NaN, ±Inf, ±0, ties-to-even rounding, division by zero,
  `toString`, truncation) are reproduced, and `pow`'s reproducible cases
  (special values, negative base with non-integral exponent, overflow
  boundary, ±0/±Inf signs) are pinned by the replay suite, but `pow`'s low
  bits can differ between hosts. `pow` stays supported; it is not rejected.
  This corrects an earlier claim in this log (the pow note under the Float
  spike) only in the sense that the *docs* overclaimed: the design never
  promised bit-exact `pow`, and the probe keeps it out of scope.

- **Dogfooding Float and IntN in Examples, 2026-12-08.** The user-facing
  examples now prove the Float / signed fixed-width features in realistic
  money and validator code, so the features are validated where a host would
  actually use them, not just in `Fixtures/Replay`. `Examples/Money` added a
  whole-cent `roundCents` (a Float → `Int64`), currency conversion at a
  `Float` rate, a percentage (interest/discount) path, a wrapping `Int64`
  cents ledger, and truncating period splits; `Examples/Validators` added
  fixed-width integer fields: `fitsI8/16/32` fits-checks, signed decimal
  `parseI8/16/32` that reject on overflow, `floatToI32`, and the 8-bit
  length/checksum bytes of a frame. Two semantics were worth `#eval`ing
  rather than assuming:
  1. **`Float.round` is C's `round`, ties half-away-from-zero, NOT banker's
     (ties-to-even).** `#eval Float.round 2.5 = 3`, `round 124.5 = 125`,
     `round (-123.5) = -124`. A developer reaching for "round to the nearest
     cent" and expecting banker's rounding is wrong; the docstring on
     `roundCents` says this explicitly (the `apps/billing` app implements
     banker's rounding by hand when it needs it).
  2. **`Float.toString` (C `%f`, 6 decimals) does not round-trip a `Float`**
     — `5e-324` prints `0.000000` and `1e300` cannot be reconstructed from
     its `%f` string — so the conformance vectors carry each Float's IEEE-754
     *bits* (as decimal, §3.5) and each language test rebuilds the double
     through its runtime's `floatFromBits`/`float_of_bits`/`FloatOfBits`/
     `f64_from_bits`/`floatFromBits`. Without that, a test that feeds the
     printed value back would compare `round(0.0)` (0) with Lean's
     `round(5e-324)` (also 0) and pass only by luck.
  The `Int8/16/32` fits-check is the narrow-then-widen round trip
  (`v.toInt8.toInt64 == v`): truncating then sign-extending recovers `v` only
  when it never left the range (`(128 : Int64).toInt8.toInt64 = -128`,
  `(-129)… = 127`, `Int64.min… = 0`), so it is exactly an overflow guard and
  replaces an explicit bounds test. `ledgerBalance` demonstrates Int64
  wrapping (`Int64.maxValue + 1 = Int64.minValue`) and `splitCharge` /
  `chargeRemainder` the IntN truncating `/ %` (`-7 / 2 = -3`, `-7 % 2 = -1`)
  as a real period-split, not a fixture case. Expected values all come from
  Lean's own runs (tests/vectors/Money.lean, tests/vectors/Validators.lean),
  replayed in all six languages; the Rust lane additionally generates
  `Examples.Money` and `Examples.Validators` under both the by-value default
  and `--borrow-params` and lints both, proving the examples hold under
  either readonly-parameter ABI.

- **Rust read-only-parameter borrowing made opt-in, 2026-12-08.** The Rust
  backend borrowed read-only parameters (`&T`; `&str` for `String`, per
  `borrowedParams`, Backend/Rust.lean) by default — a generated-ABI change a
  downstream host written for the by-value convention finds breaking, and the
  decision was neither toggleable nor visible in the IR. Now `leanto gen
  --to rs` emits every parameter by value (leanto's own calling convention,
  the exact by-value ABI), and `--borrow-params` opts into borrowing; the
  decision is a single `generate` flag (`borrow`), global, and carried in
  `Ctx.borrowed`/`refParams`/`refLocals`. The repository's own Rust tests and
  host code opt in, so `bin/gen-diff main` is byte-identical (888 files); the
  rs lane pins both forms (tests/lanes/rs.sh + Fixtures/BorrowRegress.lean):
  the by-value default has no `&`-parameters, `--borrow-params` adds them, and
  both compile and lint clean. **A defensive guard for the borrow-vs-move
  class (Rust `E0505`, a borrow that outlives a move of the same value):** a
  borrowed parameter is `pinned` in `fnDecl`'s `liveBlock`, both `&T`
  (`refLocals`, already pinned) and `&str` (`refParams`, newly), so `movable`
  never emits a move for one. Read-only params are never moved anyway (the
  analysis's whole point), so the guard is byte-neutral; I could not reproduce
  the downstream `RwPolicy.Pool.wantWarm` E0505 — every candidate shape I
  built (a mutating receiver and a move in one tuple, an in-place update then
  a move, `&str` reuse behind `&`, a closure capture with a value-position
  inner read, a loop rebuilding a borrowed param) compiled cleanly, because
  the generator emits a clone on the earlier occurrence and moves only the
  last, in-place receiver borrows are call-scoped, and `&T`/`&str` param reads
  are always cloned rather than moved. The downstream module is not in this
  tree, so the fix here is the class-level guard plus the regression fixture,
  not a proof that `wantWarm` itself now compiles.

- **Signed fixed-width integers (`Int8`..`Int64`, `ISize`), 2026-12-08.**
  Added as a first-class `Ty.sint bits` alongside `UIntN`, deriving each
  semantics from Lean by `#eval` rather than trusting the source docs
  (`Int8.mod 4 0 = 4`, the dividend, per `#eval`; `Int8.div 5 0 = 0`). The
  `/` `%` are `BitVec.sdiv`/`srem`, i.e. **truncating** (C), NOT the
  Euclidean `Int.ediv`/`emod`: `-7 / 2 = -3`, `-7 % 2 = -1` — a reader of
  the Float work's §3.4 bullet on `Int` could wrongly assume the same.
  `min / -1` wraps to `min` (with the dividend `0` for `%`). Shifts move by
  the RHS's
  `b.smod bits` interpreted as a `Nat` then modulo `bits`: for `Int8`,
  `1 <<< (-1)` = `1 <<< 7` = `-128`. `IntN.toNat` is `toNatClampNeg` (negs
  -> 0; there is no `Int8.toNat` in the toolchain). The toolchain really
  ships `Int8..Int64` **and `ISize`** (over `USize`, 64-bit here).
  `Float.toIntN` saturates (truncate toward zero, `NaN`->0, clamp to the
  range), so unlike `UIntN`'s wrap it needs guards at Int64: Java's existing
  `floatToInt` used `1L << 63` for `bits 64`, which overflows to `Long.MIN`
  and clamped everything (now fixable only because the conversion was
  rejected before). Rust's `checked_rem` is `None` for `min % -1` too, not
  just `% 0`. Two host lint traps: Ruby and Python bind `+` tighter than
  `&`, so the width-wrap operand needs parens, and Error Prone rejects the
  inline `(long)(byte)(x)` casts on a simple operand (use a runtime
  `sintSignExtend`). Verified by the replayed `Fixtures/Replay/IntN` suite
  (240 cases across the six languages) and `bin/fuzz --kinds sint` (6400
  cases x 6: 0 divergences).
- **The Float review fixes, found by differential testing (2026-12-08).** An
  independent review of the Float work (a sibling's fork) found five real
  divergences from Lean, all confirmed by `#eval` on this machine:
  1. **Lean canonicalises every NaN** to 0x7ff8000000000000, including at
     `Float.ofBits` — `(Float.toBits (Float.ofBits 0xFFF8000000000001))` is
     0x7ff8… . The runtimes canonicalised only add/sub/mul/div/neg (and
     min/max in rb/py/rs), so a payload from JSON or `ofBits` leaked through
     `sqrt`/`floor`/`round`/`abs`/`toBits` (and min/max in ts/go/java) in all
     six languages. Fix: canonicalise at decode (the codecs, matching Lean's
     `DecodeJson`, which goes through `Float.ofBits`), in `float_of_bits`,
     and in the wrappers of sqrt/floor/ceil/round/abs/min/max/pow (the hosts'
     `Math.*` methods keep an operand's payload on some platforms).
  2. **`Float.pow` of a negative base with a non-integral exponent** is NaN
     in Lean; Python's `math.pow` raises ValueError and Ruby's `**` raises
     RangeError (a Complex). Python's raise set is a negative *finite* base
     with a non-integral exponent (`math.pow(-Inf, 0.5)` is +Inf, `-0.0` is
     handled by the `x == 0 ∧ y < 0` guard — which was also wrong for
     `-0.0` with a non-integral negative `y`, giving -Inf where C gives
     +Inf); Ruby raises for a negative base with any non-integral or NaN
     exponent, so Ruby's wrapper pre-computes the C answers (`±0`/`±Inf` by
     the exponent's sign when `x = -Inf`; NaN otherwise) and rescues any
     other RangeError as NaN.
  3. **Ruby's `float_of_nat`/`float_of_int` boundary**: the wrapper returned
     `∞` for `n > Float::MAX`, but Lean's correctly rounded conversion gives
     `Float::MAX` up to the midpoint `2^1024 - 2^970` (ties to even); Ruby's
     own `Integer#to_f` is correct there and warns only past `2^1024`. The
     guard's only remaining job is avoiding the Ruby 3.4 “Integer out of
     Float range” warning at the true overflow.
  4. **`Float.toInt8`..`toInt64` lowered silently** to a foreign struct
     `{toUInt16: UInt16}` (this toolchain's `Int8`.. are structures over
     `UInt8`..): TypeScript did not compile, Python/Ruby ran with a plain
     int. They are rejected with a located error, and the `Int8`..`Int64`/
     `ISize` types too (like `Float32`).
  5. **The shared `Common.constPrimTy` had no float rows**, so Rust's
     `primTy` typed `float_eq`/`float_to_string`/`float_to_uint*`/
     `float_to_bits` as `.float` (the `t0` fallback) — the exact drift the
     one-table design exists to rule out. All float prims now classify.
  The fuzz protocol's Float inputs were raw `Float` values built by
  `Float.ofBits`, which canonicalised a NaN before the input was recorded, so
  the whole suite was blind to payloads; the probe now carries the raw
  `UInt64` bits and builds the Floats itself, and the replay suite covers the
  ​`0xFFF8000000000001` payload family (`bits` of every op on it = canonical).
  **`pow` was added to the differential probe and then removed**: Lean's
  `Float.pow` is its C runtime's `pow` (libm), and Go's `math.Pow` is its own
  software implementation that disagrees with libm at the last ulp on ~0.15%
  of random inputs (3 of 2000 at seed 12 — the other five languages call
  libm and matched at 10,000 cases, 0 divergences). No host can be bit-locked
  to glibc's pow, so bit-exact `pow` is out of the probe's scope (as in the
  original design); its reproducible semantics (NaN for negative base and
  non-integral exponent, ±0/±Inf signs, the overflow boundary) stay in the
  replay suite.

- **One primitive-result-type classification for Go and Rust (2026-12-07).**
  `Leanto/Backend/Common.lean` now owns the *arg-dependent* primitive-result
  rules too, not just the constant ones (`constPrimTy`): `primRule` maps each
  op (`list_foldl`, `list_zip*`, `prod_fst/snd`, `map_*`, `option_*`, `panic`,
  `&keep`/`&try`/`&lam`, and the Go-only `go_value`/`go_err`/`array_to_list*`,
  plus the always-`none` `list_nil` group) to a `PrimRule` (arg/elem/fn-ret/
  option/list/prod/map shapes, with the ≤-arity fallbacks — `list_cons`'s
  untyped `[]` tail, `list_append`'s, `option_get_d`'s empty default,
  `list_head_d`'s, the foldl family), and one `primRuleTy` interprets it. Each
  backend only supplies its argument typing (Go's pure `synth`; Rust's
  `typeOf`, run over every argument up front and looked up by position —
  `typeOf` has no state effects, so eager is safe). A pure refactor:
  byte-identical (`bin/gen-diff 9046a3106`), `bin/test --lang go,rs` passes.
  **Trap**: `&lam`'s lambda is argument *1* (argument 0 is the capture-prefix
  string literal), and Rust's `list_cons` falls back to `list` of the head's
  type when the tail is an untyped `[]`; both were easy to get wrong when
  folding the tables into one, and both change generated output.
- **`toList` under `contains`/`elem` was not order-free for non-value elements (2026-12-07).**
  The `verina_advanced_29` claim was almost true: `freq.toList.any` lowers (its
  collection is a plain-prim sink), but `m.toList.contains`/`List.elem` over a
  pair or structure element did not — `List.contains`/`List.elem` have a typed
  primitive only for `Nat`/`Int`/`String`/`Char`/`Bool` elements, and for a tuple
  they fell back to the compiled Lean definition (`call List.elem`), whose
  `applyConst` lowered the collection normally and so hit the `Std.HashMap.toList`
  rejection even though membership is order-blind. The order-blind sink analysis
  (`orderBlindSinks`) already named the collection's argument position; the generic
  call path now runs `orderFreeSinkPos?` and lowers that argument as an order-free
  `iterOps` primitive (`map_to_list`, `map_keys`, …) before falling back to the
  compiled definition. The `verina_advanced_35/55`, `verina_basic_22` rejections
  stay: their `toList` results reach `find?`, `foldl`, `filter`-to-a-list and
  `mergeSort`-to-an-array, whose values do observe order. `mapSinks`
  (`Fixtures/Collections.lean`) replays `any`/`all`/`length`/`contains` over
  `HashMap.toList` (pairs) in all six languages; corpus: `verina_advanced_29`
  lowers and reproduces Lean in all six (162/162 runnable behaviour-correct, up
  from 161). Bonus: the Rust redundant-clone ratchet had silently drifted
  72 → 36 since the frontend cutover (a plain run only reports "fewer than max");
  `bin/test --update` recorded it.

- **`Float` (IEEE-754 binary64) supported end to end (2026-12-07).** One of
  the two remaining corpus gaps (verina_basic_25, verina_basic_63). IR has a
  `.float` type and `float_*` primitives (Leanto/Lower/Prims.lean); a `Float`
  in JSON is its bits as `"0x"` + 16 hex digits (docs/design.md §3.5), so
  values round-trip exactly in every language. What the differential tests
  against Lean's VM (a `FloatProbe` fuzz kind over random bit patterns:
  40,000+ cases × 6 languages, zero divergence) pinned down:
  - **`Float.toString` is C `%f`** (six decimals of the exact binary value,
    ties to even; `NaN`/`inf`/`-inf`/`-0.000000`), so `toFixed`/`%f`/Java's
    `Formatter`/etc. were not usable: the runtimes compute the exact decimal
    expansion (a value is `M·5^6·2^(E+6)`, an integer or `N/2^d`, both exact
    in the host's big integer; Rust uses `i128` plus decimal digit doubling).
  - **A NaN result is Lean's one canonical NaN** (`0x7ff8…`): every host
    flips or keeps the sign depending on the operation (`-NaN`, `nan / -0`),
    so the arithmetic runs through canonicalizing runtime wrappers
    (`floatAdd`..`floatDiv`, `floatNeg`).
  - **`Float.round` is C `round`** (half away from zero) and `|x| ≥ 2^52`
    returns `x` itself (`|x| + 0.5` rounds a ulp up); Ruby's `Float#round`
    returns an `Integer` (loses `-0.0`), Python's `/` and `math.pow` raise
    where C returns `±Inf`/`NaN`, Rust's `f64::min`/`max` ignore `NaN`,
    Java's `Math.pow(1, NaN)` is `NaN`, Go's `fmt %f` prints `+Inf`, and
    Ruby/Python/Java/Go/Rust conversions to `Float` of huge integers raise or
    warn where Lean gives `±Inf`.
  - **`Float.ofScientific`** (literals reach it through `OfScientific`/
    `OfNat`/`Float.ofNat`) lowers as a runtime primitive: the fast path
    (`m < 2^53 ∧ e ≤ 22`) is Lean's own arithmetic; the slow path
    (`m ≥ 2^53` or `e > 22`) is a correctly rounded decimal parse, which is
    what Lean's `Float.Model.ofScientific` specifies; the replay cases pin
    the slow path on `5e-324`, `1e300`, `2.5` and friends.
  - `Float.toInt8..toInt64` lower as primitives but their `IntN` result
    types are not an IR type yet (a located error; the signed fixed-width
    types would be the next step).
- **Replaced LCNF frontend with public `Lean.Meta`/`Expr` lowering (2026-12-07).**
  `Leanto/Lcnf.lean` and the old `Leanto/Lower/` (which depended on
  `Lean.Compiler.LCNF`, `toDecl`, early passes, and `stored` LCNF fallbacks)
  have been replaced by a zero-LCNF frontend in `Leanto/Lower.lean` and
  `Leanto/Lower/{Prims,Basic,Do,Expr,Driver,Inline}.lean` using only public
  `Lean.Meta` and kernel `Expr` APIs (`Meta.getUnfoldEqnFor?`, matcher
  unfolding to `T.casesOn`/non-recursive `T.rec`, direct `Id`/`Except`/`Option`
  `ForIn`/`ForIn'` lowering over `Array`/`List`/`Vector`/`ByteArray` and
  `Std.Legacy.Range`/`Std.Rco`..`Std.Ric`). Key outcomes measured before
  cutover:
  - **Zero `Lean.Compiler.LCNF` imports** anywhere in `Leanto/`. Also closed
    two trust-boundary holes from the old frontend (`taintOf` now catches user
    custom axioms directly and `@[implemented_by]` no longer trusts any `_`-prefixed
    name unconditionally).
  - **VERINA corpus (`bin/corpus`, 170 tasks × 6 languages)**: 165/170 lowered
    (+1 over LCNF's 164/170: `verina_advanced_29` now safely lowers because
    `freq.toList.any` stays unspecialized as an order-blind sink), **162/162
    runnable tasks pass** in all 6 languages (0 failures across 954 cases/lang),
    5/5 remaining rejections are the documented intentional rejections (3
    order-dependent `HashMap`/`HashSet.toList`, 2 `Float`).
  - **Performance & generated-code quality (`bin/test --perf` + 20-module diff)**:
    0 regressions across all 47 × 6 = 282 scaling benchmarks; Rust is now O(1)
    instead of O(n) on `perf.tailHelper` and `perf.parserRest` (`docs/costs.md`
    updated); Rust `clippy::redundant_clone` dropped from 72 to 62; `Own` now
    proves `Examples.Paxos.Cluster.tick` consumes `c`; `HashMap.alter` inside
    `for` loops (`Fixtures/Unsupported.lean:alterLoop`) now lowers cleanly;
    6-language batch compile/gen wall-clock is 1.00× LCNF (26.79s vs 26.71s).
  - Removed obsolete LCNF-only CLI/test artifacts (`leanto dump-lcnf`,
    `tests/replay/check-early.sh`). Updated 4 Rust integration test files
    (`copy_traits`, `raft`, `codec`, `deep_values`) where cleaner IR lets
    `borrowedParams` infer `&T` on 6 functions, and updated
    `tests/rb/booking_names_test.rb` from LCNF's `:rev_flat_loop_for_in_prime_loop2`
    to `:rev_flat_loop_loop1`.

- **CI: the "fuzz hang" was a stalled download; per-push CI is now a
  stamp check (2026-12-06).** Run 47683482500, attempt 1: lane fuzz was
  cancelled at its 30-minute timeout, but the fuzz code never ran. Its step
  times (`gh api .../attempts/1/jobs`): the dev image (build-push-action
  from the GHA cache) 714 s, against 28-51 s in the other twelve jobs; then
  `actions/download-artifact` of the 682 MB `lake-build` artifact started at
  18:30:00, logged "Starting download" and nothing more for 1074 s until
  the cancel. On attempt 2 the same job took 3 minutes (fuzz 105 s). So it
  was a runner/network stall with no step timeout, not a fuzz case. The
  harness still had real gaps: one 600 s timeout for a driver's whole
  batch, which then blamed the first unanswered case whether or not it was
  the slow one; no timeout on Gen.lean or the drivers' builds; none per
  lane. Now `fuzz.py` watches each driver line by line (every driver
  flushes one result per case, in order), kills a driver silent for
  `--case-timeout` seconds (30) with its process group, reports the case
  as a `hang` with language, seed and repro, and restarts on the rest
  (`tests/fuzz/watchdog_test.py`); `tests/lanes/run.sh` stops a lane after
  `LEANTO_LANE_TIMEOUT` (1800 s). No local hang reproduced: see the
  commit's report for the runs. Per the user ("CI needs to take 1-2
  minutes"), the per-push `test.yml` now builds nothing: it checks the
  committed `.verified` (bin/stamp: the git tree of HEAD without the
  stamp, and the lanes that passed) and a few build-free checks. The suite,
  gen artifact, fuzz, perf and corpus run in `slow.yml`, with a timeout on
  every step that waits on the network.

- **Rust: the sample app's cost model and API (2026-12-06).** From
  samples/Rust/FRICTION.md. (1) `m.insert k ((m.getD k #[]).push x)`
  printed `s.m.clone().insert(k, s.m.get_d(..).push(v))`: a method taking
  its receiver by value evaluates the receiver first, and the argument still
  reads it, so the ownership analysis had to clone the whole map. Lean's
  IR is A-normal, so Lean evaluates the argument first; the backend now
  does too (`hoistB`: an argument of a `recvPrims` method that reads the
  receiver's path becomes a `let` before the statement; the receiver is a
  field path, which cannot fail, so the order is unobservable). This also
  covers `xs.set i (xs[j] + 1)`. (2) `rt::Map::alter`/`modify` cloned the
  value out (`get_opt`), so an array in a map was always shared when
  `f` pushed; with `Arc::get_mut` they now `remove_entry` and reinsert under
  the stored key (what `BTreeMap::insert` kept before). Perf runner, n =
  16000/32000: `perf.mapGetDInsert` 4.9 s → 8 ms per call, `mapAlterPush`
  409 → 3.1 ms, `mapModifyPush` 388 → 3.0 ms; all now grow like Lean.
  The same benchmarks show TS, Python, Java and Go (and Ruby for `modify`)
  growing about quadratically on an array inside a map updated by
  `alter`/`modify` (docs/costs.md rows; not fixed here). (3) Predicates of
  `any`/`all`/`find`/`filter`/`partition` (lists, maps, sets) get `&T`:
  the closure's parameters are pinned (never moved) and printed through
  `refLocals` (`x.clone()`/`*x` where a value is needed, `x` by reference).
  (4) The same printing lends parameters: a non-`Copy` parameter whose
  every read is in place or by reference (`readsOnlyB`; a `match`
  scrutinee, a `let`, a by-value argument or a capturing `Arc` closure
  counts as taking it) is `&T`; 460 of the fixture crate's functions
  borrow something now, and the clone ratchet went from 66 to 59. Callers
  in tests/rs were migrated with rustc's own "consider borrowing"
  suggestions (machine-applied from `--message-format=json`). (5)
  `deriving Inhabited` gave no `Default` only because `traitImpls` kept
  hand-written instances; the derived one lowers fine. The friction log's
  struct-literal instance (with empty maps) also gives `Default`
  (Fixtures/InhabitedDefault.lean); its failure was not reproduced.
  (6) `#![cfg_attr(rustfmt, rustfmt::skip)]` as an inner attribute works
  on stable (rustc never sets `cfg(rustfmt)`) and rustfmt honours it, per
  file, also when an editor formats one file. Sample app (100k commands,
  50 rooms): 3.4–3.6 s → 1.13 s, outputs and final state byte-identical;
  its `insert`/`getD` form at 5,000 rooms 0.27 s (7.98 s in the log).

- **Ruby sample app: nested list builders, names, RuboCop (2026-12-06).**
  A fresh-user Ruby app (samples/Ruby, FRICTION #1) found its Lean-side
  `run` quadratic: 1.14 s at 40,000 events. The cause was in
  Leanto/InPlace.lean, shared by TypeScript, Ruby, Python, Java and Go
  (Rust counts references): a fold that conses onto its accumulator holds
  it as a reversed builder, but an inner fold whose initial accumulator is
  the outer one's reversed a copy of it on entry and back on exit
  (`list_unrev (fold f (list_rev_own acc) xs)`), O(size) per inner fold.
  Three more shapes hid the same cost: Lean hoists a closed inner lambda out
  of the outer one (`let f := fun acc x => x :: acc`), so `ownFold` saw no
  lambda; a `for` loop is a function of its own (`List.forIn'.loop`
  specialisation) whose builder parameter was reversed per call; and the
  app's accumulator is a pair `(state, effects)`. Now `list_unrev (g …
  (list_rev_own v) …)` counts as an in-place update of a builder `v`
  (`revBuildOnto`), a closed single-use fold lambda is put back
  (`inlineFoldFns`), a private function whose list parameter is a builder
  it returns takes and returns the builder (`builderCalls`, to a fixpoint,
  so loops nest at any depth), and a pair accumulator's list component is
  a builder when the fold's result is only projected (`pairFolds`). Ruby,
  10k/20k/40k elements, before → after: `revFlat` 0.13/0.48/1.75 s →
  0.006/0.019/0.022 s; the `for` form 0.16/0.49/1.61 s → 0.003/0.006/0.011 s;
  the app's pair shape 0.12/0.27/1.35 s → 0.007/0.014/0.029 s (the
  generated bodies before and after, timed side by side). Still quadratic,
  as documented: a builder read in other ways (`revFlatPeek` reads the
  head). Also from the log: a `Data` member may be a Ruby keyword
  (`Data.define(:end)`; `b.end`, `new(end: 1)`, `with(end: 1)` and RBS's
  `attr_reader end:` all work; only a bare `end` inside the class's own
  methods needs `self.end`), so the `end_` rename was dropped. RuboCop uses
  the nearest `.rubocop.yml` per file: a nested one with
  `DisabledByDefault: true` silences every cop on the generated tree when
  RuboCop runs from the host's root, but a nested `AllCops: Exclude` does
  not (files are still inspected), and a nested config does not inherit
  the root's `TargetRubyVersion`, so without its own RuboCop parses as 2.7
  and reports Ruby 3 syntax as `Lint/Syntax` (RuboCop 1.93, samples/Ruby:
  780 offenses with the default config, 0 with the generated file).
- **Python sample-app fixes: names, ruff, `!=` (2026-12-06).** A
  fresh-user Python app (samples/Python FRICTION) found constructor
  classes named by collision: a class got its type's prefix only when its
  bare name clashed with another declaration in the module, so adding
  `| rejected` to an unrelated type renamed `Rejected` to `EffectRejected`.
  Any rule that looks at the rest of the module has that flaw; Python now
  always writes `<Type><Ctor>` (Go's rule), and only a name really taken
  gets a `_`. A definition by pattern matching binds its parameter as
  `x✝`, which every backend printed as `x`; lowering now names a
  macro-scoped parameter after its type when the type is not Lean's own
  (`event`), in all six languages. `xs.filter (·.id != id)` went through a
  `BEq` dictionary per call: `bne` inlines to `inst.beq a b` with `let
  inst := instBEqOfDecidableEq (fun a b => a == b)` in a separate
  statement, which the inliner's `.field (.call instBEqOfDecidableEq [d])
  "beq"` rule never saw; a closed `d` bound by a `let` is now substituted
  where it is applied. Ruff: its default rules in 0.17 include I, RUF,
  SIM, B, C4, PIE and PLR checks. The sample's modules passed them and
  the runtime had 8 findings, but the fixtures had 133: import order and
  wrapping (I001: from-statements by package depth, module, then first
  name; names case-insensitively in natural order, constants, classes,
  the rest), `__all__` order (RUF022: the same groups, case-sensitive),
  `a <= x and x <= b` (PLR1716, now chained), `not a == b`, `-(-a)`,
  identical `elif` bodies (now one branch with `or`), `if c: return True
  else: return False`, a `pass` before methods. All are fixed in the
  printer, and bin/test's py lane runs `ruff check`. One finding was a
  real bug: B023 pointed at a lambda inside a comprehension capturing the
  comprehension's variable, which is one cell for all iterations, so
  `xs.map fun n => ⟨fun k => n + k⟩` gave closures that all saw the last
  `n` (`(13, 13, 13)` for Lean's `[11, 12, 13]`). Such a map is now
  `map(lambda n: …, xs)`, one scope per element. The modules are not format-clean (ruff wraps at 88
  columns with its own layout, which the printer does not reproduce), so
  the generated package carries a `ruff.toml`: ruff uses the nearest
  config per file, so that one keeps a project's rule set and line length
  off the generated code and `[format] exclude = ["*"]` keeps `ruff
  format` off it, while a file named explicitly is still formatted
  (ruff's usual exclusion rule). Its `target-version = "py312"` makes
  UP036 flag the deliberate `sys.version_info < (3, 12)` guard in
  `__init__.py`, which carries a `noqa`.
- **Java from the sample app's seat (2026-12-06).** The Java sample's
  FRICTION.md reported 3 Error Prone warnings (`RedundantControlFlow`), but
  its build ran with `-Werror`, which stops Error Prone after the first file
  with a warning: over every fixture, Error Prone 2.53's default checks gave
  502 warnings. Most were how leanto writes Java: 274
  `ClassInitializationDeadlock` (a union's `CODEC` initializer names the
  constructor records, its subclasses; a real deadlock is possible because
  the interface has a default method, `toJson`, so initializing a record
  initializes the interface), 104 `AlreadyChecked` (`if (x) { return x; }`,
  Lean's compiled form of `&&`/`||`), 42 `RefactorSwitch` (a `switch` whose
  arms all `return`), 22 `OperatorPrecedence` (`a && b || c`), and the
  trailing `continue`s. Fixed in the backend: the codec moves into two
  private static methods the field references, a boolean local is written
  as its known value inside the `if` that tests it, an all-`return` match
  is one `return switch`, `&&` inside `||` gets parentheses, a loop body
  drops its tail `continue`s. What remains flags the Lean itself (a
  constructor named `String`, an unused parameter, `Option (Option α)`,
  equal branches) and is suppressed per module class, by name
  (`Java.errorProneSuppressed`); the runtime's identity comparisons are
  deliberate (`ReferenceEquality`, suppressed on `Rt` with the reason).
  The java lane now runs Error Prone (two jars in the dev image, about
  40 s). Also from that log: function names are lowerCamelCase across
  their namespace (`stateEmpty`, not `State_empty`; a static method on the
  record was rejected because its members, `fromJson`, `CODEC` and the
  accessors, would hide or clash with Lean's); Lean's union keyword list
  numbers `end` to `end2` for Ruby, and Java now restores such a name when
  it is not a Java keyword and nothing else in the function reads the
  same; `xs[i]?` on a `List` was the library's walk (`List.get?Internal`,
  a `BigInteger` decrement per element) and is redirected to an index
  (`Leanto.Impl.listGet?`, every language). Enum constants keep Lean's
  names (they are the JSON, `name()` and `valueOf`; docs/java.md, "Names").
  Not done: naming a pattern-matched parameter (`x`) after its type, which
  lowering could do for every language; Java's messages give its position
  instead (`argument #2 x`).
- **Init and the host workflow, from the six sample apps (2026-12-06).**
  (1) A host built all six backends because the command line imported them
  all and `import Leanto` did too; Lake builds an executable's whole import
  closure. The CLI (Leanto/Cli.lean) now takes the languages as data
  (`Leanto.Lang`), with one executable per language plus `leanto-init`; the
  few things shared code took from backends (type-variable renaming, path
  clashes, Go's package paths, Ruby's constants) moved to small modules.
  Cold init.sh, TypeScript host, Lean already downloaded, 2 vCPUs: 321 s
  before, 208 s after; what remains is Lean's own C compile of the lowering.
  Adding an import line to a fixture shifts every generated `(File.lean:N)`
  comment: put it on the `import Leanto` line to stay byte-identical.
  (2) `leanto eval` first elaborated and ran `Meta.evalExpr` in leanto's
  process, which fails in 4.36 with "Environment.realizeConst:
  `realizedImportedConsts` is empty" even for `"hi"` (the compiler realizes
  constants of imported declarations, and the environment `importModules`
  returns is not set up for that outside the front end); `@[nospecialize]`
  did not help. Writing a small program and running `lean --run` (the front
  end) works, at a few seconds' start-up. `Nat53`/`Int53` had `EncodeJson`
  but no `DecodeJson`. (3) elan reads `lean-toolchain` in the current
  directory, so `lake -d logic` from the host's root fails where elan has no
  default toolchain (init.sh installs it with none): scripts that keep the
  caller's directory set `ELAN_TOOLCHAIN` from the project's file. (4) Init
  could not tell a file it wrote from one the user edited, so a rerun with
  `--out` half-applied and `--force` would overwrite the rules; it now
  records options and hashes in `<dir>/.leanto-init.json`. Open: the Rust
  `logic::logic::State` stutter needs the Rust backend to re-export the
  root module at the crate root (lib.rs); init cannot fix it. init.sh still
  writes its release's `lean-toolchain` with `--ref main`.

- **Replayed test suites (2026-12-06).** The `regress`, `numbers`,
  `collections` and `semantics` tests wrote each expected value once per
  language. They are now Lean lists of `case% f a b` (`Fixtures/Replay/`),
  translated by leanto like any fixture, so the call runs in generated code
  and `Enc` (also translated) turns its result into text. Lean's text is
  `tests/vectors/replay.json`, and one 30–50-line runner per language
  compares the two. Three things learned. (1) A literal list of ~150 cases
  hits "maximum recursion depth" in leanto's `early` LCNF stage. leanto
  then silently lowers the `stored` LCNF, which Lean's compiler has
  already inlined, so `powE 1 (2 ^ 64)` became the constant `"1"` and
  `CountBelow` became a call of `countBelow`. The case still passed while
  testing nothing. Suites are therefore split into sections, and
  `tests/replay/check-early.sh` (lane build) fails if any replay definition
  needs the fallback. That fallback (Lower/Driver.lean, `lowerFn`) is also
  silent for ordinary fixtures (Open: should it warn?). (2) The same
  fallback added two redundant Rust clones (`x.clone().erase_idx_bang(..)`
  on a literal); with the sections they are gone and the ratchet stays
  at 66. (3) Calling from generated code covers renamed functions
  (`foo_` is `foo_2` in TypeScript), but not how host
  values enter (`&str` vs `String`, `bigint` checks), which stays with the
  codec, boundary and `api_shape` tests. `tests/vectors/Semantics.lean` now
  writes only the `Nat`/`Int`/`panicStr` vectors that Go's bignat test and
  Python's codec test read directly: the old file, filtered to those
  functions, unchanged. The 319 duplicate cases it had (shift amounts equal
  to operands) are gone from the replayed suite.
- **Kept map versions in Ruby, Python, Java and Go (2026-12-06).** The
  TS fix for audit #5 (cut a line of map versions once its undo notes
  outnumber 2n + 16) ported to the other four runtimes. A host keeping
  version 0 of a 10-key map while applying 400,000 updates kept, live,
  64 MB (Ruby), 99 MB (Python), 55 MB (Java) and 29 MB (Go); now under
  0.03 MB in each (`bin/test --perf`, tests/perf/versions.py).
  - *The check cost more than the copy.* The copy is about 0.5 entries per
    update (Python: 485 cuts of a 1,024-entry dict, 4 µs each, per million
    updates, 2 ms in all), but the check and the count on every update
    made `map_insert` 8–17% slower in Ruby and Python (about 100 ns of
    bytecode), Java +20%, Go +8%. Two changes paid for it. Single-key
    `map_insert` (and Python's `map_erase`) skip the generic update's
    arrays, loops and lambdas. In Go, the count moved from each version
    into what a line shares with its lock (`mapLine`): a 56-byte version
    fell into the 64-byte size class, and the new version and its one
    undo note are now one allocation. A shared count can only run ahead
    of a path's own notes, so it copies sooner, never later.
  - *Measured on the newest version* (1M updates of a 1,024-key map, then
    1M reads; best of 5–7; ns per call, before → after): Ruby insert 1,268
    → 1,048, read 248 → 247; Python insert 1,033 → 937, read 391 → 392,
    erase + insert 2,130 → 1,955; Java insert 50 → 47, read 21 → 21; Go
    insert 101 → 96, read 47 → 38. Ruby's lock-free reads are untouched:
    a cut leaves the old version its Hash and gives the update a copy.
  - Every kept version of 1,500 inserts and erases on a growing and
    shrinking map, and updates of old versions, read what Lean computes
    (tests/vectors/MapVersions.lean, `map_versions` in each language);
    with the cut's copy removed, the Python and Go tests fail.
- **A correctness batch: plan item 14 (2026-12-06).** Fixtures/Batch14.lean
  holds one case per item, replayed in all six languages against Lean
  (tests/vectors/Batch14.lean).
  - *`HashMap.alter`/`modify` in a loop cannot be mapped.* In a `do`
    block leanto lowers the LCNF Lean stored, where `alter` is
    specialised to its function: `Raw₀.Const.alter._at_.f.spec_0` takes
    only the map, the key and the captured variables, and the function
    is inlined into the bucket code, even partly evaluated (`none ↦ 1`
    became the inserted value). No argument is left to pass to
    `map_alter`, so the error now says so and names the fold, which goes
    through the early LCNF and maps to `map_alter`/`map_modify`.
  - *Function types are uncurried, so arity is the callee's to say.* Lean
    merges `fun n => fun k => n + k` into one lambda of two parameters,
    and `Nat → Nat → Nat` lowers to `.fn [Nat, Nat] Nat` whether the
    source meant one function or two. Passed as `List.map`'s `f : α → β`
    at `β := Nat → Nat`, the callee applies it to one argument.
    `applyConst` now reads how many parameters the callee's declared
    (uninstantiated) parameter type has, and curries a value with more
    (`curryArgs`). Constructors storing such a value are not covered
    (no case seen).
  - *Late binding in Python comprehensions.* The curried value then
    printed as `tuple([(lambda b: f(a, b)) for a in xs])`, where every
    closure sees the last `a`. A comprehension is only used now when no
    lambda that outlives an iteration captures its variable
    (`capturesLate`; a lambda passed to an eager primitive such as
    `array_all` is applied within the iteration, so the nested `all(all(…
    for b in xs) for a in xs)` stays). Otherwise `map(lambda a: …, xs)`.
  - *Rust closures in generic positions.* `List::new().push(Arc::new(|…|
    …))` and `xs.map(|a| Arc::new(…))` infer `Arc<{closure}>`; there is
    no coercion to `Arc<dyn Fn>` inside a generic call, so those are
    cast. A `let`-bound closure is cast too: as `Arc<{closure}>` of a
    closure that is `Copy`, passing it on as `&*f` tripped clippy's
    needless_borrows_for_generic_args (30 `let`s in the test trees gain
    the cast). A local closure (only ever called) is no longer cloned
    into a closure that captures it: it borrows, so it is `Copy`.
  - *Python array literals* (`#[a, b]`, pushes onto `#[]`) are tuple
    literals, as list literals already were: pyright strict could not
    type `lambda x: 100` through `rt.array_push((), …)`, and with the
    annotation `needsAnnot` now adds for a literal holding a lambda, it
    takes the parameter types from it.
  - *Still reproducing from 2026-12-04, and not:* TS7022 on the `Option.map`
    recursion's temporary and the unused half of `fun (k, _)` (TS6133) no
    longer reproduce (the temporary is typed, only `fst` is bound); nor do
    the Rust field `out` (fixed with Fixtures/CodecNames.lean) or Java's
    nested record `Response.Payment` shadowing `Payment` (fixed with the
    JDK-name scoping, 2026-12-05). Batch14 has each shape, compiled by
    every language's strict checker.
  - *`bin/bump-version` and history.* Five files named 0.3.0 after the
    release; two PLACES lines ("installs work from 0.3.0 on") would have
    been rewritten into a false claim. Lines with "from <old> on" or "in
    <old>" are history now, and `bin/test` runs `--check` for the next
    patch version.
- **Integrating the Go and TS sample-app branches (2026-12-06).** Merging
  rw/cool-hare and rw/golden-lion onto the Lower split and the four host
  fixes surfaced four breaks that neither branch had alone, plus one in
  cool-hare itself. (1) Python's `foldInit` casts a fold's initial value to
  the accumulator type only when the value is visibly empty; cool-hare's
  pair accumulators start at `(St.unchecked(…), rt.own(()))`, and with
  misty-koala's `St.unchecked` (not `St(…)`) mypy typed the accumulator
  `tuple[St, tuple[Never, ...]]`. `rt.own(())` inside a value now counts
  as empty. (2) golden-lion's Rust tests (array_find, nat53_keys)
  passed a `String` where swift-penguin's API takes `&str`, and
  swift-penguin's json_depth test expected "a Expr", which cool-hare's
  article fix makes "an Expr"; the new fixtures (pair_fold, nat53_keys)
  add 5 redundant Rust clones, so the ratchet went from 61 to 66
  (`bin/test --update`). (3) cool-hare's Go init test built the
  template's `qty` with `rt.NatOf`; golden-lion's template makes it
  `Nat53` (`uint64`). (4) The perf lane's `costs.worse` splits the "Worse
  than Lean" cell on commas, so cool-hare's "Lean's loop in Ruby, Python
  and Java" read as "Python is worse": reworded. A sentence in that cell
  must not start a comma-separated part with a language's name.
- **encoding/json and the Go codecs (2026-12-06).** A fresh-user Go app
  (FRICTION F6) found `json.Marshal` of generated values writing Go field
  names (`"ID"`), `{}` for enums and `null` for a nil union, and
  `json.Unmarshal` into a union failing. Generated types with a codec now
  have `MarshalJSON`/`UnmarshalJSON` calling it (`rt.MarshalJSON`,
  `rt.UnmarshalJSON`), so the two cannot disagree; fields carry `json:"<key>"`
  tags for other tools. What Go allows and does not: an interface carries no
  methods for encoding/json, so a union's methods go on its constructor
  structs (marshal writes the whole union value with `"tag"`; unmarshal
  accepts only that constructor, `rt.UnmarshalCtorJSON`). A bare nil union,
  or one in a host slice or struct, is still `null`, and decoding into an
  interface still fails: only a generated struct's codec sees the union's
  type. A generic type's methods cannot get the type arguments' codecs, so
  they refuse (`rt.NoEncodingJSON`), as `rt.Option`/`rt.HashMap` already did.
  gofmt keeps a one-line func body only when the line is short (about 100
  columns), so the methods are always written with the body on its own line.
  encoding/json HTML-escapes `<>&` in a Marshaler's output (`\u003c`), so
  `json.Marshal` equals the codec as a JSON value, and byte for byte only
  through an Encoder with `SetEscapeHTML(false)`. Also: decode messages now
  say "an Event"; the article is `Leanto.article` (Leanto/Article.lean),
  shared by Lean's decoder and all six backends so their messages stay equal.
- **Go host loops: the entry copy, consuming entry points, pair
  accumulators (2026-12-06).** A fresh-user Go app (samples/Go, a
  room-booking service whose state is maps of lists of bookings) found its
  per-event `Step` quadratic: 10,000 events took 3.4–6.2 s and allocated
  3.8 GB on a 2-core box (Lean-side batch: 0.2 s). The profile was the
  entry copy (`enterStateCopy`: every map rebuilt, every slice cloned,
  because the result could keep them), not the step. Generated code never
  writes a slice it did not make, so the copy only guarded against the host
  writing a slice it passed; it now only checks (audit G18's first
  recommendation, documented instead). Same workload: 0.96–1.14 s and
  183 MB. What remains is the check walk (every union and string in the
  state, allocation-free): measured by hand-editing the generated code,
  about 0.37 s of the 10k-event run, with the step itself about 0.33 s.
  Skipping it for maps generated code made would need a "validated" mark on
  `rt.HashMap` versions that host inserts clear: not done. That app's
  `step` updates nothing in place (`b :: bs` copies), so it gets no
  `StepConsume`; Fixtures/HostStep's does: `perf.hostStep` through
  `StepConsume` 0.2–2.7 ms at 4k–32k events, through `Step` 0.16 s, 0.70 s,
  2.5 s at 4k, 8k, 16k. Second finding: its batch `run` folded over
  `(state, outputs)` copied the outputs on every push (1.23–1.36 s, 1.25 GB
  vs 0.20 s with a structure accumulator). Two causes: the ownership
  analysis had no places inside pairs, and Lean hoists the closed lambda
  of `fx.foldl (·.push ·) acc` out of the loop as `let f := fun …`, and a
  fold whose function is a variable was opaque. Pairs are now places
  (`fst`, `snd`), and such a lambda is put back into its one fold: 0.20 s,
  184 MB, in every language with the pass (Fixtures/PairFold.lean). Not
  done: a diagnostic naming each loop that copies an array it could update
  in place (friction log's suggestion).
- **`leanto init` for Go: the host's module, not a module of its own
  (2026-12-06).** A fresh-user Go sample (samples/Go/FRICTION.md, F5) found
  init's Go default, a separate module `logic` wired in with `replace`,
  fights Go modules: imports `logic/logic` and `logic/rt` (no dot in the
  path, a generic `rt`), `go install …@latest` impossible for anyone (a
  `replace` in the app's go.mod), and the generated packages outside
  `./...` for vet, lint and test. The hint also omitted the `require` the
  `replace` needs. `gen --no-go-mod --module <host module>/<out>` already
  did the right thing (and deletes a stale nested go.mod); only init's
  default was wrong. Init now reads go.mod's `module` line (quotes and
  `//` comments allowed) and joins the output path to it; `--go-module`
  keeps the old layout. The generated code's `go 1.23` floor used to sit in
  its own go.mod; inside the host's module the host's `go` line governs,
  so init now compares it and prints `go mod edit -go=1.23` when older.
  The same sample's F9: init.sh's "predates leanto init" hint keyed only on
  exit status 2, which `leanto init` also uses for its own usage errors;
  asking that leanto for `init --help` tells the two apart without
  capturing init's output.
- **A fresh TypeScript user's friction (2026-12-06).** A sample app (a
  room-booking service, `~/files/samples/TypeScript` in the project's file
  store, FRICTION.md) found, in order of cost:
  - *tsc strict failed on generated code* (TS2322): an unannotated `let`
    bound to a list literal holding a structure update with a union field
    became `const ys = [{ …, st: { tag: "a" } }, ...xs]`, and TypeScript
    widens a literal's `tag` to `string` in an unannotated array or object.
    The emitter annotated such a `const` only for enums. It now also does
    when the type mentions a user type and the expression builds an object
    literal outside a lambda (`hasConstruct`), which is exactly where
    widening comes from. Fixtures/ListLiteralUnion.lean is the repro (also
    through an `Option`, a pair and an `Array`).
  - *`Array.find?`, `findSome?`, `findRev?`, `findSomeRev?`* were "types as
    values (`Id.instMonad`)": the library writes them over `Id`. `find?`
    maps to `list_find` (same meaning, same arguments); the others redirect
    to index loops in Leanto/Impl.lean, through `instCall?` so that a call
    at an `Option` element goes to a copy (without it, tsc rejected the
    nested-`Option` instance). The same error from any other `Array`
    library function (`filterMap`, `partition`, `zipWith`, `count`) now
    names the function and the `List` version, which costs nothing.
  - *`Nat53` could not be an id*: no `Hashable`, `Repr`, `ToString` or
    `Ord`, so `HashMap Nat53 _` and `deriving Repr` failed in Lean before
    leanto saw them, and its `BEq` instance was not recognised as equality
    by value. Both fixed (Leanto/Bounded.lean, `mapKeyTypes`,
    `nonValueBEq?`); Fixtures/Nat53Keys.lean checks keys in all six
    languages. Advice to use `Nat53` only helps once this works.
  - *Generated TS under typescript-eslint `recommendedTypeChecked`*: 18
    findings, 6 from empty `if (x === null) {} else {…}` blocks the emitter
    wrote for an empty arm, 12 in runtime.ts. Both fixed, measured on the
    sample (0 findings); no linter runs in CI, so this can regress.
  - Not fixed here: `Array.filterMap` and friends (above), and `toString`
    of an `Option` (`s!"{o}"`), which reaches `String.Internal.isPrefixOf`
    (an `@[extern]` with no primitive).
- **Each CI lane starts with an empty Cargo registry (2026-12-06).** Once
  the lanes ran as separate CI jobs, lane apps failed on billing's Rust
  check (`no matching package named serde_json`, offline). Before, the
  sequential bin/test had built tests/rs (`--locked`, networked) earlier on
  the same machine, which happened to leave the crates in the registry;
  billing's check crate has the only dependency (serde_json) no other crate
  has, and no lock. Every Rust build that runs `--offline` must be preceded,
  in its own lane, by a networked `--locked` step over a committed lock
  covering it: tests/rs's lock covers lane rs's `--offline` crates (plainrs,
  ...) and fuzz's build; billing's check crate now has its own lock and
  `cargo fetch --locked`. `LEANTO_DEV_CARGO_VOLUME=fresh-$RANDOM bin/test
  --full --no-build-checks --lang <lane>` reproduces CI's empty registry.
- **Ruby: host values checked deeply, deep recursion on Fiber stacks,
  lock-free map reads (2026-12-06).** Findings #6, #7, #8, #9, #11, #14,
  #18, #19 and #20 of audit/rb/REPORT.md. What was learned:
  - *Checking at construction is free inside generated code.* `Data.define`
    puts `new` and `[]` on the class's own singleton, so
    `alias_method :lean_new, :new` keeps the C constructor for generated
    code, and a module prepended to the singleton (and one for `with`)
    checks host-built values (`Leanto::Rt.guard`). `lean_new` costs what
    `new` did (0.48 µs for one field); a checked `new` 0.69 µs. Overriding
    `initialize` instead would check generated code's values too (+50%),
    and an unchecked path through `Data#initialize.bind_call` costs +33%.
    Since a structure was checked when built, a check of one inside a value
    is `is_a?`, so no check ever recurses. A list is O(n): with a block per
    element 0.23 µs an element, with `all?(Integer)` and `min` 0.03 µs.
  - *Exported functions in a loop:* a checked public method calls the body
    in `<Module>::LeanImpl`, which generated code calls directly, so an
    exported function called by another never pays the O(n) list check.
    Putting every non-exported function there also hides the instance
    plumbing (#19).
  - *Ruby cannot grow a stack at run time* (`RUBY_THREAD_VM_STACK_SIZE` is
    read at start; `Thread.new` takes no size), but every Fiber has its own:
    recursion that stays recursive continues on a fresh Fiber every 25
    levels. A Fiber's stack is small (VM 128 KB): it held 414 levels of
    `xs.map { |x| f(x) }` (the main thread 3,742), fewer than 100 levels of
    a generated decoder, and overflowing one can end the process with a
    segmentation fault rather than SystemStackError, hence 25. 100,000
    levels of `evCount` take 148 ms and about 190 MB (the frames, whatever
    the number of Fibers). JSON paths built as strings per level were
    quadratic in the depth; `Leanto::Rt::Path` nodes are O(1).
  - *A seqlock without a counter:* a map version's Hash belongs to one
    version at a time, and an update now detaches it (`@data = nil`) before
    changing it, so a lock-free read that sees the same Hash in `@data`
    after its lookup as before read a consistent version (each Hash
    operation is whole under the GVL; st.c retries a lookup a rehash
    interrupted). `getD` went from 3.7x a Hash read to 1.25x.
  - Open: mutual recursion through a lambda; Ruby's own `==`/`hash`/
    `inspect` on deep values; `Fin n` parameters (the bound is not in the
    IR signature); values of a type parameter.
- **Python checks host values where they enter (2026-12-06).** Python
  checks no types at run time, so a host could pass `-1` or `True` for a
  `Nat`, `"blue"` for an enum, or a `dict` it kept changing, and generated
  code computed with it: `half(-1)` was `-1`, a host `dict` inside a tuple
  or a `Box[HashMap …]` changed under a Lean value. Checking every
  argument deeply on every call would make `f(xs, i)` O(n), and checking
  in `__post_init__` would make every internal construction O(size). The
  split that works: generated code constructs with `Cls.unchecked(...)`
  (a static method setting the slots: faster than the dataclass
  `__init__`) and calls `f_unchecked`, the twin of an exported function
  other generated code calls; host code goes through `__post_init__` and
  the exported function, which run type-directed checkers (`rt.ck_*`,
  built once per type at import), each called in one `try` (free until it
  raises: about 70 ns an argument, where a helper call doing the same,
  `rt.arg`, cost 270 ns) and naming the argument or field only on failure. A dataclass instance was checked when
  it was made, so a check stops there: O(1) per structure, O(n) per tuple
  or map. Two traps: a host map copied under a type parameter (type
  unknown at construction) must stay checkable later, so it is a
  `_HostMap` that a typed check (`Box[HashMap String Nat]` as an argument)
  still checks; and narrowing in strict pyright (`isinstance(x, PMap)`
  gives `PMap[Unknown, Unknown]`) needs `bool`-returning helpers. Scalars
  in a tuple or map are checked in C (`set(map(type, xs))`, `min`), and a
  tuple of 64+ elements that passed is remembered by identity (the last
  8 per checker: tuples and what a pure checker accepts in them cannot
  change), so `f(xs, i)` in a loop checks `xs` once.
- **Recursion through a lambda in CPython (2026-12-06).** Raising the
  recursion limit is not enough: a callback called from C (`map`,
  `functools.reduce`, a generator consumed by `tuple(...)`, `all(...)`)
  adds a C frame per level, and C's own limit stops it near 1,500
  whatever `sys.setrecursionlimit` says. List comprehensions are inlined
  in 3.12 (no frame), and a Python loop calling the callback is a
  Python-to-Python call, which needs no C stack since 3.11. So functions
  on a call-graph cycle print `rt.foldl`, `rt.map_list`, `rt.any_of`…
  and list comprehensions; `depthVia 199000` runs. The limit itself is
  raised only while a recursive function or a codec runs (`with
  rt.deep:`, a count of users under a lock, restored when the last one
  returns): importing generated code no longer changes the process.
- **Where bin/test's time goes, and running it in lanes (2026-12-06).**
  Measured on a 2-core, 4 GB machine. One `leanto` process importing
  Fixtures maps 1.6 GB, but only ~95 MB of it is anonymous: the rest is the
  `.olean` files, shared page cache, so leanto processes in parallel are
  cheap. A second `importModules` in the same process is not: memory grew
  to 2.7 GB and the kernel killed it, and `Environment.freeRegions` on the
  first environment segfaulted (the lowering cache still pointed into it).
  So `leanto batch` takes one module per process. Import is ~0.9 s and
  lowering Fixtures ~3 s (twice for Rust, whose lowering derives traits), so
  one batch for Fixtures' dump-ir and six gens takes ~10 s instead of ~28 s.
  The slow parts are elsewhere: `lean --run tests/vectors/DeepCodecs.lean`
  takes ~57 s (interpreted; Cases 16 s, Raft 8 s), and the Ruby tests under
  RBS's runtime type checks took 390 s in one run (plain Minitest: 26 s),
  240 s of it in raft_test.rb (64 s in a quieter run: timings on this
  machine vary by 2-3x with load). A lane silently passed when the
  signatures were missing: RBS checks nothing without them, so lane rbs now
  refuses a missing `sig/`. Once generated code was no longer committed,
  regenerating `tests/rs/gen` in place on every run gave each file a new
  time and cargo rebuilt the crate every run (the rs lane went from 19 s to
  279 s): the build lane now writes the trees elsewhere and copies only the
  files that changed. The vectors are skipped when a key over the toolchain,
  `tests/vectors/*.lean` and every `.olean.hash` of leanto and dev/ is
  unchanged (conservative: Fixtures import all of `Leanto`, so any change to
  the compiler regenerates them).
- **TypeScript at the host boundary: key types and argument checks
  (2026-12-06, TS audit #3, #15, #18).** Value-keyed maps hashed
  `Object.keys(v)`, so a key with an extra property (legal by structural
  typing) was another key while generated `==` said equal. The map can't
  know the key's type, but generated code does at every map operation: the
  backend now finds the key type (a small `typeOf` over locals, fields,
  calls and map operations; Lower rejects type-parameter keys, so it is
  always concrete; in Fixtures only two string-literal keys went untyped,
  which need nothing) and passes a `KeyFn` written per key type (`$key_T`,
  `{ hash, eq }` from the declared fields). A map built by the host with
  `rt.mapOf` is indexed by `keyOf` strings until generated code first gives
  it a `KeyFn`, then indexed again once; two entries that collide then are
  refused with a `TypeError`, since nothing says which value Lean would
  keep. Measured: canonical strings per key (`'{"x":1n,"y":2n}'`) cost 166 ms
  for 100k inserts + lookups in a bare `Map`, short ones 96 ms, a numeric
  hash with a generated `eq` 28 ms (a `bigint`-keyed `Map`: 41 ms); the
  generated `ptMap` went from 8× `natMap` to 1.0–1.5×. Argument checks: a
  check function per argument type (`$chk_T`) replaces the top-level-only
  `rt.nat`/`rt.uint` calls. Building path strings per field per call
  (`p + ".x"`) cost more than the checks (firstSku: 64 ns over 7); passing
  the path in two parts joined only on error, a char-code loop instead of
  `isWellFormed` for short strings (20 → 10 ns) and `BigInt.asUintN` instead
  of `1n << BigInt(bits)` (28 → 7 ns) brought a nine-value argument to
  23 ns. Walking list elements is O(n) per call (47 µs for 1000 items),
  which turns a host loop over an O(1) function quadratic, so it is opt-in
  (`rt.setArgChecks("deep")`); a `default: return rt.badTag(…)` in every
  union/enum `switch` makes an unchecked element with a bad tag a named
  error anyway.
- **Go: checking what the host passes in (2026-12-06).** audit/go G10,
  G11, G14, G17, G18, G19. Exported functions now check strings, runes,
  `nil` unions and `Nat53`/`Int53`, nested, and copy slices their result
  may keep; to keep calls inside generated code free of the check, an
  exported function that needs it is a wrapper over an unexported
  implementation, which calls from the same package use. Measured
  (`Tree.full 4 8`, 87,381 nodes, arm64): the check of a tree is 2.4 ms
  (27 ns a node) and allocates nothing, against 2.8 ms for `Tree.depth`
  itself. The first version allocated 4 MB per check: a type switch arm
  returning its binder `v` boxes a new interface value, so the check must
  return the original `x` when nothing changed. gofmt splits a one-line
  function literal that holds another literal or runs past about 100
  characters, so the helpers take `func(T, string) T` and are passed by
  name instead of wrapped in literals. Recursion left on the goroutine's
  stack counts its depth and hops to a new goroutine every 4,096 calls
  (Go's stack overflow is a fatal error, not a panic, and its 1 GB limit is
  per goroutine): about 10% on a wide tree, and on a 20,000-deep path the
  new goroutines' stack growth costs about 70 ns a level against a stack
  already grown; 900,000 levels deep returns Lean's answer in 0.9 s.
  Enums became structs with an unexported tag (the zero value is the first
  constructor): no conversion makes an invalid one, which removes their
  check. Name collisions: an error for a function named like a type would
  have rejected `Examples.RaftKit.audit` and six fixtures, so it is a
  rename (`AuditFn`) with a warning instead, and numbering follows the Lean
  names, not declaration order.
- **Java's boundary with host code (2026-12-06).** Java's types cannot say
  what Lean's do (a `Nat` is a `BigInteger`, a `UInt8` a `long`, any
  reference may be null), so `natFact(-1)` gave `false` for a theorem true
  of every `Nat` (audit/java H4). Checking in the exported function itself
  would make every internal and recursive call pay, and repeat O(n) string
  and list scans; instead an exported function with something to check is
  a public entry that checks and calls the body (`f_unchecked`), and every
  call in generated code is renamed to the body (`splitEntries` in
  Java.lean). Records cannot skip their compact constructor, so those
  checks must stay O(1) on values generated code built: lists leanto built
  are trusted (their elements were checked as they came in), an immutable
  JDK list is checked once and wrapped as one, and strings longer than 32
  units go through a 64-entry identity cache (a record updated in a loop
  passes the same `String` again). Measured with and without the check
  lines on the same generated code: within the noise (a first, shorter run
  suggested +36% on Paxos: JIT variance; best of 25 settles it).
  Lesson: time A/B variants of JVM code with many repetitions, alternating.
  Recursive records (audit D1) now override `equals`/`hashCode`/`toString`
  with one runtime loop over `Rt.Deep.leanto$components()`; equality goes
  through lists, options, pairs, `Except` and maps element by element, so
  it agrees with the JVM's generated methods. Deep JSON: the parser became
  a loop, and the typed codecs, which recurse once per level, run on a
  thread with a 1 GiB stack when the document (or the value being encoded)
  is deeper than 200 levels; 1,000,000 levels fit (measured), 100,000 is
  the default limit (`leanto.maxJsonDepth`). Building the JSON path per
  level made decoding quadratic (a 100,000-deep document ran out of heap):
  `DecodeError` now collects the steps as it unwinds, as Python's does. A
  curried result (`def adder (k : Nat) : Nat → Nat := fun x => …`) is not
  visible in the IR (LCNF has both parameters) nor in the type (`Nat → Nat →
  Nat` either way); it is in the binder names: the elaborator names an
  arrow's binder `a` in the `_internal` macro scope, and a written `fun x`
  keeps `x`, while a definition by pattern matching binds `x✝`. Lower
  records the count (`FnDecl.curried`) for exported functions; only Java
  uses it so far.
- **The corpus is incremental (2026-12-06).** bin/corpus caches every
  step under the SHA-256 of its inputs (corpus/cache.mjs). Measured on 2
  cores (aarch64): cold, as 4 sequential shards, 596+592+636+634 s; warm
  with nothing changed 6 s; after a docs-only change 8 s; after a change to
  one backend's output (Ruby's header comment) 619 s, of which ~42 s rebuild
  leanto and most of the rest is regenerating all six languages for 170
  tasks (`leanto gen` is ~0.85 s, nearly all of it importing the
  environment): only the 161 Ruby verdicts reran. `--no-cache` took 2791 s.
  The cold-sharded-merged, warm, `--no-cache` and post-backend-change
  results.json are identical apart from timings and the commit field, and
  match the committed v0.3.0 results. Two things learned: the leanto
  executable rebuilt from the same sources is byte-identical (the gen cache,
  keyed on its bytes, hit after reverting the backend change), so keying on
  the executable instead of on its sources costs nothing; and the cost floor
  for any leanto change is the regeneration (~1200 gen runs), not the
  checkers, so a one-backend rerun needs shards or more cores to get well
  under 10 minutes.
- **Arrays in map values (2026-12-06): measured, not done.** The idea
  (samples/TypeScript FRICTION #6): `m[k]?` lends the array of a map value
  owned with its map, the matching `m.insert k …` takes it back, anything
  else revokes, so `{ rs with bookings := rs.bookings.push b }` inserted
  back under `k` would push in place. Its upper bound on the sample was
  measured first, by changing the sample's `List` bookings to an `Array`
  (`push` on request) and hand-patching a scratch copy of the generated
  `step` to push in place (all the change could do there: confirm and
  cancel still `filter`/`map` the room's bookings, and every request scans
  them, `clashes`). Best of 5, µs per event over 10k / 40k events in 20
  rooms, two runs: `List` as written 8.9–13.7 / 5.9–6.6; `Array`, copying
  9.7–12.0 / 6.1–7.5; `Array`, in place 7.3–10.3 / 6.5–7.4. The
  differences are within run-to-run noise, and the sample as written
  (`List`, `b :: bs`) gets nothing from it; its per-event cost is O(room)
  whatever the push costs. Not worth the soundness rules (a lend is only
  safe on paths where nothing else reads the map before the insert; the
  sample's rejections return `s` itself inside the same arm), so it was not
  built. Fixtures/MapValues.lean stays as must-not-alias coverage in all six
  languages (the old value's array, the old map, the value grown under
  another key, one value under two keys), for whoever tries it next.
- **Consuming entry points: arguments not consumed, and every language
  (2026-12-06).** The consuming variant owned every array of *every*
  argument (so that a passed-through array stays owned), but the host
  promises only the consumed ones: `carry (s t : Log) := (step s, t)`
  returned the host's `t` as an owned part of `carryConsume`'s result,
  and passing that result to a consuming function in turn (which the guide
  allows) changed the array the host still held in `t`
  (Fixtures/HostStepDup.lean; TS and Go tests fail before the fix with
  `held.log` = `[9, 2]`). `fullKey` now owns every array of the consumed
  arguments only. The other shapes of one array in two places of a result
  (`(s', s'.log)`, `(s', s')`, `{ a := xs, b := xs }`) were copied
  already: an occurrence count above one never moves ownership. Second
  part: `hostConsume` in Ruby, Python and Java (samples/Java FRICTION #5,
  samples/Ruby #1). Host arrays there may not be updatable (a frozen Ruby
  array, a Python tuple, `List.of`), so the runtimes' `*_owned` updates copy
  such an array once, at its first update, and update the copy from then
  on; a Java list that is not `Rt.Owned` (or a plain `ArrayList`) and a Ruby
  array that is not frozen are updated in place, as the promise allows.
  Python's owned arrays are `Owned` lists that must never reach anything
  that does not own them, so the consuming wrapper's `consume_ret` changes
  each result array's class in place to `Held` (O(1); both classes have no
  slots), a list that compares, hashes, orders and concatenates as its
  tuple; `ck_tuple` accepts it without walking it (generated code made
  every element), so a `Held` array passed back is O(1) to check. Python
  also needed the per-`return` copy (`copyRet`) without its freezes, or
  `stepReset`'s constant branch made every call copy. The hidden copying
  variant is now `step_consuming`: `step_consume`, its old name, is the
  entry point's in Ruby and Python. Dev checks: Ruby has an identity
  `ObjectSpace::WeakMap`, so it gets TS's `LEANTO_DEV=1` check; Java's
  records compare by value (a `WeakHashMap` would call two equal states one)
  and Python's slotted dataclasses and tuples cannot be weakly referenced,
  so neither has one. The FRICTION #5 loop (`s = step(s, e)`, a pushed
  `Log`), best of 3, 10k / 20k / 40k events: Java `step` 148 / 601 /
  1,989 ms, `stepConsume` 0.4 / 0.5 / 0.8 ms; Ruby 42 / 128 / 466 ms vs
  11 / 23 / 47 ms; Python 190 / 787 / 3,436 ms vs 13 / 27 / 67 ms.
- **Consuming entry points for host-driven state machines (2026-12-06).**
  A host loop `s = step(s, e)` was quadratic in TypeScript (TS audit #10:
  17 / 46 / 584 / 2,875 ms at 4k / 8k / 16k / 32k events), since an exported
  function owns nothing on entry. With `hostConsume` (TypeScript only),
  Own.lean also roots, for each exported function whose `consumes` is not
  empty, the variant with *every* array of every argument owned (not only
  the consumed ones: then a passed-through array stays owned in the result),
  and TS exports it behind `stepConsume`: 0.22 / 0.40 / 0.79 / 1.49 ms.
  Lesson: an owned variant's result is not necessarily owned everywhere (a
  constant's array, one array in two fields), and a host chaining consuming
  calls needs it to be. Copying the unowned places in the wrapper is
  correct but copies on *every* call when only one branch returns a
  constant (`stepReset`, its `0` event), since the summary is the
  intersection over all `return`s; so the variant is analysed once more
  with `copyRet`, which copies at each `return` only what that return does
  not own, and becomes a hidden function of its own (`stepReset_consuming`)
  only when that changes it. A development build's reuse check
  (`LEANTO_DEV=1`) marks consumed arguments in a `WeakSet`; two traps: an
  argument returned unchanged (`if e == 0 then s`, also inside a pair) is
  the caller's again, so the result and its argument-typed places
  (`placesOfType`) are unmarked; and an array argument updated in place and
  returned is the same object as the stale reference, so the dev build
  hands the function a copy. Under `LEANTO_DEV=1` the loop is still linear
  for structure states (1.9 / 4.8 / 8.6 / 16.8 ms).
- **Generated maps and Node's deep equality (2026-12-06).** A `PMap` kept
  its entries in private fields, so `assert.deepStrictEqual` saw two
  objects with no own properties and called any two maps equal (TS audit
  #6). `extends Map` is unsound here: an update hands the newest version
  the `Map` and leaves old versions undo notes, so an old version's own
  `Map` storage would hold newer entries (`structuredClone` would copy
  them) unless every update copied. What Node's deep equality reads is own
  enumerable properties, and a getter on each instance costs about 200 ns
  per map version (`Object.defineProperty`, or an object literal with a
  getter: 600 ns), doubling `mapInsert`. A `Proxy` created in the
  constructor and stored in a plain field (`contents`) costs about 20 ns:
  its `ownKeys`/`get` traps produce `entries`, a host `Map` of the
  version's entries, only when something reads it. Node then compares two
  maps entry by entry, order-insensitive, object keys by value, old
  versions included, and `structuredClone` throws `DataCloneError` (a
  `Proxy` cannot be cloned) instead of returning `{}`. Measured with 100k
  `mapInsert`s (median of 5): overwriting 10 keys 23.8 → 25.8 ms, a
  growing map 68 → 82 ms (noisy: 71–94), lookups unchanged.
- **Go big numbers kept as words, in place (2026-12-06).** `rt.Nat` and
  `rt.Int` kept a value ≥ 2^64 as big-endian bytes in a string, so every
  operation built two `big.Int`s (copy + `SetBytes`) and copied the result
  back (`Bytes()` + `string`): 40× slower than `math/big`, 1,000× the
  allocation (audit/go G15). The string now holds the memory of the
  normalized `[]big.Word` (`unsafe.String`/`unsafe.Slice`), which is still
  one representation per value, so `==` and map keys work unchanged; an
  operand is a `big.Int` viewed over it with `SetBits` (math/big never writes
  an operand, and a fresh result never aliases one) and a result's words
  become the new string. Only strings made that way are viewed (word
  alignment). `Int` keeps its sign in `small` (±1) so the words stay aligned,
  and `ToInt`/`NatAbs` share a big magnitude between `Nat` and `Int`. A
  result whose buffer is much larger than its words (a small difference of
  big numbers) is copied, so it cannot pin the buffer. Two traps on the way:
  a `[2]big.Word` stack buffer for small operands escapes (math/big's
  parameters leak to the heap) and cost two allocations per call even when
  unused; and `bin/gen --help` runs `bin/gen`. Fibonacci(20,000) now costs
  what `math/big` costs with a new result per `Add`: one allocation per
  operation, the price of immutability. Checked with `-d=checkptr` and
  `-race` against math/big on ±2^31..2^200 boundaries (not run on a 32-bit
  target; it compiles for arm and 386).
- **Rust deep values, Ord and API (2026-12-06).** Making drop, `==`,
  `Debug` and the codecs iterative per type would have meant a state
  machine per type and per trait; one runtime mechanism covers them all:
  every traversal through a recursive field (`rt::Rec`, a wrapper whose own
  `Drop` leaves generated matches free to move fields out) or a list counts
  its depth in a thread-local, and past `DEEP_SEGMENT` (64) the outermost
  call goes on from a loop. Drop and `==` defer the deeper part (owned, or
  a conjunction); `cmp`, `Debug` and the codecs give up the pass, compute
  the deeper part first and redo the pass, which finds it remembered by
  address (each level is visited at most twice); printed and encoded text
  is spliced in at markers, with `{:#?}`'s indentation taken from the line
  it lands on, so the output is derive's exactly. Deferred work refers to
  values by address, which is sound only while the driver's arguments
  borrow them: trait impls that call hand-written Lean instances (which
  can build temporaries mid-traversal) run `rt::isolated`, and the encoder
  keeps a clone of what it defers (`map_codec` encodes temporaries). Two
  surprises on the way: decoding was quadratic in depth regardless, since
  every level formatted its JSON path (`$.rest.rest…`) up front (now a
  linked `rt::Path`, written only for an error: 1,000,000 levels decode in
  4 s at opt-level 1, were out of reach); and Lean's own interpreter
  (`lean --run`) overflows on derived `==` of mutual types and on
  `EncodeJson` at a million levels, so tests/vectors/DeepValues.lean
  compares those at 100,000. Rust's `Ord` must agree with `==`, which Lean
  does not promise: `Std.LawfulBEqOrd`/`LawfulEqOrd` instances are the
  proof leanto now asks for before a `compare` becomes `Ord`
  (`lean_compare` otherwise). Derived instances of recursive and mutual
  types have `partial` bodies with no value, which `isDerivedInstance`
  took for hand-written.
- **Generated code is no longer committed (2026-12-06).** The trees under
  `tests/*/gen`, `tests/py/pyonly`, the host projects' and apps' `gen/`, the
  Core IR snapshot and Lean's vectors were 585 files and 386,840 lines, and
  every change to a backend rewrote them, so parallel branches always
  conflicted. `bin/gen` now writes them in place (gitignored) and `bin/test`
  runs it first; what bin/test diffed against snapshots is caught instead by
  the six languages' checkers and tests on that code, and by
  `tests/vectors/SHA256SUMS` for Lean's own results. Output changes stay
  visible: `bin/gen-diff <rev>` (a worktree build seeded from this one's
  Lake output: about 3 minutes on 2 cores) and CI's job summary. On the
  0.3.0 tree the regenerated output was byte-identical to the committed one;
  `tests/vectors/deep.json` had no generator and no reader and is gone.
- **Merge hotspots, the files every change appended to (2026-12-06).**
  Counted over 0.3.0's merges (files both sides changed): CHANGELOG.md 84,
  bin/test 58, tests/vectors/Cases.lean 41, docs/findings.md 71,
  dev/lakefile.toml 13, Fixtures.lean 11, Fixtures/Cases.lean 12. Now:
  changelog entries are fragments (`changes/`, `bin/changelog`); the
  Fixtures library is a glob in dev/lakefile.toml (Lake builds the same 61
  modules: every fixture was a root or imported by one); Fixtures.lean and
  Proofs/Axioms.lean, import lists Lean cannot glob, merge with
  `merge=union` (.gitattributes), which keeps both sides' appended imports
  where a plain merge conflicts on them; each language's runner already
  found tests by file name, so a regression in files of its own merges
  untouched. Left: bin/test's lists (the lanes work), and the shared files
  people choose to append to (this file, Cases/Regress).

- **Map keys checked on every operation (2026-12-05).** The check that a
  map's key `BEq` is equality by value (`nonValueBEq?`) ran on table types
  and on `ofList`, so a table that only lived in a local slipped through
  with a hand-written instance (W1, audit/java/REPORT.md). The check did
  fire on the early LCNF, but `lowerFn` takes any error there as a reason
  to retry from the stored LCNF, and there Lean has specialised the table
  operations with the instance built in (`Raw₀.insert._at_.f.spec_0`): no
  instance argument is left, and the internal `DHashMap.Raw` type was
  lowered without a check. Lesson: a check that only runs where a construct
  is still visible must make its error final (`isKeyBEqError`), or the
  stored-LCNF fallback silently undoes it. `checkTableKeys` now scans the
  whole function first, every hash table constant that takes a `BEq` and
  every table type, before anything else can fail.
- **Java names that hide JDK types (2026-12-05).** Generated Java writes
  JDK and runtime types by their simple names (`String`, `List`, `Long`,
  `Codecs`) and imports them, so any generated name equal to one of them
  breaks the build: a type `Character` makes `Character.toString(…)` call
  into the user's record, a module `….String` makes `String.join` resolve to
  its own class. The Java audit (audit/java/REPORT.md, N2) found eight
  places that printed a `java.lang` name literally, past the one function
  (`jdk`) that qualifies a name when a module type takes it. Every JDK name
  now goes through it; `Fixtures/JavaNames/` names a type, a function and a
  module after each of them, and javac checks the snapshot. Shadowing is per
  scope, not per module (N1): a constructor is a record nested in its sealed
  interface and hides a type of its name only inside that body, an enum
  constant or a record component obscures a type in `Codecs.NAT`-style
  expressions only in its own body, and a module class hides `java.lang`
  types in its whole package (same-package classes beat `java.lang`'s
  implicit import). The printer keeps the names each nested body binds
  (`Ctx.scope`) and qualifies JDK, runtime and module types there
  (`Shadow.Payment` inside `Response`), so ordinary names keep their
  simple form everywhere else. A type parameter hides a type too (N3:
  `pick<A>(A a, A y)` with a structure `A`); Java renames the parameter
  (`A_`). TypeScript has the same bug (`pick<A>(a2: A, y: A)` fails tsc),
  so that fixture, `Fixtures/JavaTypeVars.lean`, is Java only for now.
- **Decoders and refinements (2026-12-05).** Lower erases `Fin n` to a
  `Nat`, `Vector α n` to an array and proof fields entirely: right for
  code, where the proofs have done their work, but a decoder is where
  values enter from outside, and the Java audit (H5) built a `Table` with
  `cursor = 7` that crashed `t.cells[t.cursor]`. Lean itself has no
  `FromJson (Fin n)` or `FromJson (Vector α n)`, and `deriving FromJson`
  fails on a structure with a proof field, so Lean's answer is simply that
  such JSON denotes no value. Bounds that are numbers ride on the IR field
  (`Field.refine`, a tree mirroring the `Ty`); everything else (proof
  fields, bounds that are other fields, subtypes) becomes a proposition
  over the constructor's fields. leanto adds `fun fields => decide p` to the
  environment as `T.<field>_ok` and lowers it like any function, so the
  check is Lean's own decision procedure in every language; if
  `Decidable p` has no instance or the decision does not translate, the
  codec is refused (at `leanto gen`, not `@[leanto]`: `--no-codecs` users
  are unaffected). A surprise: `Std.Legacy.Range` (behind `for i in
  [a:b]`) has a proof field `step_pos`; the checks are generated only for
  types that get a codec.
- **Java packages are global (2026-12-05).** Audit K1: two libraries
  generated separately each wrote `lean.Lean` (the Lean library helpers that
  library needs: a different set each time) and `leanto.rt`, so whichever
  came first on the classpath broke the other (`NoSuchMethodError`), and
  JPMS refuses the split packages outright. Go has the same issue solved by
  `--module`; Java now has `--package <prefix>`. With `--runtime file` the
  runtime goes under the prefix too, so libraries from different leanto
  versions can coexist; with `--runtime package` they share the versioned
  jar, which the compile-time `Rt.VERSION_<v>` check already pins to one
  version. The generated `Fn<k>` interfaces (k > 6) are not in the jar, so
  they go under the prefix in both modes. Without a prefix nothing changes
  (the snapshots are byte for byte the same).
- **Java: copying at the boundary needs to know which lists are leanto's
  (2026-12-05).** Audit H1–H3: host lists passed in were stored and
  returned as is. `List.copyOf` at every entry is free only for the JDK's
  own immutable lists, not for the `Collections.unmodifiableList` wrappers
  the runtime returned (a host can wrap its own `ArrayList` the same way),
  and record constructors run on every internal `new`, where a copy per
  construction would make the in-place field updates (Leanto/Own.lean)
  O(n) per step. So the runtime now marks what it builds: `Rt.Frozen` (a
  view of a list nothing else changes) and `Rt.Owned` (the `ArrayList`
  updated in place, whose public mutators throw). The check at entry and in
  compact constructors is then `instanceof` (O(1)); only host lists are
  copied. `bin/test --perf` is unchanged.
- **Big numbers in JSON, per language (2026-12-05).** Audit J3: decoding a
  `Nat` of 10⁶ digits took 24 s in Java (`new BigInteger(String)` is
  quadratic). Measured in every language before the fix (decode / encode
  of 10⁶ digits): Ruby 0.06 / 0.09 s (GMP), TypeScript 0.1 / 0.25 s, Go
  1.3 / 0.25 s (`SetString` quadratic), Rust 25 / 0.4 s (the parse was
  fast after all: the JSON string scan called `str::from_utf8` on the rest
  of the input for each character), Java 24 / 1 s, and Python failed past
  4,300 digits: since 3.11 `int(str)` and `str(int)` raise `ValueError`
  beyond `sys.get_int_max_str_digits()`, a process-wide setting a library
  must not change. Splitting the digits (`hi * 10^k + lo`, k a power of two
  times 1,024, powers of ten cached per call) lets the languages'
  Karatsuba/Toom-Cook multiplication do the work: Java 0.56 / 1 s, Go
  0.2 / 0.26 s, Rust 0.19 / 0.4 s, Python 0.9 / 1.7 s (chunks of 4,000
  digits, `divmod` to print).
- **JSON nesting limits, per language (2026-12-05).** Audit J1: 10,000
  nested arrays overflowed Java's stack. Measured on the generated `Tree`
  codec (an object and an array per level) before the fix: Rust aborts
  (test thread, 2 MB) between 2,000 and 10,000 levels, Ruby raises
  `SystemStackError` from 2,000 (and `JSON.parse` itself at 100,000 with
  `max_nesting: false`), Python `RecursionError` from 10,000 (`json.loads`
  recurses in C with its own limit, whatever `sys.setrecursionlimit`
  says), TypeScript `RangeError` from 10,000 (V8's `JSON.parse` is
  iterative; the codecs are not), and Go, whose stacks grow, was killed at
  100,000 for memory: each level builds its path string (`$.children[0]…`),
  so the paths alone are quadratic. All six now stop at 512 levels, a common
  default (Ruby's is 100, Rust's serde_json 128, Go's encoding/json 10,000).
  Python's check walks the parsed value again (about 4× `json.loads` on
  bracket-heavy text, skipped when the text has at most 512 brackets).
- **More Rust fixes (2026-12-05): audit/rs R13, R15, R18, audit/fuzz
  FZ-12, FZ-14, type parameters named like types.**
  - *R13/R15.* An `@[leanto]` function's Rust doc comment now carries its
    Lean docstring and, under "Requires", the hypotheses and `Fin`/subtype
    parameters its signature lost (`FnDecl.doc`, `FnDecl.requires`).
    Types, fields and constructors still get no docs.
  - *R18.* Arithmetic results borrow nothing either, so
    `List::cons(acc.length() + i, acc)` moves `acc`.
  - *FZ-14.* `match o { None => None, Some(_) => o }` prints as `o`,
    `Ok(a) => Some(a), Err(_) => None` as `.ok()` (and `.err()`), and
    `Option.map` of the identity as the option: clippy's `question_mark`,
    `manual_ok_err`, `map_identity`. Fixtures/Fuzz.lean has its three
    shapes back.
  - *FZ-12* no longer reproduces after R2's depth limit (its
    tests/fuzz/expected.tsv lines are removed). The JSON paths are still
    built eagerly, but at most 512 levels deep.
  - *Type parameters.* `α` printed as `A` shadowed a crate type `A` (E0574,
    found from the Python fixer's Fixtures/PyOnly.lean). A type parameter
    is now `A_` (`A__`, …) when a type of the crate has its name; bin/test
    builds Fixtures.PyOnly as a Rust crate too.

- **Rust audit fixes in the printer and lowering (2026-12-05, audit/rs
  R1, R3, R4, R5, R7, R12).** Each with a regression replayed in all six
  languages unless it is Rust-only.
  - *R1, `set!` copied the array.* `movable` refused to move `arr` in
    `rt::panic_unless(i < arr.length(), …, arr.clone().set(…))` because an
    earlier read borrowed it. A read under a primitive whose result borrows
    nothing (comparisons, sizes, `contains`) is finished before anything to
    its right runs, so it no longer blocks a later move; `panic`/
    `panic_unless` print their value argument owned, and by-value receivers
    (`xs.set`, `m.insert`, `s + …`) are owned positions, also in a struct
    literal (a finished read is never printed as its `..base`). The
    borrow checker verifies every move. `perf.setLoop`, `setField`,
    `stepLoop` and the new `perf.setFor` now grow as Lean's in Rust.
  - *R3, recursive fields were `Box`es:* a clone of a subtree copied it
    whole (probe BoxClone at 10,000 nodes: 1.5 s; now 2 ms, linear;
    `perf.recShare`). They are `Arc`s, moved out with
    `Arc::unwrap_or_clone`. Recursive `Drop`/`==` remain (limitations.md).
  - *R4, untyped literals.* `[1, 2] : List UInt8` printed
    `Nat::from(1)`: the printers now pass the expected type down (cons
    tails, push receivers, map keys and values, `map_get_d` keys, a generic
    call's parameters unified with the expected result first, a list mapped
    by a closure). Go and Java had the same gaps for the mapped list, the
    generic call and the map key (Fixtures/Literals.lean).
  - *R5, a loop whose closures capture its variables stayed recursive.*
    Turning it into a loop everywhere gave wrong results in TypeScript (the
    closures saw the last value), so `Lower` still keeps it recursive and a
    Rust-only IR pass (`tailLoops`) makes it a loop: Rust's `move` closures
    capture a clone (Fixtures/LoopClosures.lean; 300,000 iterations on a
    2 MiB thread in tests/rs).
  - *R7, `Array.modify` in a loop.* Lean's inlined `modifyMUnsafe` stores
    `unsafeCast ()` in the slot while `f` runs; the IR carried
    `array_set b i ()` (Rust: `b.set(&i, ())`, TS: `undefined`). Storing
    `()` changes nothing anyone reads, so the IR drops it
    (`dropUnitStoresE`; Fixtures/Modify.lean).
  - *R12.* An empty-collection default prints `unwrap_or_default()`
    (Fixtures/Defaults.lean, under the fixture crate's clippy gate).
  - *Not reproduced:* a one-arm `match` failing clippy's `single_match`
    (probe audit/rs/Probe/Match1.lean: seven shapes, `-D warnings` clean).

- **Rust moves one field while another is still to be read (2026-12-05,
  audit/rs R21).** `{ o with inner := { o.inner with buf := o.inner.buf.push x } }`
  in a loop (`perf.nestedField`) printed `let x2 = o.inner.clone();`:
  liveness was by variable, and `o.name` was read after `o.inner`, so `o`
  was live and its field could not move; the push then copied the array
  (O(n) per step, ×7 per doubling in the audit). Rust allows a partial
  move (the generated types have no `Drop`) as long as the variable is not
  used whole afterwards. The live sets now hold field paths (`o` or
  `o.inner`, keys `pathKey`): a one-field read moves when no overlapping
  path of its variable is live. Whole reads stay whole: a variable passed
  or captured, and one a structure literal may print as `..x` or
  `..x.clone()` (`baseReads`, `constructP`'s rule: at least 2 fields, and
  half, copied from it), so a partly moved variable is never cloned or
  passed. Deeper paths (`o.a.b`) still move only when nothing of `o` is
  live. Generated `let x2 = o.inner;`, and the fixture crate has 30 fewer
  clones (pair components `let fst = x.0;`, `match p.msg`,
  `version_compare(v, c.version)`, `..s` in place of `..s.clone()`); the
  borrow checker accepts all of them (cargo clippy, cargo test).
  `bin/test --perf`: Rust's growth exponent on `perf.nestedField` is 0.97
  (Lean 1.04), 0.37 ms per call at n = 16,000 (Lean 6.6 ms); the audit
  measured ×7.1 per doubling before.
- **Rust borrows read-only string parameters (2026-12-05, audit/rs R16).**
  Rust cloned a `String` passed by value to a function and used again:
  `leanto_impl_pos_prev_(s.clone(), p)`, so each call of the `Option` and
  panicking position functions (`get?`, `next?`, `prev?`, `pos?`, `get!`,
  …, `Leanto.Impl` functions) copied the string (the 2026-12-0x positions
  entry below left them O(n)). A `String` parameter is now `&str` when the
  function only reads it (`borrowedParams`): every occurrence is an
  argument the printer prints by reference (`refArgs`: the `rt::str_*`
  functions, `==`, a panic message, the right of `+`) or is passed on to
  another borrowed parameter (a greatest fixed point over the call graph,
  so recursive functions keep borrowing), no closure mentions it, and
  nothing assigns or rebinds it. Inside, it is read without another `&`
  (clippy's `needless_borrow`); callers pass `&x`, the borrowed parameter
  itself, or a literal `"…"`. The ownership analysis counts an argument to
  a borrowed parameter as a borrow that lasts through the call, so
  `f(&x, x)` clones the second. A function with a borrowed parameter is
  never eta-reduced into a function value (`|s| f(&s)`). Public
  (`@[leanto]`) functions borrowed too at first, but that changed the
  signature every host calls (bin/corpus's harness, which passes `String`,
  failed to build on every task), so only crate-internal functions borrow;
  a public one passes `&x` on to them. In the fixture crate (with public
  functions included) 108 parameters became `&str`, and 45 fewer
  `.clone()`s remained. Benchmark
  `perf.posOpt` (Fixtures/Perf.lean: a walk with `p.get?` and `p.next?`)
  measures it: growth exponent 0.99 in Rust (Lean 0.95), 0.38 ms per call
  at n = 16,000 (Lean 15.7 ms); not measured before the change, when each
  step copied the 16,000-character string twice.
- **External review of the Rust backend (2026-12-05).** Eight claims from
  a review (Gemini), each reproduced against Lean before any change.
  (1) Confirmed, fixed: `usesBigint` missed the string position functions
  (`str_utf8_size`, `str_get`, `str_is_valid`, `str_prev`, `str_extract`,
  `str_find`, `str_rev_find`, `str_find_str`), gated with `Nat` in rt.rs;
  their `Nat` offsets need never be named, so a crate on positions alone
  kept `bigint` off and failed with E0425. They now turn `Nat` on
  (Fixtures/PlainStrPos.lean, which bin/test builds with clippy).
  (2) Confirmed, fixed: `inlineNamed` saw a parameter held inline only
  as a field `α`, `Option α`, pair or `Except`, not as `Wrap α` of
  another type that holds it inline, so `inductive Held | link (next :
  Hold Held)` with `structure Hold (α) where w : Wrap α` was not boxed
  (E0072 in a probe). `inlineParams`/`inlineVars` now follow named types
  (with a visited list); Fixtures/Trees.lean `trees.held`, 200 deep.
  (7) The mechanism is wrong, but a nearby failure is real, fixed: the codec
  `Ord` bound (`mentionsVar … true`) never applies, since Lower rejects a
  map or set keyed by anything holding a type variable, and generic
  functions take their `BEq`/`Ord` as arguments, not as trait bounds. But
  a `[BEq α]` function comparing `Option α`s calls `instBEqOption inst`,
  whose closure needs `α: Send + Sync + 'static`, and had only `Clone`
  (E0277 in a probe). Which functions need the bound is now a fixed point
  over calls (`staticFns`); Fixtures/GenericOption.lean `generic.hasSome`,
  with a generic caller.
  (4) Confirmed, fixed, and wider than claimed: rt.rs `describe` wrote a
  whole number as `x as i64`, which saturates from 2^63 (`1e20` read
  "9223372036854775807"; JavaScript: "100000000000000000000") and, below
  that, kept digits JavaScript drops (`2^60`: "1152921504606846976" for
  "1152921504606847000"). Rust's `Display` for `f64` writes the shortest
  round-trip digits then zeros, as JavaScript does below 1e21; references
  from node, tests/rs/tests/codec.rs.
  (8) Confirmed (the element's count, not the list's), fixed: `List::modify`
  cloned `self[i]` and then wrote `f(x)` back, so `x` was shared with
  the slot and an `f` updating it copied it: 100 element clones per
  call on an unshared array of a 100-element array (counted with a
  `Clone` that counts, tests/rs/tests/ownership.rs). It now moves the
  element out (`swap_remove_back`, then `push_back` and `swap`, O(1)).
  `Map::modify` has the same shape (`get_opt` clones the value before
  `insert`): not changed here.
  Not reproduced, unchanged: (3) `i53_min`/`i53_max` do pass
  `Ty.bounded false` as the operands' expected type, but nothing prints
  it (an `Int53` literal carries `i64`, a lambda its own types): a probe
  of literals, negations, generic calls and lambdas under `min`/`max`
  compiled and matched Lean on 49 lines. (5) audit/rs/pos, extended to
  search from `size + 10` and `2^64 + 3` and for the whole string and a
  longer one: all 1034 lines match Lean. (6) no `--`: `-(-x)` on
  `Int53` is `neg_i53(neg_i53(x))`, on `Int` `-(-&x)` (the guard for
  clippy's `double_neg`); clippy clean. Found on the way, not fixed: a
  generic call passing two closures (`pick c (fun z => z) (fun z => -z)`)
  fails with E0308, two closures of different types for one parameter.
- **Rust traits follow hand-written instances (2026-12-05, audit/rs R8).**
  Every generated type derived `PartialEq, Eq, PartialOrd, Ord, Hash`; a
  host comparing `Probe.Eq.Key` (case-insensitive `BEq`) with `==` got
  `false` where Lean's `==` is `true`. Lowering (with `traits`, for `--to
  rs` only, so the other languages' output is unchanged) now finds each
  user type's `BEq`/`Ord`/`Hashable`/`Inhabited` instance (`synthInstance`)
  and tells derived from hand-written ones: a deriving handler's instance
  is `C.mk T instCT.f` whose auxiliary function is named after the
  instance and has hygienic parameter names (`beqT✝` in older Lean), a
  library instance (`instBEqOfDecidableEq`) is structural too, and a
  hand-written `BEq` that `nonValueBEq?` proves field-wise counts as
  derived (so map keys keep their `Ord`). Hand-written ones are lowered,
  trying each and rolling the state back if it fails (Key's
  `hash (lower k.name)` does not translate: no `Hash`), and recorded in
  `IR.Module.traitImpls`; the instance functions are kept reachable only
  when their type is kept. Choices: `Hash` follows `Hashable` only when
  `==` is hand-written (with a structural `==` the derived `Hash` agrees,
  which is all `Hash` promises, and needs nothing lowered); a hand-written
  `BEq` without `Ord` or a translatable `Hashable` gets no `Ord`/`Hash`
  rather than a structural one that contradicts it (Rust requires
  `a == b` ⇒ `cmp == Equal` and equal hashes; the generated `Map` is a
  `BTreeMap`, but keys with such a `BEq` are rejected already); an `Ord`
  with a structural `==` breaks `compare`'s ties field by field, because a
  coarse `Ord` (by priority) would otherwise make the generated `Map` and
  a host `BTreeMap` merge keys Lean's `HashMap` keeps apart. Missing traits
  propagate to the types holding them. Fixtures/UserInstances.lean and
  tests/rs/tests/user_instances.rs check `==`, `cmp`, `<`, `sort`,
  `BTreeSet`, `HashSet` and `Default` against Lean's results
  (tests/vectors/userinstances.json). Open: generic types (the instance
  takes its parameters' instances: no trait at all from a hand-written
  one), and types copied per `Option` depth (still derived).
- **Cargo.toml: MSRV, license, additive features (2026-12-05, audit/rs
  R17).** rt.rs uses let-chains, stable in Rust 1.88 (edition 2024 alone
  says 1.85): checked with rustup toolchains 1.87.0 and 1.88.0 on the
  Fixtures crate, which 1.88 builds and 1.87 rejects with 20 E0658 "`let`
  expressions in this position are unstable" (with `rust-version` set,
  cargo now stops 1.87 with "requires rustc 1.88" first). The `bigint`
  feature was not additive: a crate using `Nat` had it on by default and
  failed to build without it. Two fixes were weighed: gate the generated
  code too (every `Nat` function behind `cfg`, so the crate's API changes
  with a feature), or have no feature where the code needs it (chosen): such
  a crate depends on num-* plainly and its copy of rt.rs drops the
  `#[cfg(feature = "bigint")]` lines, so it builds the same with any
  features. A crate without `Nat`/`Int` keeps the optional feature, off by
  default, which only adds to `rt`. bin/test builds the Fixtures crate with
  `--no-default-features` and the plain-numbers crate with
  `--all-features`. runtime/rs/Cargo.toml (not built by the tests) now has
  the same optional feature, on by default there, so it builds both ways.
- **Module file names collide (2026-12-05, audit/rs R6).** Every backend
  derives a module's file from its name, and the renamings are not
  injective: Ruby, Python and Rust snake-case each component (`HTTPServer`,
  `HttpServer` and `Http_Server` are all `http_server`), Go lower-cases it
  (`httpserver`), Java lower-cases the package and puts a one-component
  module in a package of its own name (`A` and `A.A` are both `a/A.java`).
  `leanto gen` wrote both files to one path and the second won: the audit's
  probe returned `[8080, 8080]` where Lean returns `[80, 8080]`. Fields and
  functions already had this check in Lower.lean; module paths are checked
  once, in Leanto/Backend/Paths.lean, for every target, with each backend's
  own path function and a case-insensitive comparison (TypeScript's
  `HTTPServer.ts` and `HttpServer.ts` are one file on macOS), plus a check
  over every file of the run (a top-level `Runtime` module would overwrite
  Ruby's `runtime.rb`). Rejecting, rather than renaming the second module
  (`http_server_2`), keeps host-visible paths a function of the module name
  alone. Tests: `#guard_msgs` in Fixtures/ModuleClash.lean (case-only pairs
  cannot be committed as files, macOS checkouts would merge them) and
  tests/errors/ModuleClash.txt, `leanto gen` on modules differing by an
  underscore in all six languages.
- **Rust audit fixes at the host boundary (2026-12-05).** Six findings of
  audit/rs/REPORT.md, each with a regression test in tests/rs:
  - *R2, nested JSON aborted the process.* `JsonParser::value` recursed
    once per `[`/`{`: 20 KB of `[` on a 2 MiB thread was a stack overflow,
    an abort no `catch_unwind` stops. The parser now stops at 512 levels
    with a `DecodeError` (`rt::MAX_JSON_DEPTH`; serde_json stops at 128);
    tests/rs/tests/json_depth.rs decodes 1,000,000 levels on a 256 KiB
    thread. Encoding deep values of recursive types still recurses (R3).
  - *R9, `Nat53`/`Int53` past the bound.* A host's `u64::MAX + 1` panicked
    in a debug build and wrapped in a release one, `-i64::MIN` too. Each
    operation now computes in 128 bits and saturates like `Nat53.ofNat`/
    `Int53.ofInt`; `-x`, `toInt53` and `toNat53` are runtime functions.
    tests/vectors/Bounded.lean writes Lean's definitions over `Nat`/`Int`
    (checking first that in range they are `n53Ops`/`i53Ops` exactly) at
    values up to 2^64 − 1 and −2^63.
  - *R10, decoding a long `Nat` was quadratic* (4 s for 400,000 digits),
    twice over: num-bigint's decimal parse, and the JSON string parser,
    which validated the rest of the input as UTF-8 at every character.
    Now 0.06 s (audit/rs/host nat_digits: ×2.4–2.9 per doubling, from ×4):
    the digits are parsed by halves against cached powers of ten
    (`parse_decimal`), and a character reads only its own bytes.
    tests/vectors/Digits.lean has Lean's remainders of 1,000- to
    10,000-digit numbers.
  - *R20, searches from a mid-character position panicked* (`s[i..]`).
    Lean 4.36 searches from a `String.Pos.Raw` through
    `Substring.Raw.toSlice?`, which is `none` unless the offset is a valid
    position: so `str_find`, `str_rev_find` and `str_find_str` now return
    `None` for such an offset (and past the end). audit/rs/pos compares
    them with that at every byte offset of six strings (786 lines agree)
    and now calls runtime/rs/rt.rs itself. The other runtimes are not
    checked at such offsets.
  - *R11, function values and codecs were not `Send + Sync`.* Closures are
    now `Arc<dyn Fn(…) + Send + Sync>` (Lean's are pure; a generic function
    with closures bounds its parameters `Send + Sync`), so is `Codec`, and
    the codecs of types without parameters and of the runtime's types are
    built once in a `LazyLock`. `clippy::arc_with_non_send_sync` is no
    longer allowed.
  - *A constructor field named `out`* shadowed the Rust encoder's buffer
    (`Ctor { out } => … out.push(…)`): the generated codec did not compile.
    A union's fields are now bound to `f0`, `f1`, …, which no field can
    shadow (a field named `f0` is bound as `f0: f1`). Fixtures/CodecNames.lean
    has fields `out`, `v`, `j`, `o`, `path`, `e_a`, `f0`, `f1` in a union, a
    structure and a generic union; every language generates and compiles
    them, tests/rs/tests/codec_names.rs checks Lean's encoding. Writing it
    found two TypeScript bugs, not fixed here: a `let` bound to a list of a
    union's constructors (`let xs := [Sink.buf …, .read …]`) is a `const`
    without a type, whose `tag`s widen to `string` (tsc error); and a local
    named like a function of the module (`let sinks := sinks k`) shadows it
    in its own initializer (tsc error).
- **The TypeScript audit's fixes (2026-12-05).** audit/ts/REPORT.md ranked
  19 findings; REPORT.md now marks each fixed, partly or not. What was
  learned fixing them:
  - *Partial application was a Lower bug, not a TypeScript one (#1).* A
    function value applied to fewer arguments than its type takes
    (`xs.filter (f k)`) was lowered to a call with too few arguments in all
    six languages; constants were eta-expanded (`applyConst`), local
    function values were not. Lean's own `List.eraseDups` does this in its
    loop, so it crashed on every type. `applyVar` compares the arguments
    with the variable's IR type. No fixture had a partially applied
    parameter, so bin/test never saw it.
  - *JSON names belong in the IR (#2).* Generated identifiers are
    `localBase` of the Lean name (`δ` is `d`, `x'` is `x_`, a leading `_`
    dropped), and every backend's codec used that identifier as the JSON
    key, so none of the six read Lean's JSON for such a field. Fields,
    constructors and enum constructors now carry Lean's own name
    (`Field.jsonKey`, `Ctor.jsonTag`), set by Lower exactly as
    `deriving Leanto.EncodeJson` writes it; the backends use it for keys
    and tags only. (The same bug was fuzz FZ-03, fixed the same way in
    parallel; the merge kept that implementation.) A TypeScript object literal must not write
    `"__proto__": v` (it sets the prototype): it is computed.
  - *A brand, not a guard alone, for host maps (#3).* A host
    `new Map([[{x, y}, v]])` type-checked as a generated map and compared
    keys by identity. Generated map types are now `rt.HashMap<K, V>`, a
    `ReadonlyMap` with a type-only brand (a `declare`d `unique symbol`
    property on `PMap`, erased at run time), and `map_get`/`map_contains`
    go through `rt.mapGet`/`rt.mapHas`, which throw on an object key and a
    map that is not the runtime's. Still open: a key with an extra property
    hashes differently from the same key without it (`keyOf` reads every
    own property; a per-type key function from the codecs' field lists
    would fix it and the ~4.6× cost of structure keys, #18).
  - *Fixtures in six languages find bugs in the others.* The fixtures
    written for TypeScript findings (Fixtures/JsonNames, Collide, Printing)
    run in every language through `Fixtures.Cases.run`, and found: Ruby
    silently replacing one of two classes whose names collide (`P₁`, `P₂`);
    Go failing to compile a generic structure whose type parameter
    capitalizes like a module type; and Ruby passing the wrong argument
    when an unused parameter's `_` prefix produced a duplicate name (Ruby
    accepts duplicate `_`-prefixed parameters, and the first wins). The
    last came from `localBase` itself: `η` was `_`, `ηη` `__`. A name no
    longer starts with `_`.
  - *Bugs found by generating real code (2026-12-04 entry, RaftKit).* A
    pair's unused half was bound whenever Lower took a pair apart (TS6133);
    a loop temporary copying a reassigned variable needed a type (TS7022);
    `Std.HashMap.insert` takes `BEq`/`Hashable` as plain implicit arguments,
    so a `BEq Nat` instance shared with `!=` was passed on as a value
    (`rt.map_insert(inst, …)`). Each now has a `print.*` case.
  - *An external review's hypotheses, checked.* Confirmed and fixed:
    `HashMap.union` keyed a plain map's object keys by identity (only past
    the brand now); `all`/`any`/set equality copied the whole map before
    the first test (a scan in place, with updates during the scan copying);
    the `_` prefix collision above. Not reproduced: `??` mixed with `||`
    or `&&` without parentheses (wrong precedence in the printer, fixed
    anyway, but Lean's compiler turns `Bool` `getD` into a `match`, so no
    Lean source reached it); `strFindStr` at a start past the end or with
    an empty pattern (its start is always a valid `s.Pos`; vectors with
    `""` from every position agree with Lean).
  - *USize is UInt64 (#7).* Lean's `for x in arr` reads the array by a
    `USize` index, which is why `USize` was lowered as `Nat`; that made
    user `USize` arithmetic never wrap. It is now `.uint 64` (leanto
    assumes a 64-bit platform; Fixtures/USizes.lean checks
    `System.Platform.numBits`), and a pass keeps the loop's own index and
    size `Nat`, so loops generate the same code. Lean shares (CSE) a
    `USize` literal or `xs.usize` between the loop and user code, so the
    typing is per use, not per variable.
  - *Codec depth (#9).* Generated codecs recurse as before (the fast path)
    and, when that overflows, start again on an explicit work stack
    (generated `encodeSteps`/`decodeSteps` generators); a remaining
    overflow is a `DecodeError`. A wrapper layer around every codec call
    made the fast path 2–3× slower (megamorphic calls); an inline flag
    check does not. Node 24's `JSON.stringify` itself overflows on deep
    values (about 4,000 levels of a tree, fuzz FZ-05, where the fuzz
    driver's own `stringify` was the last crash), while `JSON.parse`
    takes 10^6: `rt.stringifyJson` writes at any depth. The other
    languages' codecs still recurse on the native stack (fuzz FZ-08 to
    FZ-13).
  - *A byte-order mark is a character (fuzz FZ-04).* `new TextDecoder()`
    drops a leading U+FEFF; positions decoded from UTF-8 lost it
    (`ignoreBOM: true` now).
  - *Runtime findings (#4, #5, #6, #13, #16, #17).* A UTF-16 `indexOf`
    match of well-formed text is a code-point match, so string search
    needs only the byte↔UTF-16 conversion of its start and result. An old
    map version reaches every later one through the undo chain (Baker's
    trick); every ~2n updates the newest copies once and cuts the chain,
    so a kept version holds O(n) (Ruby, Python, Java and Go had the same
    design and the same retention: fixed 2026-12-06, see that entry). A
    module-level cache of host strings is scoped to one synchronous run by
    a queued microtask.
    esbuild keeps a class whose method key is a call (`[Symbol.for(…)]`),
    and everything it references. Node's `deepStrictEqual` sees only own
    enumerable properties, so any two maps with private storage are
    "equal": `rt.mapEquals`/`rt.toMap` are the way to compare them.
  - *Still open:* a structure key with an extra property (#3, and the
    ~4.6× cost of structure keys, #18: both want a per-type key function);
    `PMap extends Map` (#6); exported owned variants for host-driven step
    loops (#10, documented in costs.md); a dev-mode argument check in
    generated code (#15; `rt.uint`/`rt.str` added); readability (#19).
- **Tree and mutual recursion off the host's stack (2026-12-05).** Only
  recursion with one self call per step was a loop (Unrecurse); tree
  recursion (`l.size + 1 + r.size`) and mutual recursion (`isEven`/`isOdd`,
  an evaluator over `mutual` term and statement types) used the host's call
  stack, so a degenerate tree 100,000 deep crashed TypeScript, Python, Ruby
  and Java where Lean runs it. Leanto/Machine.lean handles each *group* (a
  strongly connected component of the call graph, found after every
  function is lowered: `Lower.machinePass`).
  - *Design.* Each function of the group becomes a loop over all the
    group's bodies, with a state number (`pc`) and one stack per type (a
    frame's saved locals, a callee's arguments and its result nest
    strictly, so typed stacks need no tuples or casts and every local is
    initialised where it is declared). Calls nested in expressions are first
    bound to locals in evaluation order; code after an `if` or `match` whose
    branch calls is copied into each branch, so every continuation ends in
    a `return` or a jump. A call in tail position only pushes its arguments
    and jumps: mutual tail calls are a loop with a state switch and no
    frames. Considered and not taken: CPS with closures (an allocation per
    call, and closures that capture loop variables in Python and Ruby);
    trampolines (only tail calls); one shared machine per group (members
    return different types, and the IR has no sum type to return).
  - *Shallow calls.* The machine alone made ordinary code slower. Measured
    with `bin/test --perf` at n = 16,000, ms, old recursive code → machine:
    `treeSmall` (n/7 trees of 7 nodes) TS 1.0 → 1.5, Ruby 21 → 70, Python
    22 → 113, Java 2.1 → 3.0, Go 1.2 → 2.1, Rust 1.2 → 5.8; `treeBalanced`
    and `evalSmall` 1.2 to 4.5 times. So a group with calls that are not
    tail calls keeps its own recursive code with a depth counter (`f` calls
    `f.rec x 0`; each call is `if depth < 200 then g.rec a (depth + 1) else
    g.loop a`), and only a subtree below depth 200 runs in the loop
    (`g.loop`). After, the same benchmarks: `treeSmall` TS 0.97, Ruby 22,
    Python 24, Java 0.89, Go 1.8, Rust 1.2; `treeBalanced` 0.41 / 10 / 13 /
    0.52 / 0.62 / 0.74; `evalSmall` 1.3 / 29 / 35 / 1.7 / 1.4 / 2.5: the
    old code's times, within noise. 200 leaves Python (1,000 frames) room
    for its caller.
  - *Which functions.* Every mutual group; tree recursion only when a
    member takes a value of a recursive type (a tree, a list of trees):
    tree recursion over numbers (`fib`) is exponential, never deep, and
    stays as it was. A call inside a lambda (`cs.attach.map fun c =>
    c.depth`) leaves the group as it was.
  - *Growth* (`bin/test --perf`, exponents of n, Lean / TS / Ruby / Python
    / Java / Go / Rust): `treeDeep` (a path n deep) 1.01 / 1.07 / 1.02 /
    1.03 / 1.02 / 1.18 / 1.03; `mutualDeep` 0.98 / 1.07 / 1.03 / 1.03 /
    0.64 / 1.50 / 1.03 (Go unjudged, between classes; linear in the
    previous run, 1.09); `evalDeep` 1.01 / 1.06 / 1.03 / 1.05 / 1.02 / 1.42
    / 1.03; the shallow ones 0.95–1.19. Before, the deep ones were not
    measurable: 16,000 deep is past Python's 1,000 frames and JavaScript's
    about 10,000 (not re-run on the old code).
  - *Rust.* The loop first cloned every tree it matched (`match x.clone()`):
    the ownership analysis is not path-sensitive on `pc`, so a parameter
    carried across iterations is live at every `match`. Every member now
    takes its arguments from the stacks into fresh locals, `let v :=
    stack_top s; s := stack_pop s` prints as one `s.take_last()` (no clone;
    existing Unrecurse loops benefit too), and in the arm of a constructor
    without fields the scrutinee is rebuilt (`BTree::Leaf`) rather than
    kept (`.leaf => .leaf` returned `x`, which kept it live: `mirror` was
    cubic). Rust's derived `Clone` and `Drop` of a `Box`ed tree recurse by
    themselves: tests/rs runs the cases on a 512 MiB thread, and a separate
    test runs the loops on the default 2 MiB test thread
    (`deep_recursion_needs_no_stack`).
  - *Code size.* Each member of a group holds a loop over every member's
    body, and keeps its recursive form: Fixtures/Trees.lean's TypeScript
    went from 642 to 3,298 lines (groups of two and three exported
    functions).
  - *Fixtures* (Fixtures/TreeRec.lean, `rec.*` in all six languages):
    size, sum, depth, mirror, a capped sum (a call in one branch) and a
    pair built after both calls, on left and right paths and a zigzag
    100,000 deep and complete trees; Fibonacci on `Nat` and on a `Peano`
    type; `isEven`/`isOdd` at 1,000,000; mutual functions of different
    result types; a mutual evaluator and size over mutual `Term`/`Cmd`
    types, nested 100,000 deep to the right, to the left and through
    statements. `trees.even` and `trees.chain` now run 50,000 and 100,000
    deep. Lean's interpreter computes them all (at 1,000,000 its own stack
    overflows on `Cmd.size`, so the nested cases stop at 100,000).
  - Also: `index_lt` (the depth test), `stack_take` (Rust), `Nat.log2` has
    no primitive (Fixtures/Perf.lean has its own), clippy's
    `needless_late_init` allowed in the generated crate (a join point next
    to a branch that jumps, which Unrecurse also produces), Java's
    redundant `(long)` cast on an `n53` literal.
  - Corpus rerun: 164 of 170 lowered, 161 correct in all six languages, as
    before.
- **The Ruby audit's findings, fixed (2026-12-05).** audit/rb/REPORT.md
  (14,306 checks against Lean) found 21 issues; #2-#6, #8, #9, #11-#17 and
  #20 are fixed, each with checks in tests/rb/host (a host project like
  tests/host whose Lean names collide with Ruby's: a type `Leanto`, modules
  `Shelf.String`, `Shelf.Array`, a root `Comparable`, a second library),
  expected values computed by Lean. #1, #7 and #10 (shared code, Lower)
  are being fixed separately; #18 and #21 are documented (limitations.md);
  #19 (style) is open apart from the literals (#5).
  - *Absolute names.* Ruby resolves a constant through the lexical scope
    first, so every name the printer writes that it did not define in the
    current module is `::`-prefixed; the RBS printer had the same bug
    (`::Shelf::Array` taken for `Array[…]`) and the same fix.
  - *One runtime per process.* The runtime recognises a copy of itself by
    the hash of its own file and refuses a different one: two trees from one
    leanto share it, two from different versions fail at load, not later
    with an `Ok` that is not an `Ok`. A versioned module per runtime
    (`Leanto::Rt_0_3_0`) would let different versions coexist, but `Ok`,
    `Err` and `DecodeError` are the host's API and would no longer be one
    class.
  - *Constants once.* A parameterless function is computed once and frozen
    (Lean evaluates closed terms once). Own.lean's summaries otherwise say
    a constant's array result is owned by its caller, which would then push
    onto the shared value; `Own.run (sharedConsts := true)` (Ruby only)
    makes no caller own one. Freezing turns any mistake into FrozenError
    rather than a corrupted table. Memoizing in a module instance variable
    broke Ractors (only the main one may set them), so `Leanto::Rt.memo`
    keeps a value per Ractor.
  - *Deep JSON.* Rescuing SystemStackError works when each level's rescue
    can itself overflow: the error propagates up until a frame has room to
    build the DecodeError, so the reported path is where that was.
  - *Names.* Rejecting clashing exported names (`countBelow`, `CountBelow`)
    would reject corpus program verina_basic_57; they are numbered instead,
    in an order that does not depend on declaration order (the name that
    snake-cases back to itself first), with a warning.
  - *RBS.* rbs 3.8 is in the dev image; `rbs validate` and running the Ruby
    tests under `rbs/test/setup` found no mismatch between the signatures
    and the values the tests pass and get.
- **Soundness loopholes from an external review, checked one by one
  (2026-12-05).** An external review (Gemini) listed hypotheses; each was
  reproduced before any fix, and one commit per item carries a regression
  test.
  - *Confirmed: in-place updates whose other arguments hold the array.*
    Leanto/Own.lean allowed the consumed place to occur in the update's
    other arguments, on the reasoning that they are evaluated first. That
    holds for reads, not for values that keep the array: `a ++ a` became
    `appendOwned(a, a)` (TypeScript: `RangeError: Invalid array length`),
    and `pushOwned(a, () => a.length)` / `setOwned` stored a closure over
    the array it then changed (the generated TypeScript, read before the
    fix; the run died on `selfAppend` first).
    Only a reader's or a fold's array argument outside lambdas counts now
    (`readUses`, like Leanto/InPlace.lean's `borrowsOnly`). The fold
    primitive has five arguments (`f, init, xs, start, stop`): matching
    only three would have lost the in-place push in `pushReads`. Other
    shapes tried: a structure holding the array built beside the push
    (copied, correct), strings built in place (`s ++ s`: immutable,
    correct). Python's `pyright --strict` rejects an unannotated lambda
    inside an array literal (`#[fun _ => 100]`); the fixture uses a named
    function, and that backend gap is left to the Python audit.
  - *Confirmed: `@[csimp]`.* A user `@[csimp] theorem bad : @f = @g :=
    sorry` passed `leanto check` and `gen` lowered `g` for `f` (`useF n` was
    `n + 2` where `f n = n + 1`).
  - *Confirmed: `@[implemented_by]`.* The stored-path check looked for
    calls of `g`; Lean inlines a small `g` (`cube`/`cubeImpl`: the stored
    loop computes `n*n*n + 1` and names neither), and on the early path
    `gen` translated `f` while `#eval` ran `g` (`useFSpec 5`: 10 generated,
    15 in Lean). Decision, as the reviewer suggested: reject any user
    `@[implemented_by]` reached by code, before LCNF. It rejected one
    legitimate thing at first, Lean's own `T.ctorIdx` (implemented by
    `T.ctorIdx._impl` for every inductive, reached through derived `BEq`):
    replacements whose name ends in a `_`-component are Lean's and trusted.
  - *Confirmed: `sorry` in proof arguments.* `Nat53.mk (max53 + 1) (by
    sorry)` lowered; nothing ran `collectAxioms` on lowered code. One
    cached walk over the kernel definitions (`checkTrusted`) now handles
    all three: kernel definitions are not recursive, so it is a DAG walk;
    library declarations are not walked.
  - *Confirmed: duplicate spec proofs and universe levels.* With a good
    and a `sorry` proof of one spec, the `sorry` one was in neither list;
    `theorem t : Spec.p.{0}` counted for a polymorphic `Spec.p`
    (Fixtures/SpecCheck.lean reported nothing before the fix).
  - *Confirmed: pipes.* apps/billing/run.sh's `check | tail -n 1` under
    sh (no pipefail) passed a failing check; apps/billing had no
    `#leanto_check_specs`. The same pattern in bin/test (`cargo tree |
    grep -q`, inside `sh -c`) and tests/explore/run.sh. `bin/test`'s own
    `lake build | grep … || true` is followed by an unpiped build, so it
    masks nothing.
  - *Confirmed: explorer statistics and packing.* `truncated` was
    `count ≥ maxStates`: at exactly the reachable count (Paxos, 2 nodes,
    49696) a search that dropped nothing said truncated and not complete,
    and `--max-states 0` still kept and expanded the initial state. The
    6-byte parent pointer wrapped silently: a state with 65537 events
    replayed event 0 (`#[1]` for the run `#[65537, 65538]`). The state
    index is 32 bits; `bfs` now caps the states it keeps below that, and
    stops with an error past 2^16 events. Raft's `Hashable State` hashed
    the elections as a list while `BEq` compares them as sets
    (reproduced: equal states, different hashes); no explore count
    changed at the tested bounds.
  - *Item 8, `Leanto.Impl`*: see the next entry.
  - *Fuzz findings FZ-01..03 (audit/fuzz/REPORT.md).* Duplicate object
    keys and an `Except` object with both keys were accepted by all six
    (`bin/fuzz --case` repros; now rejected, with one message in every
    language, and their `expected.tsv` lines removed). FZ-03, field names
    that are not identifiers: Lower kept only the generated name
    (`localBase`: `get?` → `get_`), so every codec wrote that. The IR now
    carries Lean's names beside it (`Field.key`, `Ctor.tag`, an enum's
    `tags`; printed in tests/ir only where they differ), and the same holds
    for constructor strings (`on'`, `go'`), which the report did not list.
    Python and TypeScript, whose enum values are strings, use Lean's names
    as the values, so their codecs stay the identity; Go's enum constants
    take them as their string values. `regress.odd` in
    tests/vectors/Codecs.lean checks all six against Lean's encoder.

- **`Leanto.Impl` proved against Lean's library (2026-12-05).** The ~60
  definitions Lower calls instead of a library string function were checked
  only by conformance vectors; Proofs/Impl.lean now proves most of them equal
  to the function they replace, for every argument (the list is in §3.6).
  No definition disagreed with Lean: every attempted proof went through
  without changing Leanto/Impl.lean, so no new vector case was needed.
  - *What made it cheap.* Lean 4.36 ships a large lemma library for
    `String.Slice` and patterns (`Init.Data.String.Lemmas.Pattern.*`):
    `toList_copy_take`, `startsWith_string_iff` (a list prefix),
    `takeWhile_append_dropWhile` with `all_takeWhile` and
    `startsWith_dropWhile` (which pin down `takeWhile`/`dropWhile` as the
    list's), `contains_bool_eq`, `toList_split_bool` (`List.splitOnP`),
    `forIn_eq_forIn_toList` (for `Slice.isNat`'s loop) and the `…_copy`
    lemmas that reduce every `Slice` form to the `String` one. A `Char`
    pattern is `(· == c)` by `rfl` lemmas, so the `…C` proofs are one line.
  - *Positions.* There is no library lemma about `Pos.Raw.get`
    (`utf8GetAux`) or `Pos.Raw.extract` (`go₁`/`go₂`), which leanto's
    position definitions use. The proofs model a valid offset as the UTF-8
    size of a prefix of `s.toList` (`Pos.Raw.isValid_iff_exists_take_toList`,
    `Pos.Splits`) and walk the lists by induction; that covers
    `get?`/`get!`/`next`/`next?`/`next!`/`pos?`/`pos!`/`sliceFrom`/`sliceTo`
    on `String.Pos`. Not done: `prev` (needs `utf8PrevAux` against the byte
    scan), general `extract`/`slice?` (a three-way split by two positions)
    and the `String.Slice.Pos` forms (offsets from the slice's start).
  - *Not done, by cost.* `replace` with a predicate or `Char` (no library
    lemmas), the repeating `String`-pattern functions (`dropWhile "ab"`;
    a `String` pattern has no `StrictPatternModel`, since `""` matches
    without consuming, so `startsWith_dropWhile` does not apply), the
    `String` split and every `splitInclusive`. These stay checked by
    tests/vectors/Semantics.lean.
- **Python audit fixes (2026-12-05).** audit/py/REPORT.md's F1–F15 (one
  commit each; the REPORT marks each). What was learned:
  - *CPython's int ↔ str limit (4300 digits) is a correctness bug for a
    Lean translator*: `toString (2^20000)` raised. `rt.nat_repr` and the
    codecs convert in 500-digit chunks by divide and conquer, below any
    limit a program can set (the least is 640). No cap on decoded digits:
    a million digits take about 1 s each way; bound request sizes.
  - *Deep JSON*: `json.loads`/`dumps` recurse in C and stop a few thousand
    levels down whatever the recursion limit; on `RecursionError` the
    runtime falls back to an iterative parser and writer. Measuring this
    found that decoders built a path string per level, quadratic in depth
    (a 0.5 MB, 19,000-deep value took 907 MB; a hostile 66,000-deep one
    3.4 GB): a `DecodeError` now collects the path's steps as it unwinds
    (49 MB). The recursion limit is raised (to 200,000) and never lowered:
    restoring it raced between threads (12 of 200 deep decodes failed).
  - *PMap reads without the lock*: an update detaches the old version
    (`_data = None`) before changing the shared dict, and a read checks
    after reading that the dict is still its version's. Sound under the
    GIL; the stress test needs dataclass keys (Python `__hash__`/`__eq__`)
    to switch threads mid-read: with int keys a broken variant passes too.
    `k in m` 13x a dict → 3.4x; `get` misses 12x → 2x.
  - *mypy --strict*: 15 of 16 errors were the printer's (a fold's `()`
    initial value typed the accumulator `tuple[()]`; `"".join` typed a fold
    of builders `Iterable[str]`; `a ** b` is `Any`). The last is mypy's:
    solving `A | None` against `B | C | None` gives `A = object`.
  - *External review (Gemini), checked*: the UTF-8 cache's eviction raced
    (`next(iter(dict))`, confirmed: RuntimeError in 7 of 8 threads; fixed
    lock-free); `_deep` mutating the limit per node (half right: only the
    outermost call set and restored it, the race above); F3 making "a second
    module object" (wrong: it bound the module's `__init__` method-wrapper,
    an AttributeError); a local `_` colliding with an unused parameter `_`
    (wrong: every shape tried matched Lean).
  - *Fuzzing (FZ-09)*: a tree 1000 deep built by host code failed (the
    fuzz harness passed only because decoding its input had raised the
    limit). The runtime now raises the recursion limit when imported, never
    lowering it: 50,000 deep works.
  - Left to other work: recursion through C (generators inside
    `tuple(...)`; moving recursion off the stack), helper names taken from
    Lean specializations, `while True` loops where `for` would do (F15).
- **Go backend audit, fixed (2026-12-05).** audit/go/REPORT.md (G1–G20,
  each with a reproduction under audit/go; `bin/dev sh audit/go/run.sh
  --test` reruns them) found what the fixtures never exercised:
  - *Go infers type arguments through an interface only from its method
    set.* A generic inductive is a sealed interface whose marker method
    (`isTree()`) did not mention the parameter, so every call of a generic
    function over it said `cannot infer A`, recursive calls included. The
    marker now takes the parameters (`isTree(A)`), which costs nothing at
    run time. A parameter seen only through `none` (or `[]`) has no type to
    infer in Go or Rust, and none the generic code can observe: it is
    instantiated at `rt.Unit` / `()`. The new `generic.tree` case found the
    Rust half.
  - *Go's stack overflow is not a panic.* It ends the process, so a
    recursive JSON parser lets one request of 1.5 MB kill a server. The
    parser now counts nesting (`rt.MaxJSONDepth`, 100,000: about 80 MB of
    stack for the parser and the decoders' own recursion).
  - *Eager JSON paths are quadratic.* Every decoder level built
    `path + "[i]"` before knowing whether it would fail: O(depth²) time and
    live memory. Go's paths are now a parent link rendered on failure. The
    same pattern is in the Ruby, Python, Java and Rust runtimes (fuzz
    findings FZ-08 to FZ-12; TypeScript's rope strings keep it linear),
    not fixed here.
  - *Go makes invalid values easy.* Zero values (`""` for an enum, `nil`
    for a union field) and conversions (`Color("purple")`) type-check.
    Turning enums into opaque structs would change every host's code;
    instead encoders and exhaustive matches check (`*rt.InvalidValueError`,
    naming the Lean type and the value), and a match with a wildcard lists
    the constructors the wildcard covers so `default` only meets invalid
    values. Strings and runes passed to functions are not checked: an O(n)
    check on every call (recursive ones included) would change costs; the
    guide states the precondition.
  - *Package `lean` exported in-place helpers.* Go has module privacy:
    Lean's library functions moved to `internal/leanfn`; the types hosts
    need (`Ordering`, `BEq`) stayed in `lean`, so no import cycle.
  - *Names.* `init`, `main`, an import alias equal to a helper's name, a
    module `X.Main`, a top-level `Rt`, and modules equal up to case
    (checked for every language in `leanto gen`).
  - *Not fixed, documented* (guide.md, "Go: values the host makes";
    limitations.md; costs.md): deep tree and mutual recursion (G11, Go's
    1 GB stack, about 10× shallower than compiled Lean), big-number
    constant factors (G15), slices kept not copied (G18), colliding
    exported names numbered (G19), lint-level style (G20).
  - An external review's hypotheses, checked: `rt.StackPop` kept popped
    values alive (confirmed, bounded by the stack's high-water mark; now
    clears the slot); `StrFindStr` with an empty pattern past the end (not
    reachable: positions are valid by type, at most the size; the empty
    pattern at every valid position is now a conformance case); a module
    ending in `Main` became `package main` (confirmed, G7).
- **Python arrays update in place (2026-12-05).** Python was the one
  language left out of Leanto/Own.lean (2026-12-04 entry below): its arrays
  are tuples, so every update copied, and the state-machine benchmarks took
  0.4 to 1.1 s at n = 16,000.
  - *Representation, weighed.* (a) Lists everywhere, copied on entry from
    the host: changes every public type to `list`/`Sequence`, makes
    structures with array fields unhashable (frozen dataclasses hash their
    fields) and `==` against host tuples false. (b) A list subclass that
    pretends to be a tuple (`__eq__`/`__hash__` by contents): host code
    would still get a non-tuple, `isinstance` and `+ (x,)` break. (c)
    *Chosen:* tuples stay the representation everywhere (public types
    unchanged, `tuple[T, ...]`), and an *owned* array is a private list
    (`rt.own` → `rt.Owned`) typed as the tuple it stands for, as the cons
    builders already were (2026-12-02). The invariant: every place the
    analysis says is not owned holds a tuple.
  - *Where ownership ends, the list is frozen.* In TS ownership can simply
    lapse; in Python every point where it lapses while the value is still
    seen gets a freeze (`array_freeze`, `tuple(…)`; `freeze_fields` for the
    arrays under a structure, `dataclasses.replace` along the path): a
    place escaping or used twice in a statement is rebound frozen before it
    (`s = rt.freeze_fields(s, "log")`); a value that owns arrays passed
    where nothing owns it (an argument not consumed, an element, a capture)
    is frozen there; at a join or a loop's way back (`continue`, the end of
    the body) the places owned on that path but not after are frozen at its
    end, where still live; a `return` freezes what its caller does not
    own. The plain variant of a `@[leanto]` function and of a constant own
    nothing on return (their summary is pinned to empty), so host code and
    cached constants only ever get tuples; internal callers that own their
    argument use the owned variant, whose summary is as before.
  - *Freezes that cost nothing are not written.* A freeze is a placeholder
    resolved with the candidate copies, like `__own?`: a place owned only
    through copies that were not made is a tuple. Ownership that needs no
    copy (an owned parameter, an update's result, an owned call's result)
    now carries an origin `always` instead of none, because merging `[]`
    with `[k]` at a join lost the fact that one path holds a list. The
    other languages' output is unchanged (`always` counts as used).
  - *One rule only Python needs.* `arr.push (f arr)` updated `arr` in place
    in TS (its other arguments are evaluated first); in Python `f` would get
    the list. Other occurrences of the array in the update's arguments must
    all be a reader's (`size`, an element, `contains`, a fold), else the
    update copies (`allowed`, fixture `pushSelf`).
  - *Failing loudly.* `rt.Owned` raises `AssertionError` on `==`/`!=`: a list
    never equals the tuple it stands for, so a leak would otherwise answer
    `False` silently (hashing a list already raises). Generated `==` on
    arrays and derived `BEq` are loops over elements, so in practice
    Python's own `==` meets an array only in host code, `in`, and map keys.
  - *Checked by mutation.* Each freeze site disabled in turn (all freezes;
    joins and back edges; returns; pre-statement rebinding; inline freezes
    of escaping values; the `allowed` rule) fails pytest: the vectors of
    new `alias.*` cases (`joinSet`: built in place on one branch, then
    `set!` after the join; `backEdge`: owned on one way back to a loop's
    head only; `pushSelf`; `eqArr`, `eqTally`, `inMap`, `arrInList`: arrays
    and derived-`BEq` structures built in place, compared, stored in a map
    and a list), the codec, Paxos, money and regress tests, and a new host
    test (tests/py/ownership_test.py: results hold no lists, hash, equal
    host-built values, round-trip through the codec). The first two
    mutants survived until `joinSet` and `backEdge` were written.
  - *Measured* (`bin/test --perf`, Python, growth exponent before → after,
    ms at n = 16,000 after; before 380–1,140 ms):

    | benchmark | exponent | ms |
    |---|---|---|
    | `pushLoop` | 1.97 → 1.00 | 5.0 |
    | `setLoop` | 1.97 → 1.00 | 8.9 |
    | `pushCalls` | 1.93 → 1.01 | 6.8 |
    | `pushField` | 1.96 → 1.03 | 14 |
    | `setField` | 1.96 → 1.00 | 17 |
    | `fieldPush` | 1.93 → 1.00 | 14 |
    | `stepLoop` | 1.92 → 1.01 | 19 |
    | `nestedField` | 1.91 → 1.00 | 21 |

    `pushShared` and `fieldShared` stay quadratic (1.99, 1.94), as in Lean.
    Python is now behind Lean only by a constant factor here (Lean 5–9 ms).
  - *Code it changes.* Python snapshots gain owned variants
    (`_cluster_apply_owned` in Paxos, `_step_st_owned`), `rt.own` copies on
    loop entry, and freezes: `return rt.freeze_fields(_hold_go(h, k), "log",
    "tags")` in an exported function, `a3 = rt.freeze(a3)` before a
    `return a3.toList` in library loops. A Python printer fix found on the
    way: a `let` bound to a call of instance constructors only
    (`Array.instBEq (instBEqOfDecidableEq …)`) is annotated, which pyright
    needs to type it.
  - *Not covered.* An array inside an inductive's constructor, an `Option`,
    a pair or a map value is never owned (any language); in Python each such
    store of an owned array costs a `tuple(…)` copy where TS stores it
    as it is (the next update would copy in both).

- **Security and CI hardening: an external review's hypotheses checked
  (2026-12-05).** Each was reproduced before anything changed; all were
  confirmed except where noted. Regression test: tests/hardening/run.sh (in
  bin/test), which fails on every point with the binary from before.
  - *lean-toolchain origin (confirmed).* `toolchainVersion` kept only what
    followed the `:`, so `attacker/evil-lean:v4.36.0` passed, and the
    standalone binary's `lean --print-prefix` made elan request
    `github.com/attacker/evil-lean/releases/…/v4.36.0` (seen in the dev
    image). Now only the four spellings elan resolves to leanprover/lean4
    v4.36.0 pass (`leanprover/lean4:v4.36.0`, `leanprover/lean4:4.36.0`,
    `v4.36.0`, `4.36.0`; each checked to resolve to the same toolchain
    directory), and lean runs with `ELAN_TOOLCHAIN` pinned. That also settles
    the "no lean-toolchain, LEAN_PATH set" case the review flagged: elan
    walks up to a parent directory's `lean-toolchain` there (reproduced:
    it fetched `attacker/evil`). Requiring a lean-toolchain would break
    `lake env`-style setups, so the case stays allowed, with elan pinned.
    The error message prints the file's first line with control
    characters replaced (no terminal escapes from a hostile file).
  - *--out escapes (confirmed, more than reported).* With the old binary:
    a manifest entry through a symlinked directory deleted a file outside
    `--out`; a symlinked `shop/` directory or `shop/cart.rb` made gen write
    outside; a symlinked `.leanto-files` was overwritten through; `.` or a
    directory in the manifest crashed gen with EISDIR. Backslashes and
    drive letters only matter on Windows, which has no release binary, but
    are refused too. The fix walks each path with `symlinkMetadata`
    (lstat): every directory on the way must be a real directory, created
    one at a time (so `createDirAll` never creates anything through a
    symlink), and the last entry a regular file or absent. `--out` itself
    may be a symlink: that is the user's choice. Unsafe manifest entries
    are reported on stderr and skipped (the old behaviour skipped `..`
    silently); unsafe write targets fail the run. Not covered: another
    process racing gen in `--out` (TOCTOU).
  - *Initializers on read-only commands (partly wrong).* The premise that
    `list`, `check` and `summary` need less is wrong: every command imports
    with `loadExts := true` (the `@[leanto]` attribute and spec tags live in
    extension state), and Lean throws unless `enableInitializersExecution`
    ran first, because loading extensions runs imported modules' `[init]`
    declarations. So leanto runs the project's initializers by design, like
    `lean` and `lake build`; documented in SECURITY.md and at `main`. The
    trust level, though, was needlessly 1024 (above Lean's "believer"
    level: declarations added without kernel checks). It only affects
    declarations leanto adds, since imports are never re-checked; it is 0
    now and bin/test is unchanged.
  - *CI (confirmed).* Pinning elan-init.sh to a commit would not have been
    enough: the script downloads `releases/latest` with no checksum. The
    dev image and workflows now download elan v4.4.0's release tarball
    and check its SHA-256 (docker/install-elan.sh; the sums match GitHub's
    asset digests). lean-latest.yml had the same pipe. Every Action is
    pinned to the commit of the newest tag in its major. test.yml had no
    `permissions:` (the repository default applied); it is `contents:
    read`. pages.yml gave `pages: write`/`id-token: write` to the build job
    as well; only deploy has them now. release.yml was already least
    privilege: `id-token: write` only on the npm job, which provenance
    needs, and `contents: write` only on publish. npm trusted publishing
    (OIDC, no `NPM_TOKEN`) would remove the long-lived token: worth doing
    when the package is first configured on npmjs.com.
  - *Slow checks (done).* `bin/test --perf` and `bin/corpus` run weekly
    (slow.yml), not per push; the corpus is ~30 min on 2 cores, well within
    a hosted runner's 6 hours. Not run on GitHub yet (nothing is pushed).
  - *.gitignore (confirmed missing).* Added `.env`, `.env.*`, `*.pem`,
    `*.key`, `.npmrc`, `.claude/settings.local.json`; no tracked file
    matches them.
  - *expandModule trailing slash (confirmed).* `leanto check Specs/` (and
    `Specs//`, `Specs/Money`) failed with "import failed, trying to import
    module with anonymous name"; `./Specs` with "no module or directory".
    Arguments are now normalised (leading `./`, trailing `/`, `.lean`, `/`
    as the separator) and empty components are refused.
- **`leanto init`: a project scaffold that works before Lean is installed
  (2026-12-05).** leanto is a Lean program, so the first command a new
  user runs cannot be leanto. The entry point is `init.sh`, a POSIX script
  fetched with `curl | sh` that does only what needs no Lean: install elan,
  write `lean-toolchain` and the `[[require]]` of leanto, and run `lake exe
  leanto init`, which does everything else. Weighed:
  - *All of it in the script* (the first plan). Host detection, editing
    `package.json` without reformatting it, the marker blocks and
    idempotence would be a second implementation in shell, drifting from
    the one `lake exe leanto init` users run, and too long to read before
    piping it to `sh`.
  - *The release binary first* (download `leanto-<ver>-<os>-<arch>`, run
    its `init`). Saves only linking the `leanto` executable: the host
    still builds leanto's library for `@[leanto]`, and `lake exe leanto`
    is what the generated scripts run anyway. It would add per-platform
    downloads and only work for tags. Not done; `leanto init` works with
    the binary for people who prefer it.
  - *Thin script, Lean does the rest* (chosen). The script is 64 lines;
    its two file contents (toolchain, lakefile header) are checked against
    leanto's own (`tests/init/run.sh` compares the lakefile init.sh writes
    with the one `leanto init` writes alone; the script's `ref=` and
    toolchain must match `lakefile.toml` and `lean-toolchain`).
  Findings while building it: `lake build` and `lake exe leanto gen` run
  fine as children of `lake exe leanto init` once the Lake variables
  (`LAKE`, `LEAN_PATH`, `LEAN_SYSROOT`, …) are removed from their
  environment. `package.json` is edited as text (inserting the scripts),
  then parsed to check the result holds exactly the scripts intended,
  so the user's formatting and key order survive. The TypeScript import
  style is read from `tsconfig.json` with a whitespace-insensitive search
  (it is JSONC, so `Json.parse` would reject comments): `nodenext` needs
  `--ts-imports js`, `bundler` `bare`. With a fresh elan, the whole flow
  (elan, Lean 4.36.0, scaffold, build, gen, check) took 46 s in the dev
  container with leanto already built; with leanto fetched from GitHub
  and built, about 2.5 minutes.

- **Every runtime installable from the GitHub repository (2026-12-05).** The
  repository is public, so each runtime installs from it at the release tag
  with the language's own tool and no registry account; `leanto gen
  --runtime package` (any `--to`) imports it instead of writing it. This
  carries out the plan in the npm entry below, with git instead of
  registries.
  - *Install forms, chosen per tool.* Go: the module proxy fetches a
    subdirectory module by a prefixed tag, so runtime/go/go.mod became the
    module `github.com/jordw/leanto/runtime/go` (it was at runtime/go/rt with
    path `…/runtime/go/rt`) and the release pushes `runtime/go/v<version>`;
    the generated `go.mod` requires it, so `go mod tidy` is the whole install.
    Rust: a Cargo git dependency finds a package by name anywhere in the
    repository, so `leanto-rt = { git, tag, default-features = false }` is
    written into the generated `Cargo.toml` and the crate's `bigint` is
    forwarded (`bigint = ["leanto-rt/bigint"]`; the num-* crates became
    optional in the runtime crate). The brief said a `bignum` feature; the
    name stays `bigint`, the one the runtime's `cfg`s, generated crates and
    docs already use. Python: pip's `git+…@tag#subdirectory=runtime/py`;
    the module became the package `leanto_rt/` with `py.typed` (pyright
    strict needs it), and the file mode still writes `leanto_rt.py` from
    its `__init__.py`. Ruby: Bundler's `git:` + `glob:`, the file moved to
    lib/leanto/runtime.rb so the require is `leanto/runtime`, not a bare
    `runtime`. Java: JitPack, the only no-account route; `jitpack.yml` runs
    Maven on runtime/java/pom.xml only, coordinates
    `com.github.jordw.leanto:leanto-runtime` (JitPack's module form), and the
    pom builds for Java 21 (the runtime compiles with `--release 21
    -Xlint:all -Werror`; JitPack's docs show JDKs up to 21; generated
    code still needs 25). TypeScript: npm cannot install a subdirectory of a
    git repository, so the form is the release's tarball URL.
  - *Version check.* A constant only that version's runtime defines
    (`rt.Version_0_2_0`, `rt::VERSION_0_2_0`, `Rt.VERSION_0_2_0`) makes another
    version a compile error naming it; Go's minimal version selection could
    otherwise silently pick a newer runtime required by another module. The
    Go constant needs no `//lint:ignore ST1003`: staticcheck skips that check
    in files marked `Code generated`, and then reports the directive as
    unused (it failed apps/billing's staticcheck at first). Python's
    `require_version(generated_by: Literal["0.2.0"])` is rejected by pyright
    and raises `ImportError`; Ruby has only the load-time `LoadError`. In Java
    the constant is inlined by javac, so the check is compile-time only.
  - *Where the passes are.* Python, Ruby, Java and Rust are passes over the
    printed files (Leanto/Backend/Runtime.lean), as TSPackage is. Go's import
    path is chosen in the printer: gofmt sorts an import block's groups, so
    the runtime's path gets a group of its own. Java keeps generating
    `leanto/rt/Fn<k>.java` for arities the jar lacks (a split package, fine
    on the class path).
  - *Testing offline.* tests/runtimes/run.sh builds a git repository from
    the working tree's runtime/, tags it as the release would, and points
    `https://github.com/jordw/leanto` at it with git's `url.insteadOf`, so
    Go (`GOPROXY=direct`, `GOPRIVATE`), Cargo (`net.git-fetch-with-cli`), pip
    and Bundler fetch the exact URLs and tags the generated code and docs
    name. It runs with `docker --network none` (bin/dev
    `LEANTO_DEV_NETWORK=none`). Cargo would update the crates.io index to
    resolve, so the host crate gets a Cargo.lock from a template with the
    tag's commit filled in; pip needs setuptools without build isolation, now
    in the dev image. Java has no Maven in the image: the jar is built with
    javac and jar from the tagged checkout, so the Maven/JitPack build itself
    is not tested. Each language runs two generated trees (Examples.Cart,
    Examples.Semver) on one runtime against Lean's results, and code naming
    another version must fail.
  - *Against the real repository (by hand, 2026-12-05, at `main` = efa0ee2,
    before this work is pushed).* The new layout is not on GitHub yet and no
    tag has it: `go get …/runtime/go@main` fails (no module there; the old
    `…/runtime/go/rt@main` resolves to a pseudo-version); Cargo fetches
    `leanto-rt` from `main` and builds it, but it has no `VERSION` and no
    `bigint` feature, so generated crates cannot use it; pip installs the old
    single-module `leanto_rt` without `require_version`; Bundler installs the
    gem but `require "leanto/runtime"` fails (old layout); JitPack's build of
    `main` fails with "No build file found" (no jitpack.yml yet); the v0.2.0
    release has no runtime tarball (404). The existing tag `v0.2.0` predates
    the layout, so `--runtime package` works from the first release after it.
- **Generic code at an `Option` of its own type parameter (2026-12-04).**
  Inside `def f (xs : List (Option β))`, `lastOf (α := Option β)` returns
  `Option (Option β)`, which TypeScript, Ruby and Python must box, but the
  2026-11-30 copies were per concrete type and `β` has none, so the call was
  rejected. Three designs were weighed:
  - *Monomorphise the generic callers* (copy `f` at every concrete `β`
    transitively). Works for private code, but a generic `@[leanto]`
    function has no concrete `β` to copy at, and the copies multiply.
  - *A tagged representation at such boundaries* (always box an `Option` of
    a type variable). Changes the host-visible type of every `Option α`
    field and parameter, which host TypeScript reads as `T | null`.
  - *Copies that keep the variable* (chosen). The copy of `lastOf` at
    `α := Option β` has `β` as a type parameter of its own:
    `lastOf_at_OptionT<T>(x: (T | null)[]): rt.Some<T | null> | null`. It
    is sound by an invariant the copies already kept: generic code only
    runs at non-nullable type arguments, since every call at a nullable one
    goes to a copy (inside copies too, where the substituted parameter is
    nullable again). So `β` is never `null`, `Option β` is `β | null`, and
    an `Option` of it boxes like any other. Host code calling a generic
    export at a nullable type breaks the invariant, as it already did
    (documented in limitations.md).
  - *Shape, not type.* Keying copies by the concrete type gave
    `Holder (Option Nat)` two nominal types once generic code could build
    one too (`Holder_at_OptionNat` and `Holder_at_OptionB[rt.Nat]`): Go
    failed to compile `showHolder(holderOfOpts(xs))`, and Java and Rust
    would have too, while TypeScript's structural types hid it. Copies are
    now keyed by the argument's shape (its `Option`s down to a
    non-nullable hole: `Option T`, `Option (Option T)`, `Unit`), the hole a
    type parameter, so `lastOf_at_OptionNat` and the generic copy are one
    function, and `mkHolder` returns `Holder_at_OptionT<bigint>`. Universe
    levels are erased from keys (`Option.{u_1} β` and `Option.{u_2} β`
    gave two identical copies).
  - *Termination.* With variables allowed, polymorphic recursion (`f n
    (some a)` inside `f`) made a copy at `Option T`, then at `Option
    (Option T)`, without end. Copies stop at 8 nested `Option`s with an
    error (Fixtures/Unsupported.lean `deepOptions`); Lean code that nests
    deeper on purpose is unlikely.
  - *Go printer.* A call `lastAcc_at_OptionC(rt.None(), ys)` from generic
    code over `C` lost `None`'s type: `callE` dropped an argument's expected
    type when it mentioned any of the callee's type parameter *names*, and
    the caller's `C` resolved the callee's `C`. Only unresolved variables
    count now.
  - *Costs.* No new primitive and no asymptotic change: a copy is the same
    code at a narrower type, with one `rt.Some` allocation per boxed `some`
    as before. Code size shrinks where several concrete types shared a
    shape (GenericOption: `lastOf_at_OptionNat` and the new generic copies
    are one). `bin/test --perf` is unchanged (no benchmark uses copies).
  - *Fixtures* (Fixtures/GenericOption.lean, `generic.*` cases in all six
    languages): two generic layers (`lastOfOpts2`), a copy of a copy
    (`lastTwo` through `lastTwoOpts`), three nested `Option`s (`someLast`
    at `β := Option Nat`), two type parameters (`lookupOpt`),
    `Holder (Option β)` as a result and as a field of a generic structure
    (`Boxes`), `lastOf` and a lambda passed through generic code (`pick`),
    and a codec vector for `Holder_at_OptionT` built by generic code.
- **String positions (2026-12-04).** `String.Pos` (and `Pos.Raw`,
  `Slice.Pos`) was rejected; real code uses it for `find?`, `split`,
  `extract` between found positions and hand-written scanners.
  - *Representation.* A position is its UTF-8 byte offset, a `Nat`, in
    every language (design.md §3.4, "String positions"). A host index
    (UTF-16 in TS and Java, code points in Python) was considered and
    rejected: Lean code sees the number (`p.byteIdx`, `⟨n⟩`, `p + c`), and
    `Pos.Raw` may point into the middle of a character, which a host index
    cannot say. Lean's own `#eval`s settled the edge cases the docs leave
    open: `"é".get ⟨1⟩` is `'A'`, `next` there is `⟨2⟩`; `prev` past the
    end is `p - 1`; `extract` with a mid-character end runs to the end of
    the string, with a mid-character start gives `""`; `split ""` is
    `["", "a", "b", "c", ""]` on `"abc"` (unlike `splitOn ""`), and
    `splitInclusive ","` on `""` is `[]`.
  - *What Lean's compiler shows.* `String.find?`, `split`, `Pos.find` stay
    calls (with the pattern's searcher instances as extra arguments, as for
    `contains`), so Lower redirects them by name; positions appear as
    `String.Pos _` with `# 0` projections. `sl.utf8ByteSize` and
    `sl.endPos` are sometimes inlined to `sl.endExclusive - sl.startInclusive`
    (projections of the slice's fields), which Lower recognises as the size
    of the contents (`sliceBounds`); any other read of those fields is an
    error. `(s.toSlice.drop 1).str` never reaches leanto as a projection:
    Lean's simplifier has already made it `s`, so it is translated right.
    `for part in s.split ','` is inlined into the split iterator's
    internals; it is rejected with a message pointing at `.toList`.
  - *Costs, measured.* The first version defined the searches in
    `Leanto.Impl` over `toList` (O(n) per search, even from a position),
    then over positions; `bin/test --perf` (benchmarks `posWalk`: get and
    next over 2- and 3-byte text; `posFields`: a parser's `Pos.find` loop;
    `posFresh`: five strings in turn) still measured growth exponents of
    1.70 / 1.92 / 1.42 (TS / Java / Python) on `posWalk` and 1.90 / 1.97 /
    1.70 / 1.86 (TS / Java / Python / Rust) on `posFields`, all linear in
    Lean. Two causes. The UTF-8 caches were keyed by string contents, and
    the benchmark builds an equal string per call, so every lookup compared
    16,000 characters (JS `Map`, Python `dict` and Java `HashMap` all test
    identity first and contents after); keying each entry by the object
    last passed, behind a check of the last string, fixed it. And Rust
    clones a `String` passed by value to a function and used again, so each
    call of a `Leanto.Impl` search copied the string; the searches became
    primitives taking `&str`, and `next`/`atEnd` are written out by Lower.
    After: exponents 0.99–1.05 everywhere; at n = 16,000, ms per call:

    | | Lean | TS | Ruby | Python | Java | Go | Rust |
    |---|---|---|---|---|---|---|---|
    | posWalk | 13.8 | 10.9 | 21.0 | 22.6 | 2.9 | 0.6 | 0.4 |
    | posFields | 34.2 | 19.3 | 35.8 | 40.8 | 4.4 | 0.8 | 1.8 |
    | posFresh | 8.4 | 242 | 6.5 | 171 | 185 | 1.0 | 0.7 |

    (TS posFields was 310 ms before.) `posFresh` is the documented cost:
    a string not among the 4 used last is copied again in TS, Python and
    Java. Still O(n) per call in Rust: the `Option` and panicking forms
    (`get?`, `next?`, `pos?`), which are `Leanto.Impl` functions; the
    general fix is borrowed string parameters in the Rust backend.
  - Clippy rejects `a + 1 <= b` (`int_plus_one`), which is how LCNF spells
    `<` on positions (`Nat.ble (succ a) b`): `IR.peephole` now writes
    `a < b`.
  - Corpus rerun: 164 of 170 lowered, 161 correct in all six languages, as
    before (no VERINA task uses positions under Lean 4.36: the ones that
    did, `String.data` and `String.Iterator` code, do not elaborate).
- **Arrays in structure fields and across calls update in place
  (2026-12-04).** Real models are state machines (`{ s with log := s.log.push e }`
  on a state threaded through step functions), and the generated code copied
  the array on every step outside Rust: quadratic.
  Leanto/InPlace.lean only knew a loop's own variable and a fold's
  accumulator. Leanto/Own.lean replaces those two rules (for TS, Ruby,
  Java, Go) with an ownership analysis on *places* (a variable and a field
  chain): an update of an owned place that is dead after the statement is
  in place; a place moves with its value only when it is dead (path by
  path) and occurs nowhere else in the statement; joins intersect, loops and
  folds take a greatest fixpoint. Ownership only starts at a private copy
  (`array_own`) placed on demand (a loop or fold entry, a literal) and
  written only when an in-place update consumes it. Across calls: each
  function's consumed parameter places, and *owned variants* of callees
  (`stepSt_owned`) with return summaries, a greatest fixpoint over all
  variants (sound by induction on the call tree: every Lean function
  terminates). A non-exported function whose callers all pass owned values
  becomes its owned variant under its own name.
  - *The host boundary.* A `@[leanto]` function is the analysis with
    nothing owned on entry, so a host value is never updated in place (it
    is copied once on entry to a loop that updates it); internal callers
    that own their argument call the hidden variant. tests/*/ownership
    tests call `holdRun`/`holdStep` twice on one host value in every
    language; Java's host lists are `List.of` (an update would throw), Go's
    slices have room past their length (an append in place would write
    there).
  - *Judged differently from the brief.* No copy at the entry of every
    exported function (that would copy whole states on every host call,
    also where nothing is updated); no deep copy of a structure (only the
    array places an update consumes are copied). Two versions of a
    function only when both are used. Python is left out: its arrays are
    tuples. Lists in fields update in place for `++ [x]`; `x :: s.items`
    still copies (a builder needs the list reversed, which a field cannot
    be).
  - *Measured* (`bin/test --perf`, growth exponents, before → after; ms at
    n = 16,000 after):

    | benchmark | TS | Ruby | Java | Go |
    |---|---|---|---|---|
    | `pushField` (fold of a step that pushes) | 2.02 → 1.02, 2.0 ms | 1.74 → 1.00, 10 ms | 1.99 → 0.99, 0.6 ms | 1.95 → 1.25, 0.8 ms |
    | `setField` (fold of a step that sets) | 1.70 → 1.01, 2.9 ms | 1.64 → 0.98, 13 ms | 2.00 → 1.02, 1.3 ms | 1.86 → 1.07, 0.7 ms |
    | `pushCalls` (a pushing loop entered n times) | 2.06 → 1.09, 0.4 ms | 1.84 → 0.99, 3.3 ms | 1.98 → 0.98, 0.3 ms | 1.75 → 1.05, 0.5 ms |
    | `fieldPush` (new: a field pushed in a loop) | 1.22, 0.7 ms | 1.00, 9.7 ms | 0.98, 0.4 ms | 1.07, 0.4 ms |
    | `stepLoop` (new: a step that sets, called in a loop) | 0.99, 1.4 ms | 0.99, 12 ms | 1.00, 1.2 ms | 1.02, 0.5 ms |
    | `nestedField` (new: `s.a.b` pushed in a loop) | 1.07, 0.6 ms | 1.00, 18 ms | 0.98, 0.5 ms | 1.15, 0.6 ms |

    Lean takes 5 to 9 ms on each; Python 400 to 1,200 ms (quadratic, as
    before). `fieldShared` (the old state kept) stays quadratic everywhere,
    as in Lean. Rust is quadratic on `nestedField` (`o.inner` is cloned
    because `o.name` is read after it: the Rust backend moves whole
    variables, not fields) and, as before, on `setField`/`stepLoop` (an
    index that reads the array).
  - *Code it changes.* Snapshots: owned variants in Paxos
    (`Cluster_apply_owned`), the billing app (`issue_owned`), and library
    loops that no longer copy their accumulator on entry because every
    caller passes a fresh one (`List.setTR.go`, `Array.appendList`). TS,
    Ruby and Go print `array_own` of a literal as the literal.
  - *Checked.* A mutation (moves ignoring liveness) fails the
    `alias.*` vectors; the analysis falls back to "nothing owned" if a
    fixpoint does not settle (never seen).

- **Stable agreement for Paxos, proved (2026-12-04).** Follow-up to the
  "Spec review note (Paxos)" below. `Spec.stableAgreement`
  (proposals/PaxosStable.lean) quantifies over executions: for a reachable
  `s` and any `s'` reached from it by `Steps` (zero or more `Step`s), a
  value chosen by any node in `s` equals any value chosen by any node in
  `s'`. With zero steps it is `Spec.agreement`. The proof
  (Proofs/PaxosStable.lean, ~45 lines) reuses `Proof.Inv` unchanged: a
  chosen value is `Decided` (a quorum's `accepted` packets plus its
  `accept`), `sent` only grows so it stays `Decided`, and `inv_step` keeps
  `Inv` with the same peers, so `decided_agree` in `s'` finishes it. As the
  2026-11-28 exploration predicted, it was cheap: the invariant already
  talked about history, not about the current `chosen` fields. Since
  `Specs/` is human-owned it lives in a new `proposals/` directory (its own
  `Proposals` library in dev/), checked like `Specs/` by
  Proofs/Axioms.lean (`#leanto_check_specs proposals Proofs`) and by
  bin/test (`leanto check Specs proposals Proofs`); a `sorry` in the proof
  fails `lake build` (tried). Checklist item for M5 spec review still open:
  a safety spec stated per state should ask "and does it stay true along
  the run?".
- **The TypeScript runtime as an npm package (2026-12-04).** `leanto gen
  --to ts --ts-runtime package` imports `@leanto/runtime` instead of
  writing `runtime.ts`; `--ts-runtime file` stays the default.
  - *Why the file stays the default.* It needs no registry, no install
    step and no network, and the runtime cannot be a different version
    from the code: it is regenerated with it. The package only pays off
    when an app has more than one generated tree (two `gen` roots, or two
    projects in one bundle): with two copies of the runtime, `instanceof
    rt.DecodeError` is false for the other copy's errors and the copies'
    maps are different classes. tests/npm checks exactly that across two
    trees on one package. Also, nothing is published yet, so a default
    that needs the package would not install.
  - *How it is done.* A pass over the printed files
    (`Leanto/Backend/TSPackage.lean`, like `TSImports`): it rewrites the
    one `import * as rt from "…runtime…"` line of each file to the package
    and adds `rt.requireVersion("0.2.0");` after the imports. TS.lean and
    TSCodec.lean are untouched. Files that use no runtime (`Examples/Cart.ts`)
    import nothing, so they check nothing.
  - *The version check is a type.* `export const VERSION = "0.2.0"` has the
    literal type `"0.2.0"`, and `requireVersion(generatedBy: typeof
    VERSION)` takes only that literal: code generated by another leanto
    fails `tsc` with TS2345 against the installed `.d.ts`, and throws at
    load when it is not type-checked (plain JavaScript, a bundler without
    type checks). The same check in the `runtime.ts` mode always passes;
    it is only emitted in package mode, so file-mode output is unchanged
    except for the two new runtime exports.
  - *One version, enforced at build time.* `Host.version`, runtime.ts's
    `VERSION` and package.json's `"version"` must agree, and package.json's
    `"name"` must be `Host.tsRuntimePackage` (the one place the name lives):
    a `run_cmd` in TSPackage.lean fails leanto's own build otherwise. The
    runtime's helpers are leanto's internals (new primitives in any minor
    version), so the package promises no range: generated code needs
    exactly its version, and the docs say `npm install --save-exact`.
  - *The package.* `runtime/ts/pack.sh` copies runtime.ts, package.json,
    tsconfig.json, README.md and LICENSE to a stage, compiles with
    `"types": []` and `lib: ["es2022"]` (the runtime already reached
    `console` and `TextEncoder` through `globalThis`, so no ambient types
    were needed), and runs `npm pack`: `dist/runtime.js` and
    `dist/runtime.d.ts`, `"exports"` with `types`/`default`, `"sideEffects":
    false`, 15 KB. `npm pack` dates every entry 1985-10-26, so two builds
    give the same SHA-256. The manifest said `Apache-2.0` while the
    repository is MIT: fixed for npm; the other five manifests still say
    Apache-2.0 and need the same fix before they are published.
  - *Lake does not track `include_str`.* Editing runtime.ts left the built
    `TS.runtimeSource` stale, so the new build-time check fired against
    the old text until `.lake/build/{lib/lean,ir}/Leanto/Backend` was removed
    (bin/test does this when a runtime file's checksum changes; TSPackage.lean
    is in that directory, so its `include_str` of package.json is covered).
  - *Release.* bin/release (dev container only: it needs tsc and npm) writes
    `dist/leanto-runtime-<version>.tgz`; the release workflow uploads it from
    the linux-x64 job, attaches it to the GitHub release, then a separate
    `npm` job publishes it with `NPM_TOKEN`, or leaves a notice when the
    secret is missing. Not run: no tag was pushed, nothing was published.
    The `@leanto` scope must be created on npm first.
  - *The plan for the other languages* (not implemented). The same shape
    each time: a `gen` flag (`--<lang>-runtime file|package`, file the
    default), the package's version exactly leanto's, checked at leanto's
    build, a version marker in generated code that fails the host's
    compiler where it can and fails at load where it cannot, a `tests/<pkg>`
    host project installing the locally built artifact offline, and a
    release job behind one secret.
    - *Ruby gem `leanto-runtime`.* runtime.rb already defines `Leanto::Rt`;
      move it to `lib/leanto/runtime.rb`, add `Leanto::Rt::VERSION` and
      `Leanto::Rt.require_version!`. Generated files `require
      "leanto/runtime"` instead of `require_relative "../runtime"` and call
      `Leanto::Rt.require_version!("0.2.0")` (load-time only: Ruby has no
      compile step). Two trees loaded today would both define
      `Leanto::Rt` (presumably constant-redefinition warnings under `ruby
      -w`; not tried): the gem removes that. Pin `gem "leanto-runtime", "= 0.2.0"`.
      Release: `gem build`, `gem push` with `RUBYGEMS_API_KEY` (or
      RubyGems trusted publishing, no secret). Test: `gem install --local
      --install-dir`, two trees, `ruby -w`.
    - *PyPI `leanto-runtime`* (module `leanto_rt`). Generated code does
      `from .. import leanto_rt as rt`; package mode writes `import
      leanto_rt as rt` and no file. Ship `py.typed` (pyright strict needs it)
      and `VERSION: Final = "0.2.0"`; generated modules call
      `rt.require_version("0.2.0")` with the parameter typed
      `Literal["0.2.0"]`, so pyright strict rejects another version, as tsc
      does. Build sdist and wheel with `python -m build` (the image has no
      network: vendor the build backend or use `pip wheel --no-build-isolation`);
      publish with PyPI trusted publishing (OIDC, no secret) or
      `PYPI_TOKEN`. Pin `leanto-runtime==0.2.0`. Test: a venv, `pip install
      --no-index` the wheel, pyright strict and pytest over two trees.
    - *Maven `leanto-runtime`.* The groupId needs a namespace verified on
      Maven Central (`dev.leanto` only if that domain is ours, else
      `io.github.jordw`). Package mode stops writing `leanto/rt/*.java`.
      Version marker: a class `leanto.rt.Version_0_2_0` that only that
      version's jar has, referenced from each generated class (`javac`:
      "cannot find symbol" for another version), plus `Rt.requireVersion` in
      a static initializer. Central requires sources and javadoc jars and
      GPG signatures: secrets for the Central Portal token and the signing
      key. Test: build the jar with `jar` (no Maven in the image), `javac
      -Xlint:all -Werror -cp` it over two trees, JUnit.
    - *Go module `github.com/jordw/leanto/runtime/go`* (package `rt`). No
      registry: the module proxy fetches a tag, so the release pushes a
      second tag `runtime/go/v<version>` (Go's tag form for a module in a
      subdirectory; no secret, `contents: write`). runtime/go/go.mod's path
      changes from its placeholder. Package mode writes `require …
      v0.2.0` into the generated go.mod and imports `…/runtime/go/rt`
      instead of `<module>/rt`. Version marker: `var _ =
      rt.Version_0_2_0` in each package, a compile error with another
      version; Go's minimal version selection picks the highest version two
      generated modules require, so the marker is what catches it. Test:
      `GOPROXY=file://…` over a module zip built locally, `GOFLAGS=-mod=mod`,
      `go vet` and `go test`.
    - *Rust crate `leanto-rt`.* rt.rs becomes the crate's lib.rs; its
      bignum dependencies move behind the crate's own `bigint` feature
      (generated crates without `Nat` enable none, as today). The generated
      lib.rs keeps every path working with `pub use leanto_rt as rt;`
      instead of `pub mod rt;`, and Cargo.toml says `leanto-rt = { version
      = "=0.2.0", default-features = false, features = […] }`. Cargo lets
      two 0.x minors coexist, so add a marker (`const _: () =
      rt::assert_version("0.2.0")`, a const fn that fails compilation).
      Drop `publish = false`; release with `cargo publish` and
      `CARGO_REGISTRY_TOKEN`. Test: a `path` dependency (works offline with
      the registry volume), clippy `-D warnings`, cargo test.
    - Before any of them is published: reserve the names (npm scope
      `@leanto`, gem `leanto-runtime`, PyPI `leanto-runtime`, a Maven
      groupId, crate `leanto-rt`) and fix the license fields.
- **The explorer on users' own models (2026-12-04).** `leanto explore`
  used to know only leanto's Paxos and Raft models, wired into
  `Explore.lean` by hand. A user now writes a `Leanto.Explore.Spec`, tags it
  `@[leanto_explore]`, and runs `lake exe leanto explore <Module>`; the
  Paxos, Paxos-mutant and Raft models are ported onto it and reproduce
  tests/explore/explore.txt line for line (the JSON only gains fields).
  What was learned:
  - *A value, not a type class.* One state type has several models (Paxos
    and its two mutants share `State`), and bounds are a configuration
    structure; a class keyed on the state type would allow one. The
    attribute turns `(cfg : Config) → Spec S E` into an entry with the
    types erased (`<decl>.exploreEntry`), reading `Config`'s `Nat` fields,
    defaults and docstrings as the command-line bounds, so the generic CLI
    prints `paxos (nodes 2, proposers 2, timeouts 0)` exactly as the
    hand-written one did.
  - *Defaults that need instances: autoParams.* `showState : S → List
    String := by exact Leanto.Explore.reprLines` runs at the user's
    structure instance, where `S` is concrete, so the printer comes from
    `Repr` with no class constraint on `Spec`, and a missing `Repr` is a
    plain "failed to synthesize Repr State" at the model. A derived
    `Repr` prints `Shop.Stock.Phase.waiting`; the default printer drops the
    namespaces and puts a structure's fields on separate lines, so a trace
    shows `orders := [checked, waiting]`, only for the fields that changed.
  - *Running a user's model: the interpreter.* `leanto` is compiled before
    the user's code exists, so `leanto explore` imports the module and
    evaluates the entries (`evalConst`). The entry calls `Spec.pack` at the
    user's types, so the compiler specializes the whole search into the
    user's module and the interpreter runs all of it: the Paxos mutant at 2
    nodes (34,675 states to the violation) takes 10.3 s, 3,400 states/s,
    against 0.38 s, 92,000 states/s, compiled (`leanto-explore`): 27 times
    slower.
    Marking `Spec.pack` `@[nospecialize]` keeps the search in leanto's
    compiled code but made it twice as slow (17.2 s, 2,000 states/s): each call
    into the model crosses from compiled code into the interpreter, and
    there are several per transition. For big models a project compiles
    the same CLI (`Leanto.Explore.Cli.main "x" leanto_explore_models%`,
    a term elaborator listing every entry in scope); tests/host has one and
    tests/explore checks that it prints exactly what `leanto explore`
    prints.
  - *Stale specializations.* Because the search is specialized into the
    user's module, `lake exe leanto explore` after changing leanto, without
    `lake build` of the user's project, ran the old search. Lake rebuilds
    it on `lake build`; the guide says to build first.
  - *`check` and vacuity.* The default query checks every `.invariant` and
    `.transition` property and asks for a witness of every `.reachable`
    one. On the first run it reported Raft's `someCommitted` unreachable
    at the default bounds (no client requests): the invariants about
    committed entries hold there only vacuously. tests/explore keeps that
    run as the example.
  - *Names.* `Entry` and `Param` clashed with Raft's `Entry` once the
    explorer was imported with `open Leanto.Explore`; they are
    `ModelEntry` and `Bound`. A user's model is likely to have its own
    `Entry`, `State`, `Action`.
  - *Stretch goals.* `--timeout SECONDS` (checked every 1024 states) and
    symmetry reduction: `Model.canon` existed but no model used it; `Spec`
    exposes it and `--no-symmetry` turns it off to check a reduction.
    tests/host's atomic order model with 4 orders explores 5 states with
    it and 19 without, with the same answers.
  - *Not done:* liveness, parallel search, `Bool` or `String` bounds, and
    running a user's model compiled without a `lean_exe` (Lake's
    `precompileModules` with `--load-dynlib` might do it; not tried).
- **Assumption kits, prototyped on Raft (2026-12-04).** design.md §3.8,
  docs/assumptions.md. The Raft spec's environment as a Lean value
  (`Faults.spec`: loss, duplication, reordering, crash), proved to be
  exactly the spec's `Step` model (`Proofs/RaftKit.lean`, both
  directions, standard axioms), with election safety carried to every
  stronger fault set.
  - *What each assumption buys* (`leanto-kit raft report`, 3 nodes, 2
    timeouts, 1 restart): allowing misdelivery breaks election safety in 5
    steps (a vote for n1 also reaches n0); loseTerm, loseVote and
    sendBeforeSync each in 7 (a voter that comes back without its vote, or
    with term 0 so that the next term clears it, votes again); loseLog
    breaks state machine safety in 13 with 2 client requests (947,759
    states, 17 s). The declared set and two stronger ones (no faults; FIFO,
    at most once) hold with every state explored. No assumption of the
    spec is unneeded, and none of its allowed faults hurts.
  - *Loss alone is invisible to safety*: a run that never delivers a
    packet is a prefix of runs that deliver it later. It only matters on
    FIFO links, where it lets a later packet overtake.
  - *State spaces*: the spec's network (a set) under single weakenings is
    36k to 93k states at 1 restart; misdelivery multiplies deliveries by
    the cluster size and does not finish 2M states at 1 restart, so the
    report caps each search and says "holds (bound)".
  - *The host harness* (tests/ts/raftkit): over 25 seeds × 500 steps a
    correct host conforms and commits every declared fault (loss,
    duplication, reordering, crash); each of six host bugs (misdelivering
    or corrupting network, write-behind storage, a store dropping
    currentTerm, votedFor or the log) is flagged with its assumption on
    seed 1; the log-dropping store also breaks state machine safety, at
    event 1,420, after the monitor flagged loseLog at event 313.
  - *Monitor semantics*: a restart can have two explanations (fields
    lost, or a store that lags one step); first written to prefer the
    stale-store reading, it then rejected a run under `spec+loseLog` that
    the relation allows. It now accepts a restart when either explanation
    is declared, as `RaftEnv.Restorable` does.
  - *Backend bugs found by generating the monitor*, each worked around in
    `Examples/RaftKit.lean` (comments there) and not fixed, since the
    backends were being changed in parallel (2026-12-06: 1, 3 and 4 no
    longer reproduce, Fixtures/Batch14.lean; the workarounds in RaftKit
    are still there):
    1. TS: a recursion through `Option.map` (`takeOne p qs |>.map (q :: ·)`)
       compiles to a loop whose temporary (`const r2 = result`) has no type
       annotation; tsc strict reports TS7022 (implicit any).
    2. TS: when a `Nat` `BEq` instance is shared by CSE between `id !=
       a.sentCount` and `HashMap.insert`, the insert is printed as the
       unmapped primitive `rt.map_insert(x2, m, k, v)` with the instance as
       an argument (not erased); `decide (id ≠ …)` avoids it.
    3. Rust: a constructor field named `out` (`HostEvent.stepped … (out :
       List Packet)`) collides with the JSON encoder's `out: &mut String`
       buffer (18 errors).
    4. TS: a lambda destructuring a pair whose second half is unused
       (`fun (k, _) => …`) declares `const snd2 = x[1]`, rejected by
       `noUnusedLocals` (TS6133).
    Also Python (pyright strict): `(Fault.all.filter f.allows).map
    Fault.name` becomes `tuple(fault_name(a) for a in tuple(a2 for a2 in
    fault_all() if …))`, and pyright widens the inner tuple's `Literal`
    enum type to `str`, so `fault_name(a)` is rejected.
- **Workflows and `leanto replay` (M4, M5; 2026-12-04).** design.md §3.7,
  docs/workflows.md, apps/refund.
  - *A state machine, not continuations.* The §3.7 sketch had `Step` carry a
    continuation (`loadPayment : PaymentId → (Option Payment → Step α) →
    Step α`). Closures have no JSON encoding, so a paused workflow could not
    be stored by the host, recorded or replayed, and each backend would need
    closures inside data. `Step σ ρ α` is `await state request | done
    result`, with the user's `start`/`resume`; the cost is writing `match
    s.waiting, response` instead of a `do` block. No IR or backend change was
    needed for the workflow itself: `Leanto.Step` is a generic union like any
    library type (`Leanto_Step` in TS, `Lean::Leanto_Step::Await` in Ruby,
    `Await`/`Done` in `lean.py`), and an `@[leanto] def workflow : Workflow
    …` is a structure of closures, which every backend already generated.
  - *Replay evaluates the Lean, not generated code.* `leanto replay`
    imports the module that holds the workflow, elaborates
    `Leanto.Workflow.replayText <name>` and runs it with `Meta.evalExpr`;
    the interpreter runs the host project's compiled IR from its `.olean`
    files, so nothing is generated or compiled per project. About 1.1 s to
    start (import, elaborate, compile the call) and 0.3 ms per trace (2040
    traces in 1.8 s). Elaboration must run under `withoutErrToSorry`:
    otherwise a name that is not a workflow elaborates to `sorry` with the
    error only logged.
  - *Reading host JSON in Lean.* Replay decodes recorded inputs and
    responses, so `Leanto.DecodeJson` (derivable, the inverse of
    `EncodeJson`) now exists, with the generated decoders' messages
    (`$.qty: expected a Nat as a string of decimal digits, got the number
    3`). Steps are compared as JSON, not decoded: a structural diff by field
    name and array index gives paths for the report, and the host's step is
    shown in declaration order when it decodes (Lean's `Json` objects sort
    their keys).
  - *The recorder writes Lean's text exactly.* The TS conformance test
    records each vector through the generated `workflowRecorder()` and
    compares `run.text()` with the vector's JSON text: byte for byte, so
    `JSON.stringify` of the codecs' output and `EncodeJson` agree on field
    order and escaping for these types. Ruby and Python hosts record with
    the generated codecs; their traces replay clean too.
  - *Proof notes.* `simp_all` after `split` on `resume`'s match dropped the
    hypothesis `n < maxAttempts` in three goals (left `1 ≤ 3 - n`
    unprovable); stating the arithmetic consequence (`1 ≤ 3 - n`) before the
    split fixed it. `omega` does not see through an `abbrev` of a `Bool`
    function used in `List.filter` (two atoms for one count). The count
    bound needed a measure (`budget`: calls still possible, counting the
    current one) and an invariant on states (`Inv`), which
    `countP_stepsFrom_le` takes as arguments.
  - *Backend bugs the example found (not fixed here; Java and Rust are not
    part of the example's checks).* **Java:** a constructor named like a
    type of the same module clashes: `Response.payment (payment : Option
    Payment)` makes a nested record `Response.Payment`, and inside
    `Response` the field's type `Payment` resolves to that record
    (`Optional<Response.Payment> cannot be converted to
    Optional<Workflow.Payment>`, three javac errors); the type needs
    qualifying (`Workflow.Payment`) where a nested name shadows it
    (2026-12-06: fixed by the JDK-name scoping of 2026-12-05; javac
    compiles Fixtures/Batch14.lean's `Response.payment`).
    **Rust:** `resume`'s `match s.waiting, r` with a catch-all becomes, per
    state, a `match r { Response::X => return …, _ => {} }`, which `cargo
    clippy -D warnings` rejects (`single_match`, five times); the printer
    could emit `if let` for a one-arm match with an empty wildcard, or allow
    the lint. Go compiles (gofmt, vet, staticcheck clean).
  - *Not done:* adapters and the `db/schema.rb` check (M5; not cheap: they
    need a schema reader and a mapping language), trace recorders generated
    for Ruby and Python, replay of a trace whose state was edited by the
    host between steps (the recorder does not record the state `resume` was
    given; a lossy store shows up one step later, as a different step).

- **The code review fixes on top of the 0.2 work (2026-12-03).** The
  2026-11-29 fixes (entry below) were made against an older `main` and
  merged after the in-place updates, linear list and string building,
  library-in-one-file and `@[leanto]`-as-API work. What changed on the way:
  - *`!` accessors and in-place updates.* `Array.set!` became `panic_unless
    ok msg (array_set …)`, which hid the update from the in-place pass:
    `perf.setLoop` went back to a copying `set`, quadratic again in TS,
    Ruby, Java and Go. `InPlace.isUpdate` now looks through `panic_unless` (its
    arguments are evaluated before it, the test only reads the array);
    `bin/test --perf` confirms every row of costs.md, which gains a row for
    `panic_unless` (O(1); the bounds test is a comparison).
  - *Rejections at elaboration time.* The new rejections (hand-written key
    `BEq`, a host-order list as the element of `contains`/`elem`, a user
    `@[implemented_by]` reached through the stored LCNF) are reported by
    `@[leanto]` while Lean elaborates, so Fixtures/Unsupported.lean checks
    them with `#guard_msgs` as well as tests/errors.
  - *Already done on `main`.* `List.appendTR` was mapped to `list_append`
    there with the other tail-recursive versions, so the review's own
    entry is dropped, and the Rust linearity test keeps `main`'s `takeBelow`.
    `orderBlindSinks` gains `List.lengthTR` (argument 1). Builtin
    constructors through `applyConst` keep `main`'s boxed `Option.some` for
    nullable arguments; `Fin.mk`, `Vector.mk` and subtypes stay erased.
  - *Library code.* `List.setTR` (used by §15's huge index) now lands in
    the one generated library file; Ruby's `take`/`drop` go through the
    runtime there too (a bignum count).
  - Corpus rerun on the merge: 164 of 170 lowered, 161 correct in all six
    languages, every task's outcome as before (the review's own rerun, on
    the older `main`, was 163 lowered); none of the new rejections fires
    on VERINA.

- **Lists built by `::` and strings built by `push` (2026-12-02).** After
  the map and array fixes, two common shapes were still quadratic outside
  Rust: consing onto a list (`x :: acc` copies a host array; the accumulator
  idiom and a hand-written map `f (x :: xs) = g x :: f xs` both do it once
  per element) and appending to a string (`s.push c`, `s ++ t` copy a host
  string; JavaScript's ropes and Rust's moved `String` were already linear).
  Leanto/InPlace.lean now keeps such a list reversed in an array of its own
  and pushes onto it, and gives such a string a builder (design.md §3.4).
  Measured with Fixtures/Updates.lean (`consAll`: a loop, then `reverse`;
  `consFold`: the same with `foldl`; `doubleAll`: the hand-written map;
  `pushAll`: `push` in a loop; `appendStrs`: `++` in a fold), ms in the dev
  container:

  | | lists: 2,000 / 4,000 / 8,000 / 16,000, before | after |
  |---|---|---|
  | TS consAll | 7 / 18 / 65 / 273 | 1 / 1 / 0 / 1 |
  | TS doubleAll | 8 / 19 / 69 / 272 | 0 / 0 / 1 / 1 |
  | Python cons_all | 3 / 16 / 77 / 328 | 0 / 0 / 1 / 1 |
  | Python double_all | 4 / 17 / 78 / 317 | 1 / 1 / 2 / 5 |
  | Go ConsAll | 39 / 94 / 446 / 2,090 | 0 / 0 / 0 / 4 |
  | Go ConsFold | 17 / 74 / 493 / 1,894 | 0 / 0 / 0 / 0 |
  | Go DoubleAll | 15 / 70 / 485 / 1,507 | 0 / 0 / 5 / 0 |
  | Java consFold | 1 / 2 / 10 / 105 | 1 / 0 / 1 / 0 |
  | Ruby cons_all | 2 / 7 / 12 / 29 | 0 / 0 / 0 / 1 |

  | | strings: 16,000 / 64,000 / 256,000, before | after |
  |---|---|---|
  | Ruby push_all | 12 / 86 / 2,133 | 2 / 7 / 27 |
  | Ruby append_strs | 8 / 77 / 1,168 | 1 / 6 / 23 |
  | Python push_all | 3 / 25 / 622 | 1 / 5 / 22 |
  | Python append_strs | 2 / 26 / 595 | 1 / 5 / 20 |
  | Go AppendStrs | 16 / 139 / 1,587 | 0 / 1 / 8 |
  | Java pushAll | 5 / 94 / 856 | 1 / 5 / 10 |
  | Java appendStrs | 5 / 69 / 1,043 | 2 / 10 / 9 |
  | TS pushAll (unchanged) | 1 / 2 / 9 | 1 / 3 / 12 |

  Rust was under 5 ms everywhere before and after. Python's lists are
  tuples, so the list builder there is a Python list that the generated
  code types as the tuple it stands for; `rt.unrev`/`rt.freeze` turn it
  into a tuple before anything else sees it, and a fold starting from an
  empty builder casts it to the accumulator's type, without which pyright
  cannot type a lambda pushed onto it. The unwinding loops `Unrecurse`
  makes bind the recursive result before consing (`let r := result; result
  := x :: r`); the pass reads `result` directly there. New `alias.*` cases
  (Fixtures/Aliasing.lean) cons onto a shared tail, return a builder twice,
  read its head (not a builder), and append to a string read mid-loop or
  captured by a closure, in every language against Lean. Found on the way:
  `[].isEmpty` on an empty literal printed `len(nil) == 0` in Go and
  `#[].size` did not compile in Rust (no element type); both now print the
  constant. Left as it was: a recursion that stays recursive (a lambda
  captures a parameter a loop would rebind, as in `Fixtures.Spike.adders`;
  mutual recursion) still takes its list apart with a copy of the tail
  (`xs.slice(1)`) per call, quadratic in a depth the host's stack already
  bounds; recursions turned into loops walk the list by index.
- **What every operation costs, measured (2026-12-02).** Because control
  flow is translated one for one, generated code can only grow faster than
  Lean through an operation that costs more in the host. Those are a closed
  set (the IR's primitives and a few printer patterns), now listed with
  their cost in Lean and each language in [costs.md](costs.md): 266
  primitives, and 10 patterns. `bin/test` fails when a primitive has no
  row (tests/perf/check_costs.py). `bin/test --perf` runs 21 benchmarks
  (Fixtures/Perf.lean, about n operations each) at n = 2,000, 4,000, 8,000
  and 16,000 in Lean (interpreted by `lean --run`, which keeps Lean's
  in-place updates) and every language, fits the growth exponent (1
  linear, 2 quadratic) and compares it with the table. Exponents from the
  first full run (dev container, arm64):

  | benchmark | Lean | TS | Ruby | Python | Java | Go | Rust |
  |---|---|---|---|---|---|---|---|
  | `consLoop` (`k :: acc`) | 1.00 | 2.01 | 1.76 | 2.27 | 2.02 | 1.56 | 0.99 |
  | `consShared` (`::` onto a held tail) | 1.07 | 2.00 | 1.76 | 2.27 | 1.99 | 2.17 | 2.40 |
  | `consRec` (a hand-written map) | 1.14 | 1.98 | 1.64 | 2.24 | 1.95 | 2.01 | 0.99 |
  | `matchRec` (a list walked by a recursion) | 1.01 | 1.00 | 0.99 | 1.00 | 1.00 | 1.09 | 1.00 |
  | `tailHelper` (a tail taken in a function) | 1.00 | 1.82 | 1.00 | 2.23 | 1.00 | 0.90 | 2.22 |
  | `dropLoop` (`xs.drop 1`) | 1.01 | 1.83 | 0.99 | 2.26 | 1.01 | 0.91 | 1.00 |
  | `parserRest` (skip, then the tail) | 1.00 | 2.30 | 1.01 | 1.95 | 0.99 | 1.11 | 1.95 |
  | `loopRest` (a loop returning the rest) | 1.00 | 2.30 | 1.00 | 1.91 | 1.14 | 1.22 | 1.00 |
  | `prependLoop` (`[k] ++ acc`) | 1.00 | 1.97 | 1.74 | 2.22 | 1.78 | 1.80 | 2.01 |
  | `pushLoop` (push in a loop) | 1.00 | 1.26 | 0.97 | 2.30 | 0.72 | 0.66 | 1.02 |
  | `pushShared` (push onto a held array) | 1.92 | 2.07 | 1.89 | 2.25 | 1.90 | 1.84 | 2.23 |
  | `setLoop` (set in a loop) | 0.99 | 0.99 | 0.97 | 2.10 | 1.00 | 0.99 | 2.51 |
  | `pushCalls` (a pushing loop, entered n times) | 0.99 | 2.06 | 1.84 | 1.94 | 1.98 | 1.75 | 0.99 |
  | `pushField` (push into a structure's field) | 1.00 | 2.02 | 1.74 | 2.19 | 1.99 | 1.95 | 0.99 |
  | `setField` (set in a structure's field) | 1.00 | 1.70 | 1.64 | 2.08 | 2.00 | 1.86 | 2.50 |
  | `strPush` | 1.00 | 1.01 | 1.68 | 1.36 | 1.99 | 1.85 | 0.97 |
  | `strAppend` | 1.00 | 1.00 | 1.68 | 1.47 | 2.15 | 1.86 | 0.91 |
  | `strLength` (`s.length` n times) | 1.00 | 2.02 | 1.83 | 1.00 | 1.85 | 1.98 | 2.00 |
  | `mapInsert` | 1.00 | 1.03 | 1.00 | 1.00 | 1.00 | 1.01 | 1.22 |
  | `mapShared` (insert into a held map) | 2.21 | 1.22 | 1.01 | 1.00 | 1.01 | 1.01 | 2.10 |
  | `mapTwoVersions` (read two versions) | 1.01 | 1.07 | 1.01 | 1.00 | 1.00 | 0.92 | 1.25 |

  What is worse than Lean, by row of costs.md:
  - **`::`** (`list_cons`): a new array in TS, Ruby, Python, Java and Go;
    in Rust too when the tail is shared (`make_mut` copies).
  - **`++` with a short first list** (`list_append`): every language, Rust
    included (it extends the first list with the second).
  - **The tail of a list outside a loop** (`xs.slice(1)`, `xs[1:]`),
    **`List.drop`** and **a loop's remaining list** (`list_dropn`,
    `list_drop`): TS and Python. Ruby (`drop` shares), Java (`subList`)
    and Go (slices) are O(1).
  - **Array updates outside a loop** (`array_push`, `array_set` through a
    structure field or across calls; `array_own`'s copy on every entry into
    a loop): TS, Ruby, Python, Java, Go. Python also in loops (tuples).
  - **String building** (`string_push`, `string_append`): Ruby, Java and Go
    copy; CPython sometimes extends in place (1.4); V8 concatenates lazily.
  - **`String.length`**: O(1) in Lean (the string stores it), a count of
    code points in TS, Ruby (non-ASCII), Java (non-Latin-1), Go and Rust.
    The benchmark's string starts with `ā` so that Ruby and Java count.
  - **Rust clones** where Lean would not: `x.clone().skip(1)` for a tail
    when another branch of the `match` returns the list itself (`rest`,
    `skipSpaces`), and `arr.clone().set(i, v)` when `i` or `v` reads the
    array (`arr.set! (k % (arr.size + 1)) v`), even in a loop. Both are
    the printer's evaluation order, not runtime costs.
  - **Rust maps** are `BTreeMap`s: O(log n) per operation (1.22–1.25
    above).
  - Not worse: maps in the garbage-collected languages (versions), a map
    or array held elsewhere (Lean copies too; the versioned maps do not),
    lists walked by loops or Unrecurse, and every O(n) bulk operation.
  - Method: per-call time is the median of three samples, each repeating
    the call for at least 20 ms, after 0.3 s of warm-up (the JITs: without
    it Java measured 0.2 on a linear benchmark). A language counts as
    worse when its exponent is more than 0.65 above Lean's class (Lean's
    exponent rounded); between 0.35 and 0.65 is reported, not judged:
    Ruby's array copies (1.64: `memcpy` is fast at these sizes), Go's
    `consLoop` (1.56) and CPython's strings. Copying large arrays also
    misses the cache, so quadratic languages often measure above 2.
  - Found on the way: `skipSpaces` (`| ' ' :: t => skipSpaces t | xs =>
    xs`) is a self tail call that stays a recursive call in every language
    (not a loop: Python fails past 1,000 spaces), where `skipBelow`, the
    same shape written with `if`, is a loop. Open.

- **Nested and mutual inductive types (2026-11-30).** LCNF already shows
  them as written: a constructor of `Tree` takes a `List Tree`, mutual
  functions are ordinary calls between declarations, and Lean's auxiliary
  nested types appear only in recursors, which compiled code never calls.
  So the rejection in `ensureType` could simply go. What was missing:
  - `attach` (the usual way to recurse through `List.map`) gives elements of
    type `{x // x ∈ xs}`. `Subtype` is now its value: `attach`,
    `Subtype.mk`, `.val` and a match on `⟨x, _⟩` are the identity.
  - Rust boxed only fields whose type was the type itself. Mutual types
    holding each other inline (`Even.succ (o : Odd)`, `Odd.succ (e : Even)`)
    or through `Option`/pairs had infinite size. A field is now boxed when
    it holds, inline, a type that holds the field's own type inline
    (`List`, `Array` and maps are already on the heap). Before this change
    the rule was only reachable for direct recursion, so existing output is
    unchanged.
  - `deriving Leanto.EncodeJson` derived one type at a time and called
    itself only for fields of exactly that type. It now derives a mutual
    block as one `mutual` group, with the block's encoders as local
    instances so `List Tree` and `List (String × Value)` find them.
  - Writing the fixture: Lean's own termination checker cannot see through
    `kvs.attach.map fun ⟨(k, v), _⟩ => …` for a `List (String × Value)`, so
    the fixture recurses over the pairs with a mutual helper. And `for x in
    arr` over an `Array` fails in every case (not just nested types):
    `Array.forIn` reaches `Array.usize`, which has no primitive. Loop over
    `arr.toList` for now.
  - Mutual recursion uses the host's stack, like two-call tree recursion;
    cases go 300 levels deep (`trees.path`, `trees.expr`).
  - Three backend bugs, not specific to these types, showed up in the
    fixture's output: TS printed `#[a, b]` as `[...[...[], a], b]`, whose
    inner spreads lose the contextual type (union tags widened to
    `string`); TS7022 when a loop copied a union-typed variable it then
    reassigned (TS narrows the copy by the assignment), now cast to the
    type; and Go's type switch bound the scrutinee under its own name even
    when an arm's tail-call loop assigns that parameter, so the assignment
    hit the switch-local copy (a compile error).

- **Two quadratic updates (2026-11-30).** Measured on a state structure
  updated in a loop (now Fixtures/Updates.lean): Rust release, 2,000 /
  4,000 / 8,000 / 16,000 steps.
  - **`acc ++ [x]` went through Lean's `List.appendTR`** in every language.
    Lean's compiler replaces `List.append` by its tail-recursive version
    (`@[csimp] List.append_eq_appendTR`), which the prims table did not
    list, so it was translated through its definition (`List_reverseAux`,
    `List_appendTR` in a generated Init/Data/List/Basic file), rebuilding the
    list each step: Rust 9 / 39 / 156 / 644 ms, TS 8.4 s at 2,000 and 48 s at
    4,000. The prims table now maps the tail-recursive versions of the list
    functions it maps (`appendTR`, `lengthTR`, `mapTR`, `filterTR`, `takeTR`,
    `replicateTR`, `zipWithTR`, `eraseIdxTR`, `mergeSortTR`): Rust under
    1 ms at 16,000, TS 8 / 11 / 50 / 287 ms (a JS array append still copies).
    It also removes those helpers and their files from the output.
  - **Rust copied a map updated through a field.** `{ t with claims :=
    t.claims.insert k v }` after a `t.claims.contains k` check bound `let x =
    t.claims.clone()` first: `t` still held the map, so the copy-on-write
    insert (`Arc::make_mut`) copied all of it, every step: 32 / 147 / 670 /
    3,020 ms. The Rust backend now uses a field path in place of a variable
    bound to it (`inlineProjections`), so the ownership analysis borrows
    `t.claims` for the check and moves it out of `t` for the insert: 0 / 0 /
    1 / 3 ms. Nested updates (`{ o with inner := { o.inner with … } }`),
    `Option` and `Array` fields move the same way. Garbage-collected targets
    still copy a map on every insert (TS 6.5 s for 16,000), as before.
  - tests/rs/tests/updates.rs times 50,000 steps of each shape (bound 10 s;
    milliseconds now, minutes before); tests/ts/updates.test.ts times 3,000
    appends.
- **Map and array updates in the garbage-collected languages (2026-11-30).**
  After the fixes above, every map insert in TypeScript, Python, Ruby, Java
  and Go still copied the map, and every `push`/`++` the array. Measured
  with Fixtures/Updates.lean at 2,000 / 4,000 / 8,000 / 16,000 steps
  (ms, in the dev container):

  | | before | after |
  |---|---|---|
  | TS `insertAll` (a map and a set, 16,000 inserts each) | 139 / 544 / 1,530 / 12,978 | 2 / 3 / 5 / 10 |
  | Go `insertAll` | 381 / 1,292 / 3,007 / 16,744 | 0 / 1 / 7 / 4 |
  | Java `insertAll` | 151 / 295 / 457 / 2,221 | 16 / 4 / 8 / 10 |
  | Python `insert_all` | 8 / 32 / 74 / 898 | 1 / 2 / 5 / 12 |
  | Ruby `insert_all` | 16 / 27 / 56 / 375 | 4 / 6 / 10 / 20 |
  | TS `appendAll` (`acc ++ [x]` in a fold) | 3 / 8 / 34 / 188 | 0 / 0 / 1 / 1 |
  | Go `AppendAll` | 20 / 66 / 336 / 1,039 | 0 / 0 / 0 / 0 |
  | TS `recordAll` (map, `Option` and array fields, through a call) | 89 / 249 / 1,154 / 4,648 | 3 / 9 / 28 / 166 |
  | Go `RecordAll` | 194 / 676 / 2,618 / 10,834 | 39 / 133 / 368 / 1,076 |

  - **Maps keep versions** (design.md §3.4, "Map updates"): the newest
    version holds the host map and an update changes it in place, leaving
    the old version a note to undo it; reading an old version rebuilds a
    copy. This needs no analysis, so it is right however the map is shared,
    including by host code, and covers updates through structure fields and
    across calls, which an analysis of the generated code could not prove
    safe (`claim t k` gets `t` from its caller). An IR pass deciding when the
    old map is dead was the first plan; it would have covered only maps
    updated in a loop inside one function.
  - **Arrays can't keep versions** without changing what host code sees (a
    JavaScript array is its own storage), so `Leanto/InPlace.lean` updates
    them in place only where no other variable can see them: loop variables
    and `foldl` accumulators (`appendAll`). An array updated through a field
    across calls (`recordAll`'s `log`) still copies, as does `x :: xs` (a
    copy on every host's arrays). Python is left out: its lists are tuples,
    and copying one is fast C (`append_all` 170 ms at 16,000).
  - `Fixtures/Aliasing.lean` keeps old maps and arrays alive through
    variables, lists, structures, closures and other maps and reads them
    after updates; every language replays Lean's results (`alias.*` in
    tests/vectors/cases.json).
- **Deep recursion (2026-11-30).** Generated code crashed where Lean did not:
  a function recursing once per element with work left after the call
  (`d + luhnSum ds`, `x :: f xs`) became host recursion, and Python stops at
  about 1,000 frames, JavaScript at about 10,000. `luhnValid` failed on a
  2,000-digit string in Python, 20,000 in TS. In the VERINA corpus 35 of 342
  functions (28 of 163 programs) still recursed; the largest test input was
  30 elements, so nothing caught it.
  - `Leanto/Unrecurse.lean` turns a function whose self calls each sit in a
    `return E[f a]`, `let r := E[f a]` or join-point `assign`, followed by code
    that finishes the function without recursing again, into a loop: at a
    call it pushes the variables the rest of the code needs (one stack per
    variable, typed like it) and loops with the new arguments; a base case
    unwinds the stacks, running each call's remaining code. A tail call just
    loops. Functions whose tail calls `Lower` had already made a loop but which
    recurse elsewhere too (filters) are lowered without the loop first.
  - Stacks are locals built with four primitives (`stack_new`, `stack_push`,
    `stack_top`, `stack_pop`) on an ordinary variable, so every existing pass
    (renaming, liveness, Rust ownership) needed no change; each runtime
    pushes and pops in place (the stack never escapes the call).
  - Each base case gets its own unwinding loop, so `result` is initialised
    where it is declared (tsc, javac and rustc reject a variable assigned only
    in a loop).
  - Left alone: a self call inside a lambda (join points `Lower` emits as
    local functions), under a lazy `&&`/`||`, two calls on one path (tree
    recursion), or a lambda capturing a parameter. Corpus: 35 → 4.
  - `Fixtures/Cases.lean` runs eight recursion shapes 20,000 deep in every
    language; with the pass disabled they fail (`RangeError`,
    `RecursionError`). Not deeper: building a list by `::` is still
    quadratic on the hosts' arrays (see "Accumulators" below).
  - Found on the way: in a `do` block, `return` inside a `match` that
    computes a value ends the whole function; the first version dropped every
    statement after an `if` that way.
- **A realistic app: apps/billing (2026-11-30).** Subscription billing
  (plans, proration, coupons, tax, credit, invoices, refunds, dunning;
  about 750 lines in six modules) written as a user would, as a host Lake
  project requiring leanto by path. What it found in leanto:
  - **Fixed: `lake exe leanto` failed in a project with a `Specs` library.**
    `Main` imported the explorer's models, whose `Specs.Paxos` resolved to
    the host's `Specs` library. The explorer is now its own executable,
    `leanto-explore`, so the `leanto` command depends only on `Leanto`.
  - **Fixed: leanto's `Specs`/`Proofs` libraries claimed the host's
    modules.** Their `globs = ["Specs.+"]` matched the host's `Specs.Billing`,
    and Lake looked for it in leanto's directory. First fixed by listing
    their modules (`roots`); now those libraries are not in the package
    hosts require at all (`dev/`, below), and bin/test checks that the root
    lakefile declares only `Leanto` and `leanto`.
  - **Fixed: names were relative only to a namespace equal to the module.**
    `namespace Billing` in `Billing/Sim.lean` (the usual Lean layout) gave
    `Billing_simulate`; names are now relative to the longest enclosing
    namespace of the module (`simulate`). No existing output changed.
  - **Fixed (2026-11-30): `String.toNat?` was not translated.** In v4.36 it
    goes through `String.Slice`, whose types depend on values. `toNat?`,
    `toInt?`, `isNat`, `isInt`, and `startsWith`/`endsWith` with a `String`
    pattern now redirect to plain Lean definitions in `Leanto/Impl.lean` with
    Lean's exact rules (`_` between digits, ASCII digits only).
  - **Fixed (2026-11-30): "a jump past an enclosing join point".** Several
    `let x := match …` in a row made Lean's compiler emit sibling join points;
    one became a local function and jumped to an outer one that leanto had
    made fall-through. `jumpsPast` now counts jumps from the body of a join
    point that itself becomes a local function.
  - **Open: a module named like a type loses the type's prefix.**
    `Billing.Date.toString` in module `Billing.Date` came out as `toString`.
    The module is now `Billing.Calendar`; leanto could keep the prefix when it
    names a type.
  - **Open: compiler helpers are exported** (`instInhabitedAccount_default`,
    `Status_ctorIdx`), and nullary definitions are functions in TS
    (`catalog()`).
  - **Open: JSON codecs exist only in TS**, so the Ruby host keeps accounts
    as objects; a real Rails app would need them to store an account.
  - **Fixed: `lake env lean` on a file importing the host's `Specs.X`**
    looked in leanto's build directory first and failed. The root package
    is now only `Leanto` and the `leanto` command; leanto's Examples,
    Fixtures, Specs, Proofs, Corpus and `leanto-explore` are a separate
    package, `dev/` (requires leanto by path, sources left in place with
    `srcDir = ".."`), which closes this family of clashes for good.
  - **Derived `BEq` has no lemmas** (symmetry, reflexivity), so specs over
    host-facing records needed small hand proofs; `DecidableEq` would avoid it.
  - **A proof found a billing bug:** `refundsNeverExceedPayments` failed
    because `setInvoice` rewrote every invoice with a given number while
    `findInvoice` checked only the first; a payment report could overwrite a
    refunded invoice. Payment updates now touch only open invoices.
  - **Not a leanto bug, a billing one, found by reading the simulation:**
    periods computed from the previous period's end lose the anchor day (Jan
    31 → Feb 28 → Mar 28 for ever); the subscription now keeps its anchor
    day (→ Mar 31).
- **Code review fixes: soundness and codegen (2026-11-29).** Each has a
  minimal case in `Fixtures/Regress.lean` (§12–20; rejections in
  `Fixtures/Unsupported.lean`, tests/errors), checked in all six languages.
  - *Map keys with a hand-written `BEq`.* Generated maps compare keys field
    by field, so a `BEq` that ignores a field (a semver build tag) made
    Lean and the generated code disagree on which keys are equal. A key's
    `BEq` must now be equality by value (`Lower.nonValueBEq?`), checked on
    the instance the type resolves to and on the one each map operation is
    given: `instBEqOfDecidableEq` (it decides `=`), a library instance of a
    builtin key, `instBEqProd` of such, or for a structure an instance that
    is *definitionally* the field-wise `a₁ == b₁ && (… && aₙ == bₙ)` that
    `deriving BEq` builds (`isDefEq` on symbolic fields, so sound: it holds
    for all values), each field's instance checked in turn; for an enum,
    `cᵢ == cⱼ` must reduce to `i = j`. Lean 4.36 leaves no marker on
    derived instances (`deriving BEq` names its function `instBEqT.beq`,
    which a user can write too), hence the semantic test. `Hashable` only
    places keys in buckets: it changes the order of entries, never which
    keys are equal. A `BEq` written left-associated or otherwise
    non-definitionally equal to the derived one is rejected though correct.
  - *Host-order lists.* `orderFreeLets` let a `HashSet.toList` reach any
    argument of `contains`/`elem`; as the *element* it is compared with
    `==` on lists, which depends on the order. Sinks and maps now name
    their order-blind argument position.
  - *Rust.* An `if` with an empty `then` printed `if !a && b`; it now prints
    the negated condition (`if !(a && b)`, `a != b`). No Lean source we
    found lowers to that shape, so the check is a `#guard` on the backend's
    output for hand-built IR. A module with its own file and submodules
    (`Fixtures.Regress` and `Fixtures.Regress.Child`) was declared
    `pub mod regress_;` (`#[path]`) but referred to as `crate::…::regress`;
    it is now `pub mod regress;` and `regress.rs` declares its submodules.
    Types whose camel-case names coincide (`Point_2d`, `Point2d`) are
    numbered; TS, Java, Ruby, Python and Go already kept types,
    constructors and functions apart (§19 checks it).
  - *Huge `Nat` counts.* Java's `pow`/`shiftLeft` called `intValueExact`
    and printed literal counts past an `int` as `int` literals (did not
    compile); `BigInteger.valueOf(4294967296)` lacked the `L`. Now `0 ^ b`,
    `1 ^ b`, `0 <<< b` give Lean's result for any `b`, and a result past
    2^31 bits is an `OutOfMemoryError`, where Lean runs out of memory too.
    Ruby's `Array#take`/`drop` rejected a bignum count. §15 checks powers,
    shifts, `Char.ofNat`, list and array indices past 2^32 and 2^64 and
    `UIntN.ofNat` in all six; TS, Go, Python and Rust needed nothing.
    Java's `leanto.rt.Fn7`+ are generated for the arities a program uses.
  - *Builtin constructors* (`List.cons`, `Option.some`, `Prod.mk`, …) go
    through `applyConst`, so an under-applied one is a lambda (LCNF
    eta-expands them, so no IR changed).
  - *`panic` is an effect.* The IR passes treated every expression as pure:
    `dropDead` could drop a `panic` and `inlineTemps` move one into a branch
    or past another. Now an effectful `let` is never dropped, and inlined
    only into the next statement when that has no effect of its own.
    Compiled Lean itself floats `let x := panic! …` into the branch that
    uses it and drops unused ones (checked with `lean --run`): leanto takes
    the LCNF before those passes, so a panic whose value is not needed can
    print in the generated code and not in compiled Lean (never the
    reverse). The `!` accessors printed nothing; they now print Lean's
    message, read from the library definition (`PANIC at List.get!Internal
    Init.GetElem:333:18: invalid index`; the C runtime's `Error: index out of
    bounds` for the `@[extern]` `Array.get!`/`set!`), through one new
    primitive `panic_unless ok msg value` in every backend. The bounds test
    makes Raft's and Paxos's generated code wordier. Rust's `Map::filter`
    ran the predicate twice per entry.
  - *`@[implemented_by]`.* The stored LCNF that do-blocks fall back to is
    taken after the replacement, so a user `@[implemented_by g]` was
    translated as `g` silently; it is now rejected there. The early LCNF
    translates `f`'s own definition. Library replacements are trusted
    (design.md §3.6, trust boundary).
  - *Small.* `simpBool` now runs inside lambdas passed as arguments (ORSet's
    `s.adds.any fun x => x.1 == e && …` printed an `if`); Python printed
    `tuple((s).encode())` (precedence 19, past Python's 17); `List.appendTR`
    (`++` in a do-block) is the `list_append` primitive in every backend,
    not only Go.
  - Not done: calls of functions that may panic are still treated as pure
    by the IR passes (Lean's compiler does the same); constructors of one
    type whose names coincide after renaming (`point_2d`, `point2d` in one
    inductive) were not looked at. Corpus rerun: 163 of 170 lowered, 161
    correct in all six languages, as before.
- **Three small examples: FeatureFlags, Money, Validators (2026-11-28).**
  Written as a Lean programmer would, specs in `Specs/`, proofs in
  `Proofs/` (core tactics, no `sorry`), Lean-computed vectors replayed in
  all six languages (1,326 rollout buckets; 346 format/parse round trips
  and 63 parse cases; 110 Luhn, 81 IBAN and 50 check-digit cases).
  - *leanto gaps hit, fixed generally* (Fixtures/Regress.lean §11, tested
    in all six): `ByteArray` was rejected as a runtime type, so the idiomatic
    `s.toUTF8.foldl` did not lower. It is now an `Array UInt8`, with a new
    primitive `string_to_utf8` (TS `TextEncoder`, Ruby `bytes`, Python
    `encode`, Java `getBytes(UTF_8)`, Go `[]uint8(s)`, Rust `bytes()`) and
    `ByteArray.foldl`/`size` mapped to the array primitives. `UInt8.toUInt32`
    and the other width conversions had no primitive; they lower through
    `Nat` (`uint32_of_nat (uint8_to_nat b)`; narrowing wraps), correct but
    wordy (`Nat::from(u64::from(b)).to_u32_wrapping()`): a direct widening
    in each backend would read better. Rust typed a fold's literal initial
    value as `Nat` whatever the fold's type (`fold(Nat::from(2166136261), …)`
    over `u32` did not compile). Clippy's `redundant_closure` fires on a
    Lean `(Int.ofNat ·)`; allowed like the other source-shaped lints.
  - *Proof notes.* `Money.parse` validates separators by comparing the
    input with `groupThousands` of its digits rather than with a hand-written
    state machine; that keeps the code short and makes the exact
    characterization (`parse s = some x ↔ s = format x ∨ s = format x
    without ','`) provable. Its key step is that digits without leading
    zeros are `digits` of their value (right-to-left induction; core has no
    `List.reverseRecOn`). Core's `Char` lemmas suffice (`isDigit_iff_toNat`,
    `toNat_inj`, `ofNat_toNat`); there is no `toNat_ofNat`, so the ten digit
    characters are checked by cases. `if_pos`/`dif_neg` are deprecated in
    v4.36; `simp [h]` after unfolding works instead.
  - Not covered: IBAN lengths per country (not checked by `ibanValid`, by
    choice); `luhnSum` is recursive, so a Luhn number of more than ~1000
    digits would hit Python's recursion limit.
- **Semver and OR-Set showcases, and the leanto work they needed
  (2026-11-28).** Two new examples with Lean-computed vectors replayed in
  all six languages and proofs (README "Examples"). Leanto fixes, each
  general and with Fixtures cases:
  - *Set algebra*: `HashSet`/`HashMap` `∪`, `∩`, `\`, `filter`, `all`,
    `any`, set `==`, `ofList`/`ofArray`, `insertMany` (from a `List` or an
    `Array`) are primitives in all six backends; `HashMap.union` keeps the
    second map's value, `∩`/`\` the first's entries, `HashMap.ofList` the
    last value (all checked against Lean). A partial application of a
    typed or table primitive (`probe.map s.contains`) printed as a raw
    `rt.map_contains(u)`; it is now eta-expanded.
  - *Keys by value*: pairs, structures (no type parameters) and enums of key
    types are valid keys. Ruby (`Data`), Python (frozen dataclasses,
    tuples), Java (records) and Go (comparable structs: `rt.Nat` is a
    comparable value) needed nothing. TS: `rt.ValueMap`, a `Map` subclass
    keyed by a canonical string of the value, used as soon as a key is an
    object (a plain `Map` keyed by an interface compares identity, so a
    point inserted twice counted twice). Rust: `Map` is a `BTreeMap`, so
    generated types now derive `PartialOrd, Ord`. Assumption, documented
    in Lower: the key's `BEq` is structural (`deriving BEq`).
  - *Iteration whose order cannot matter*: `HashSet.toList` and
    `HashMap.keys/toList/values` lower to host-order lists when a dataflow
    check (`Lower.orderFreeLets`) shows the list only reaches
    `HashSet.ofList`/`insertMany`, `length`, `any`, `all`,
    `contains`/`elem` or `isEmpty`, possibly through `map`/`filter`/
    `filterMap`. `List.sum` is not a sink (a user `Add` need not commute).
    The four corpus tasks still fail: they iterate inside loops (stored
    LCNF, already inlined to folds), fold to a maximum or `find?`.
  - *Strings*: no string ordering existed. `String.decidableLT` is
    `string_lt` (code point order: JS and Java compare UTF-16 units, so
    their runtimes walk code points; Ruby, Go and Rust compare UTF-8 bytes,
    which is the same order), `String.decLE` is `¬ b < a`, and
    `String.compare` (an `@[extern]` specified on UTF-8 bytes) is
    redirected to `Leanto.Impl.stringCompare`, a Lean definition lowered
    like library code: a small, general mechanism for externs.
    `String.isEmpty` is `s == ""`.
  - *Do-blocks*: the stored LCNF inlines `splitOn` to
    `splitOnAux s sep 0 0 0 []`; Lower recognises exactly that call, also
    when the compiler replaced the `[]` by a `cases` discriminant known to
    be `[]` in that branch. A type parameter passed on as an fvar (stored
    specialisations over `Type u`, from `List.flatten`) was an "unbound
    variable".
  - *Printing*: IR folds `"a" == "b"` on literals and `if` on a literal
    (the inlined `splitOn` guard, which tsc rejects as a comparison with no
    overlap); TS prints `[a, ...[b, ...[]]]` as `[a, b]` (enum literals in
    nested spreads lost their contextual type); Rust prints
    `match o { None => return None, Some(x) => … }` as `let x = o?;` and
    passes `f.as_ref()` to `Option::map` (two clippy lints).
  - Proofs: Std's `TransCmp`/`compareLex`/`List.compareLex` instances gave
    semver precedence's total preorder almost for free; `HashSet` lemmas
    (`mem_union_iff`, `mem_diff_iff`, `mem_filter`, `any_eq_true_iff_
    exists_mem`, with `deriving ReflBEq, LawfulBEq` on `Tag`) gave the
    CRDT laws. Not proved: semver's whole-string parse/print round trip
    (`String.splitOn` works on byte positions and has no lemmas); the
    vector generator checks it on every valid input instead.
- **Closing the corpus gaps (2026-11-28).** The five ranked gaps of the
  VERINA run, one at a time, each with Lean-computed cases in
  `tests/vectors/semantics.json` (now ~8,800) replayed in all six languages.
  Corpus: **lowered 132 → 163 of 170; behaviour-correct 128 → 161 in each of
  TS, Ruby, Python, Java, Go and Rust, 0 failures.**
  - *Strings and characters* (13 functions + the 2 the harness could not
    build): `Char` is `Ty.char`, a Unicode scalar value: a one-code-point
    string in TS/Ruby/Python, an `int` code point in Java (`char` is a UTF-16
    unit), `rune` in Go, `char` in Rust (design.md §3.3). JS compares strings
    by UTF-16 units (U+E000–U+FFFF sort above astral characters), so TS
    orders through `codePointAt` unless one side is a literal below U+D800.
    `Char.ofNat` of a surrogate, past U+10FFFF or past 2^32 is `'\0'`
    (checked). Whole-string operations only (`toList`, `mk`/`ofList`,
    `push`, `singleton`, `splitOn`); `String.Pos` functions are not mapped
    and the corpus did not need them (`splitOn` was the one user, through
    `splitOnAux`'s byte positions). `splitOn`: Ruby's `split` drops trailing
    empty parts, maps `""` to `[]` and splits `" "` on whitespace runs;
    Java's takes a regex: both runtimes wrap it. Lean's `Char.isUpper`/
    `toUpper` (ASCII only) are lowered from Lean's own definitions; `c.val`
    comparisons and `Char.ofNat 65` fold into `Char` comparisons and
    literals (`IR.peephole`). A typed primitive now drops instance arguments
    even when the instance `let` is shared with another call.
  - *`panic!` and the `!` accessors* (7): `panicCore` is a primitive that
    prints the message (built by Lean's own `panicWithPosWithDecl`) to
    stderr and returns the `Inhabited` default, as Lean does.
  - *`HashSet` and `HashMap`* (2 of 6): `Std.HashSet α` is the map type
    `α ↦ Unit`, so its order-independent operations reuse the map
    primitives. Lean's iteration order (`toList`, `fold`, …) depends on its
    hash functions (MurmurHash for strings) and the table's whole
    insertion/erasure/resize history; reproducing it means emulating Lean's
    table in six runtimes instead of host maps, so those stay rejected, now
    with an error naming the operation even when it was inlined. That keeps
    4 functions out (advanced_29/35/55, basic_22); all four use the order in
    an order-independent way (`any`, a max fold, `find?` of the unique
    majority, `mergeSort` afterwards). Found on the way, before it could
    ship: in a do-block's stored LCNF `HashSet.insert` is
    `HashSet.mk (HashMap.mk (DHashMap.mk (Raw₀.insertIfNew …)))`, and Lower
    treated every `HashMap.mk` as `{}`, which would have printed an empty
    map for each insert; Lower now sees through the wrappers and only
    `Raw.mk` is a fresh table.
  - *`Type u` arguments* (6): `Array.mapIdx` is `mapIdxM` over `Id`
    (stored: `mapFinIdxMUnsafe` over `USize`) and `List.foldrTR` is
    `Array.foldr` with universe-polymorphic arguments. A general fix would
    specialise monadic library code to `Id` inside Lower; instead `foldr`,
    `mapIdx` and `zipIdx` map natively (one runtime helper each).
  - *`Nat.pow`, `land`, `lor`, `xor`* (4): primitives everywhere.
  - Diagnostics: an error about a `let`'s type names the operation that
    produced it (the old "types as values (`Prop`)" came from
    `Int.instLinearOrderPackage` feeding `HashMap.toList`).
  - New failures exposed behind the old first errors, all fixed: Rust
    clippy `comparison_to_empty` (`s == ""` → `is_empty()`) and
    `manual_range_contains` (Lean's own `'a' ≤ c ∧ c ≤ 'z'`, allowed); TS
    `const xs = []` from `#[]` (now annotated); pyright on a type parameter
    that occurs once, bare (`A | None`).
  - A code review of the backends found six issues, fixed with cases in
    Fixtures/Regress.lean: `-(-a)` printed `--a` (a JS pre-decrement:
    `negNeg 5 = 4`); `Int` constructor matches bound the `Nat` payload to an
    `Int` (Rust did not compile; Go special-cased it); TS spread a wider
    structure in a record update; a union field `tag` clashed with TS's
    discriminant (now `tag_`); `foo?`/`foo_` were one identifier in every
    backend (`IR.declIdents` now keys by Lean name) and Java locals
    `double`/`double_` collided; a dead `map_get` entry.
  - Left: the 4 order-dependent map/set uses, `Float` (2, on purpose), a
    structure with instance parameters (1, dependent type); 2 functions
    lower but have no Lean results (their VERINA inputs do not elaborate).
- **Layout, and the merged edge cases (2026-11-28).** `Examples/` now holds
  only Billing, Paxos, Raft and the explorer's models (`Examples/Explore/`);
  every test input moved to the Lean lib `Fixtures` (namespace `Fixtures.*`),
  whose root imports `Examples` and is the one generation root: each
  language has one tree, `tests/<lang>/gen` (the Java/Go/Python edge trees
  are gone). The explorer library is `Leanto.Explore`
  (Leanto/Explore/Core.lean) and the CLI `leanto explore`. plan.md became
  design.md and this file. The four overlapping edge-case sets (Examples.Edge
  with edge.json, Examples.EdgeClosures, numberedges.json, the runtime-level
  semantics.json) are one fixture, `Fixtures/Semantics.lean`, with ~7000
  Lean-computed cases in tests/vectors/semantics.json replayed by all six
  suites through the generated functions (before: Java+Go, Python, Go, Rust
  each saw one set). The function-level cases of numberedges.json for
  `Numbers.wrap64/mix/udiv/…` were compositions of primitives now covered
  directly, and `Fixtures.Numbers` keeps its own tests. Generating the
  old Edge cases for Rust for the first time found three Rust bugs, fixed:
  a closure consed onto a list (`List::cons(Arc::new(|…| …), acc)`) has
  the closure's own type, not `Arc<dyn Fn>` (now cast); parameters only
  passed on to a self call trip clippy's `only_used_in_recursion` (now
  `_`-prefixed); and closure-typed tuples trip `type_complexity` and
  `arc_with_non_send_sync` (allowed crate-wide in the generated lib.rs:
  aliases or `Send + Sync` closures would be the real fixes). The corpus
  merge also made Rust use `IR.disambiguate`/`FnDecl.uniqueLocals` like
  Ruby and Python, squeeze `__` in identifiers (`List.findIdx?.go`), and
  print `if c { true } else { false }` and `match xs { [] => true, _ =>
  false }` as conditions (clippy `needless_bool`; the `Decidable`-as-`Bool`
  fix produces them). Corpus rerun with all six languages and Rust's
  checker (`cargo clippy -D warnings`): the first run gave Rust 118/170
  (10 `check` failures, behaviour correct): 3 unused `Nat` imports (a bare
  literal registered the import; fixed) and 7 style lints on shapes that
  mirror the user's Lean source (identical branches, `let x := e; x`, a
  hand-written `Option.map`, nested `if`s), now allowed in the generated
  lib.rs with correctness lints still on. Rerun (~24 min): **TS, Ruby,
  Python, Java, Go, Rust: 128/170 each, 0 failures**, 42 skipped (38 not
  lowered, 4 not runnable by the harness).
- **Corpus measurement (2026-11-28): VERINA.** `bin/corpus` (not in
  bin/test; ~28 min on 2 cores with the checkers and Python) runs leanto on 170 of VERINA's 189 Lean 4 tasks
  (Apache-2.0, vendored in corpus/; 19 excluded for v4.18→v4.36 API drift,
  none for Mathlib: only specs and proofs used it, and those are stripped).
  Each implementation is tagged `@[leanto]` mechanically; Lean's own results
  on VERINA's test inputs (761 cases) are replayed against the generated
  code. Headline: **132/170 lower (77.6%)**; behaviour-correct on every input:
  **TS 123 (72.4%), Ruby 119 (70.0%), Java 120 (70.6%), Go 120 (70.6%),
  Rust 122 (71.8%)** of 170 (93-96% of the 128 that lower and the harness can call). Details:
  corpus/REPORT.md. **Correctness bugs found (12 functions, 5 causes):**
  `Decidable.isTrue`/`instDecidableNot` translated as a structure while typed
  `Bool` (TS/Ruby: every `≠` is truthy, silently wrong; Java/Go: compile
  errors; 6 functions); `instDecidableEqList` lowers `=` on non-empty lists to
  `unreachable`; Ruby snake_case collisions (`CountLessThan`/`countLessThan`
  recurse forever; param `N` clobbered by local `n`: wrong result); Ruby
  `Data.define` resolving to `Init::Data` (load-order dependent); Java/Go
  `xs[i]!` on nested arrays (untyped `Inhabited` default). **Top 5 lowering
  gaps** (functions blocked): String/Char functions (`String.toList`,
  `String.mk`, `Char.ofNat`, positions) 13; `panic!`/`get!`/`head!`/`xs[i]!`
  (`panicCore`) 7; `Std.HashMap`/`HashSet` beyond the mapped ops (`toList`,
  `HashSet`) 6, whose error says "types as values (`Prop`)" without naming
  the operation; library code with `Type u` arguments (`Array.mapIdx`,
  `Array.foldr`) 6; `Nat.pow` 3. `Char` itself lowers as a structure over
  `UInt32`, so even functions that lower cannot take or return chars natively.
- **Corpus bugs fixed (2026-11-28).** All five, each with a minimal shape in
  Examples/Regress.lean (now Fixtures/Regress.lean) and tests in every
  language's regress test (Rust's added in the Layout entry's merge). (1) `Decidable` is a
  `Bool` in Lower: `isTrue`/`isFalse` are literals, `Decidable.intro b _` is
  `b`, `instDecidableNot/And/Or` are bool prims. (2) Root cause of the
  `instDecidableEqList` `unreachable`: in v4.36 `Decidable` is a structure
  (`Decidable.intro decide proof`), so `cases` on it has one `intro` alt,
  while lowerCases looked for `isTrue`/`isFalse`. (3) Backends that rename
  (Ruby, Python) disambiguate with `IR.disambiguate` (module functions,
  exported ones keep their names; Go now prefers exported too) and
  `FnDecl.uniqueLocals` (params keep theirs); a new backend that renames
  should call both. (4) Ruby always writes `::Data`. (5) A generic call with
  no value arguments (`Array.instInhabited`) keeps its typed `let`, and
  TS/Python annotate it. bin/corpus now runs bin/test's checkers on every
  task (a checker failure is a failure, kind `check`) and covers Python;
  the checkers found 3 more (pyright: `(x, *xs)` widened through loops;
  now `rt.list_cons`). Rerun: **TS, Ruby, Java, Go, Python: 128/170 each**,
  i.e. every function that lowers and that the harness can call (~28 min).
- **Go backend (2026-11-28).** `Backend/Go.lean` prints the same Core IR
  with no IR or `Lower` changes; the output is gofmt-clean and passes
  `go vet` and `staticcheck -checks all`, and reproduces every test,
  including the 240 Paxos and 180 Raft runs (0.3 s and 0.5 s under
  `go test`), `tests/vectors/edge.json`, and `tests/vectors/numberedges.json` (Lean's own results for
  `Nat`/`Int`/`UIntN`/`String.length` on edge values, including values past
  2^64). What did not map one to one:
  - **Go needs types the IR leaves implicit.** `nil`, `[]T{}`, `rt.None[T]()`,
    number literals (`rt.NatOf(3)`, `rt.IntOf(-1)`, `uint8(3)`), generic struct
    literals (`Pair[A]{…}`) and union values passed to a generic function
    (`Phase(PhaseDone{})`, or Go infers `PhaseDone`) all depend on the type.
    The printer infers expression types (`synth`, from locals, signatures and
    field types) and prints every expression against an expected type. A
    generic call whose type parameter occurs only in the result gets explicit
    type arguments.
  - **`rt.Nat`/`rt.Int` keep big values as bytes in a string**, not a
    `*big.Int`. Values are then immutable by construction (math/big never
    shares a mutable value), and since every number has one representation, `==`
    is value equality: `Nat` works as a map key, in `slices.Contains`, and in
    structs compared with `==`. Arithmetic beyond 64 bits converts to math/big and
    back.
  - **gofmt spacing is not cosmetic for `gofmt -l`**: `i+1` inside an index or
    a multi-argument call, `a + b` at the top. Expressions are a small Go AST
    printed with go/printer's own `binaryExpr`/`cutoff` rules; struct fields
    and `const` blocks are aligned the way tabwriter aligns them.
  - `List.appendTR` (what `++` on lists becomes) conses onto a reversed copy
    one element at a time, which is quadratic on slices: Paxos took 4 s in Go.
    The printer emits `slices.Concat` for it instead (0.3 s), so this one
    library function is mapped by the backend, not by `Lower.prims`. The
    general fix is still the linearity pass in "Accumulators are O(n²)".
  - Record updates (`{ n with promised := b }`) print as a copy and field
    assignments before the statement (`node := n; node.Promised = …`), not
    as a literal that lists all twelve fields.
  - Go statements: an `if` whose `then` returns is followed by its `else`
    unnested; a type switch binds the scrutinee only when an arm reads a
    field; `default: panic(rt.ErrUnreachable)` makes switches terminating.
  - **Closures in loops need nothing special**: locals declared in a Go loop
    body are fresh each iteration (like JS `const`), and loops whose
    parameters a lambda captures stay recursive (`Lower`). Go ≥ 1.22 also
    makes `for` clause variables per iteration; the generated loops have none.
    `Examples.Edge` (`closures`, `selfRefs`, `captureLoop`) checks it: all 71
    of its vectors pass in Go.
  - `Nat` matching on `Int` (`| .ofNat n =>`) binds the `Int` value under a
    `Nat` type in the IR; Go converts with `.ToNat()` there.
  - Names: exported MixedCaps from `TS.declIdent` (`Cluster_init_forInLoop`
    → `ClusterInitForInLoop`, `id` → `ID`), deduplicated per package;
    constructors are `TypeCtor` (`ShapeCircle`, `TierGold`); locals that hit
    keywords, builtins or import aliases get a `_` (`range_`). Packages
    whose names clash in one file are aliased by their path
    (`rangebasic "leanto.gen/init/data/range/basic"`).
  - Not done: a JSON codec, `IntN`/`USize`, mutual recursion; the generated
    record-update temporaries could reuse a single-use local instead of
    copying it.
- **Java backend (2026-11-28).** `Backend/Java.lean` prints the same Core IR
  (no IR or `Lower` changes) and passes every ported test: Paxos 240 runs +
  500 seeds and Raft 180 runs + 200 seeds, ~3.5 s under JUnit. Shape: one
  `final` class per Lean module (`examples.Billing`, `init.data.list.Basic`)
  with static methods and *nested* types. Nested, not top-level, because
  top-level public types need a file each, and two modules of one package
  (`Examples.Spike.Pair`, `Examples.Classes.Pair`) would collide; nested
  names also read like Lean's namespaces (`Spike.Shape.Circle`). Names come from
  `TS.declIdent`, with Java keywords and `Object` method names
  (`hashCode`, …) suffixed `_` (`double_`, `default_()`). Things that did not
  map one to one:
  - **Expressions are typed.** A literal is `BigInteger.valueOf(3)`, `3L` or
    `3` depending on context, so the printer passes an expected type down
    (from `let` types, parameter and field types, the primitive's operand
    types). Every local gets its declared type (no `var`): `var` infers
    `List<Object>` from `List.of()`.
  - **Inference through method chains.** `xs.stream().map(f).toList()` infers
    the element type from the lambda alone, so a lambda returning a union
    constructor gives `List<Circle>`, not `List<Shape>`. Collection functions
    are runtime helpers (`Rt.map(xs, f)`), which take the target type.
  - **Boxing.** Generic code holds `Long`/`Boolean`; `==` on two `Long`s compares
    references (wrong outside -128..127), so `UIntN` equality casts an
    operand that may be boxed: `(long) a == (long) b`.
  - **Enum `switch` statements are not checked for exhaustiveness**, and a
    variable assigned in each arm is not definitely assigned after it. A match
    whose arms are all `return e` becomes `return switch (x) { … }`
    (checked); otherwise the statement ends with
    `default -> throw Rt.unreachable()`. Unions use sealed interfaces, and
    those switches are exhaustive with no `default`.
  - **Effectively final captures.** The printer copies a reassigned local
    into a fresh one before a statement whose lambdas capture it. Today's
    lowering never produces such code (loops whose parameters a lambda
    captures stay recursive, and each loop iteration's locals are fresh in
    Java), so this path is a safeguard and no test reaches it.
  - Simultaneous assignment uses a temporary only for a value that reads a
    target assigned before it.
  - `UInt64` is a `long` bit pattern: `Long.compareUnsigned`,
    `Long.divideUnsigned`, `>>>`; `toNat` adds 2^64 when negative. Narrower
    widths mask (`& 0xFFFF_FFFFL`), and shift by the amount `% bits`.
  - Not done yet: a JSON codec, records' `with`-style updates (record
    updates print the full constructor), checking that two Lean names never
    escape to the same Java name.
- **Python backend (2026-11-28).** `Backend/Python.lean` prints the same Core
  IR with no IR or `Lower` changes. `pyright --strict` (1.1.414) reports zero
  errors on the generated package and the tests; every module imports under
  `python -W error`; pytest passes every port, including all 240 Paxos and 180
  Raft runs (~10 s for the whole suite). Shape: the output directory is one
  package (`__init__.py` everywhere, `py.typed`, `leanto_rt.py` at its root),
  a module per Lean module (`init/data/list/basic.py`), relative imports
  (`from ..init.prelude import BEq`; a name that would clash is imported
  through its module instead), `from __future__ import annotations`, PEP 695
  generics (`def first_or[A](xs: tuple[A, ...], d: A) -> A`), `dataclasses.
  replace` for record updates of non-generic structures, a docstring per
  function pointing at the Lean source. Things that did not map one to one:
  - **Lambdas are one expression.** A multi-statement one becomes a local
    `def _f(…)` printed before the statement that uses it (and `let f := fun
    …` is always a `def`). A lambda that would need such a def is never
    inlined into a comprehension or another lambda, since the def could not
    see their parameters. `fun x y => f x y` prints as `f` (also because
    pyright widens `Literal` arguments to `str` when it infers a lambda's
    parameters from a generic dictionary like `BEq[Role]`).
  - One-element lambdas passed to `map`/`filter`/`any`/`all`/`find` become
    comprehensions (`tuple(twice(n) for n in xs)`, `next((o for o in os if
    o.id == id_), None)`); folds are `functools.reduce`.
  - **Closures capture variables**, and a `while` body is no scope: a function
    created in a loop that captures the loop's per-iteration state is a `def`
    binding it as a default argument (`def _f(y: int, x: int = x) -> int`).
    Covered by `Examples/EdgeClosures.lean` (`addersOf`, `pickersOf`).
  - **Python scoping:** assigning a name anywhere in a function makes it local
    in all of it, so a local named like a module-level function, class or
    import (or a builtin the code uses: `len`, `max`, `id`) gets a `_`. Union
    constructor classes are module level; one that clashes with another type
    or constructor is prefixed with its type (`ShapeEmpty`).
  - Lists are `tuple`s: no list pattern in `match` (a `[h, *t]` pattern
    binds a `list`), so List/Option matches are `if`s. `x :: xs` is
    `(x, *xs)` (O(n), as in Ruby and TS).
  - Precedence: comparisons chain in Python, so their operands are always
    parenthesised unless tighter; `not` is looser than `==` (`not a == b`
    prints `a != b`).
  - **Recursion depth:** everything the examples exercise is a loop or a
    native operation. What still recurses: functions kept recursive because a
    lambda captures a parameter (`Spike.adders`) and non-tail recursion,
    both at one Python frame per element (limit ~1000), and
    `rt.merge_sort` (log2 n). An explicit-stack lowering (M3) would fix the
    first two for every backend.
  - Not done yet: a JSON codec, checking that two Lean names never
    snake_case to the same Python name, and `Option` boxing.
- **Rust backend (2026-11-28).** `Backend/Rust.lean` prints the same Core IR
  as a Cargo crate (edition 2024; deps num-bigint/-traits/-integer only) with
  no IR or `Lower` changes. The crate builds warning-free and passes `cargo
  clippy -D warnings` with no `allow`s; tests/rs replays every TS test,
  the 240 Paxos and 180 Raft runs (~0.7 s and ~0.9 s) and
  `tests/vectors/semantics.json`, a new Lean-computed table of §3.4 edge cases
  (Nat/Int operators across the 64-bit boundary, UIntN wrapping and shifts,
  `String.length`), which the other backends can replay too.
  - **Ownership: everything by value**, Lean's own convention. Functions
    and closures take owned arguments; per statement, a liveness pass
    (`liveBlock`) moves a variable or field path (`n.peers`, `p.0`) at its last
    use and clones it at earlier ones (`&keep`); comparisons, `len`, lookups
    borrow. Reads in value positions (call arguments, tuples) may move after
    earlier clones of the same variable; reads inside struct literals may not
    (`..base` is evaluated last). Borrowing parameters instead was rejected:
    every update of a borrowed list would copy it, which defeats `rt::List`'s
    in-place updates. Locals are dropped at the end of their scope, not at
    last use, so a list also held by a dead local is still copied on update
    (Lean frees it earlier); `drop` insertion would fix that.
  - `rt::List` is `Arc<VecDeque<T>>`, not `Arc<Vec<T>>`: Lean's
    tail-recursive library code builds lists with `x :: acc`, which is O(1)
    at the front of a deque. With copy-on-write, the accumulator problem below is
    gone for this backend: a 10^6 push loop and `List.appendTR` over 10^6
    elements run in linear time (tests/rs/tests/linear.rs).
  - `rt::Map` is `Arc<BTreeMap>`: leanto exports no map iteration, and an
    ordered map has `Eq`/`Hash`, so structures holding maps can derive them.
  - Literals are bare where an operator impl takes them (`n - 1`, `x == 0`,
    `3 * &r`; `Nat` implements the operators against `u64` both ways) and
    `Nat::from(15)` elsewhere; big ones are `Nat::lit("…")`.
  - Shapes printed specially to stay clippy-clean: join points become `let y =
    if … { v } else { return …; };` (`needless_late_init`), `match`es
    answering true/false become `matches!`, `match o { None => d, Some(x) => x
    }` becomes `o.unwrap_or(d)`, `fun x => f x` is `f`, and the last statement
    of a function or closure is its value (`needless_return`).
  - Function values are `Arc<dyn Fn(A) -> B>` (`move` closures; captured
    variables still needed are cloned into a block first). Closures passed
    to `map`/`fold`/`filter`/… are plain closures that borrow; join points
    turned into local functions are plain closures too.
  - Types holding a function derive only `Clone`; enums derive `Copy`. Every
    function type parameter is `Clone` (plus `'static` when closures are
    involved).
  - Not done: recursion through `Option`/`List` fields is rejected by the
    frontend anyway (only direct self fields are boxed, tested by hand, no
    example in the repo); mutual recursion; a JSON codec; `drop` at last use;
    line breaking beyond struct literals and tuples (no rustfmt pass).
  - **Corpus (merged with main, 2026-11-28):** Rust is in bin/corpus (a harness
    crate per function depending on the generated crate, one cargo target
    dir per worker; the run grows from ~11 to ~14 min). 122/170
    behaviour-correct; the 6 failures are the `Decidable`-as-structure bug
    (build errors, like Java/Go). The run found two Rust naming collisions,
    the same as Ruby's: param `N` shadowed by a local `n`, and
    `CountLessThan`/`countLessThan` defined twice. Fixed in Rust.lean: each
    function's locals get distinct identifiers (`localNames`: snake_case
    names keep theirs, `N` becomes `n_`), and function identifiers are
    deduplicated per module.
- **Raft merged (2026-11-28).** Examples/Raft.lean (383 lines: election,
  replication, commit; crashes, partitions, duplicated packets) and its
  vectors (tests/vectors/raft.json, 180 runs, four safety checkers). Generated
  TS and Ruby both reproduce every run. The Raft agent's own report was lost
  (its agent process ended mid-turn, `terminal_exited`; its pushed commits
  were intact). Its unpushed work on an in-place linearity pass for the
  accumulator problem is not in the tree: that problem is still open (below).
  **Election safety proved (2026-11-28):** `Examples.Raft.electionSafety :
  Spec.electionSafety`, no `sorry`, standard axioms (checked in
  Proofs/Axioms.lean). Specs/Raft.lean (~80 lines): a cluster of `size`
  nodes `Node.init i (others size i)`; steps are election timeout,
  heartbeat, client request and crash-restart (`Node.restart`: persistent
  state survives, an assumption about the host's storage) at any member,
  and delivery of any packet ever sent. `elected` is history: a step that
  makes a node leader, or leader of a new term (`Cluster.observe`'s
  condition), appends `(term, id)`; the property is that two entries of one
  term name the same node. Proofs/Raft.lean (~600 lines, core tactics only):
  a node's vote in term `t` (`CommitTo`: a granted `vote t` packet, or
  itself when it won `t` or is a candidate/leader of `t`) is at most `t`
  and, at its current term, its `votedFor`; so a node commits to one node
  per term, ever. A candidate's `votes` all committed to it in its term, and
  every election is backed by a quorum of commitments; quorums intersect.
  Per-event node facts (`Good`) are proved once per handler and lifted to
  the system by one `preserve` lemma; a 3-node run that elects a leader is
  checked reachable, so the spec is not vacuous. No model bug found. Not
  proved: log matching, leader completeness, state machine safety (still
  runtime checks and explorer properties).
- **`include_str` is not tracked by Lake's hashes:** editing runtime/*/*
  left the embedded copy stale. bin/test now deletes the backend build
  outputs when a runtime file changes.
- **Maps** (`Std.HashMap`, from the Raft work) are native: TS `ReadonlyMap`,
  Ruby frozen `Hash`. Operations whose result depends on iteration order are
  not mapped, since Lean's order is its hash order.
- **Ruby backend (2026-11-28).** `Backend/Ruby.lean` prints the same Core IR
  as TS with no IR or `Lower` changes, and passes the same tests, including
  the 240 Paxos runs (~3.5 s under Minitest, vs ~0.3 s in node). Shape: one
  file per module (`examples/paxos.rb`, `require_relative` between them),
  nested `module Examples; module Paxos` with `module_function` defs, names
  snake_cased from `TS.declIdent` (`Cluster_init_forInLoop` →
  `cluster_init_for_in_loop`, `instBEqMoney` → `inst_b_eq_money`);
  `Data.define` structures with keyword construction and `n.with(f: v)` for
  record updates (only when the base local has the same type: `.with` keeps
  the receiver's class, unlike TS's structural `{ ...x }`); unions as a
  module of `Data` classes; enums as symbols plus a `%i[...]` constant.
  Things that did not map one to one:
  - **`while` bodies are not scopes.** A lambda created in a loop that
    captures a local of the body sees later iterations' values (JS `const`
    is per iteration). Such loops print as `loop do … end`, whose block gives
    each iteration fresh locals (`return`/`next` keep their meaning). The rest
    stay `while true`.
  - Only a single-expression lambda literal becomes a block
    (`items.reduce(0) { |acc, i| … }`); a multi-statement one is passed as
    `&->(…) { … }` so its `return` leaves the lambda, not the method.
  - Inside `module Init; module Data`, `Data` is that module, so files whose
    module path (or a type or constructor) is named `Data` use `::Data.define`.
  - Members that clash with `Object`/`Data` methods (`hash`, `with`,
    `members`, `to_h`, …) and module functions that clash with `Module`/
    `Kernel` methods (`name`, `loop`, `p`, …) get a trailing `_`.
  - Precedence: Ruby's own table; bitwise and shift operands are always
    parenthesised, `==`/`<` are non-associative. UIntN masks with
    `& 0xFFFF_FFFF_FFFF_FFFF`; shifts are taken modulo the width.
  - Join point variables need no declaration: a local assigned in a branch
    stays visible after the `if`.
  - Not done yet: type information in the output (comments or RBS), a JSON
    codec, and checking that two Lean names never snake_case to the same
    Ruby name (`fooBar` and `foo_bar`).
- **Spec review note (Paxos):** `Spec.agreement` compares choices within one
  state. It does not by itself say that a node never replaces a chosen value
  with a different one later; the proof's invariant implies that (a chosen
  value was voted by a quorum, and the vote history only grows), so a
  stronger `Spec.stableAgreement` over whole executions should be cheap.
  This is the kind of gap spec review is for; worth turning into a checklist
  item for M5's PR spec summaries. **Explored (2026-11-28):** `explore
  paxos --nodes 2 differ agreement stableAgreement` (every reachable state)
  finds no run that satisfies one and not the other. On the mutants, runs
  violate agreement without breaking stability, and never the reverse. The
  reason: a node's `chosen` changes only through `decided w` from a node
  holding `w`, so the first change of any node's value happens in a state
  that already disagrees. For this `step`, `Spec.agreement` implies
  stability. The gap is in the spec, not in this protocol.
- **North star: distributed protocols (2026-11-28).** `Examples/Paxos.lean`
  is single-decree Paxos written as idiomatic Lean (not shaped to leanto),
  plus a seeded cluster simulator, also in Lean. leanto generates both; the
  generated cluster reproduces 240 Lean runs exactly (decided values, message
  counts, final RNG state, ballots) and agreement holds on 500 more seeds.
  **Agreement is proved** (`Examples.Paxos.agreement : Spec.agreement`, no
  `sorry`, axioms propext/Classical.choice/Quot.sound only, checked at build
  time by `Proofs/Axioms.lean`). `Specs/Paxos.lean` (~50 lines) models a
  cluster whose every transition is `Examples.Paxos.step`; the network is the
  list of every packet ever sent, any of which may be delivered again at any
  time, and any node may time out or be asked to propose. The only
  assumption is that all nodes start as `Node.init i peers` with one shared
  `peers` list (duplicates allowed). `Proofs/Paxos.lean` (~970 lines) uses
  Ivy's inductive invariant: for each proposal `(b', v')` and lower `b`,
  every quorum has a member that promised past `b` without voting `v ≠ v'`
  at `b`. Lesson: `omega` does not see through `abbrev NodeId := Nat`;
  `dsimp only [NodeId]` first. Next: Raft as the coverage stress test.
- **Do-blocks (M3, first cut):** when the `early` LCNF of a declaration fails
  to lower (monad dictionaries over `Type → Type`), `Lower.lowerFn` falls
  back to the LCNF Lean stored after its own inlining and specialisation.
  There `bind`/`pure`/`forIn` are gone and loops are specialisations
  `f._at_.g.spec_N` (stored LCNF only); TS names them `g_fLoop`
  (`Cluster_init_forInLoop`). The stored stage has `implemented_by`
  replacements applied, so it can hit Lean's unsafe fast paths; it is a
  fallback, not the default.
- **Join points jumped to from inside another join point** become local
  functions (`const jp = (…) => …; return jp(…)`); the rest fall through.
- **After M0 (2026-11-27): known gaps in the TS path**, roughly in the order
  they will bite:
  - ~~Self-recursion over a list is O(n²)~~ fixed: `IR.cursorize` turns a
    loop over a list parameter into an index loop and copies a tail only where
    it escapes. Loops whose parameters are captured by a lambda stay
    recursive (a loop would rebind them under the closure). Non-tail
    recursion over lists (`x :: f xs`) still copies; it also needs a stack-safe
    lowering (M3).
  - Nested `Option` (`Option (Option _)`, `Option Unit`) boxes its value in
    TS, Ruby and Python (design.md §3.3, §3.4). Instantiating a user generic
    function, or a type with a field `Option α`, with an `Option` is still
    rejected, so nothing collapses silently. `Unit` is `undefined` in TS.
  - **Type classes (2026-11-27): dictionary passing.** A class is a
    structure and an instance a definition returning one, so both translate
    like any other code: `countEq [BEq α]` takes a `BEq<A>` dictionary,
    derived `BEq` becomes an ordinary function. On concrete builtin types
    Lean's own `simp` already resolves most instances (`max`, `compare`,
    `==` on `Nat`), and `Lower.typedPrims` maps the rest natively
    (`List.sum` on `Nat`, `List.contains` on `String`); the instance `let`s
    feeding them are dropped by a pre-scan, since some (`OfNat Nat n`) have
    no runtime type. Open: classes over type constructors (`Monad m`) need
    higher-kinded types (TS can't express them: handle do-blocks in M3
    instead); `OfNat α n` in generic code; exported generic functions make
    TS callers pass dictionaries (fine, but document it).
  - ~~Library functions are mapped one by one~~ (2026-11-27) library
    definitions without a native mapping are translated like user code, into
    files that mirror their Lean module (`Init/Data/Option/Basic.ts`). Errors
    inside library code point at the user declaration that needed it
    (`in Nat.reprFast, needed by Examples.Lib.label`). Common `List`/`Option`
    functions map to native operations (`Lower.prims`); `@[extern]` functions
    without a primitive are located errors.
  - **Correction to the spike: do not switch off all `@[csimp]`.** In v4.36,
    `&&`, `||` and `!` are `noncomputable` (`Bool.and := Bool.rec …`) and only
    executable through `@[csimp]` replacements. `Lcnf.getDecl?` now removes
    only the replacements of functions leanto maps natively (and never those
    of noncomputable ones). The other replacements stay, so library fallback
    translates the tail-recursive (`…TR`) implementations, which are
    stack-safe.
  - **Accumulators are O(n²) on immutable arrays.** Lean's tail-recursive
    library code builds results with `acc.push x` or `x :: acc` then
    `reverse`; Lean does both in place when the array is unshared. On
    immutable JS arrays each step copies. Native mappings avoid it for the
    common functions (`partition`, `zipWith`, …); translated library code and
    user loops still hit it. Fix with a linearity pass: when a loop variable
    is only ever replaced by `push`/`cons` of itself, copy it once on loop
    entry and mutate it in place (the generated code stays immutable at its
    boundary).
  - `Int` (Euclidean `/`, `%`) and `UInt8`–`UInt64` (wrapping via
    `BigInt.asUintN`, shifts modulo the width) are done (2026-11-27), checked
    against `#eval`. In TS every integer type is `bigint`, so the width is not
    visible in signatures. Partial application is done. Still missing:
    `IntN`, `USize`, structural equality on TS values for the host (§3.4),
    mutual recursion.
  - A union field named `tag` would clash with the discriminant.
  - Param names of equation-compiled defs are `x`, `x2` (LCNF and kernel
    both say `x.N`); recovering pattern variable names would read better.
- Benchmark harness against leanfran (per-call cost, LOC, toolchain-bump
  diff size): set it up once M2 can run `Examples.Billing` end to end.
- Build vs contribute: leanfran's emitters walk the IR after RC insertion, so
  readable output would mean a new frontend there too. For now we build our
  own; revisit if leanfran grows an LCNF-based path.
- **M0 spike: LCNF input (2026-11-27, Lean v4.36.0).** Evidence:
  `bin/dev --dev lake exe leanto dump-lcnf Examples [--stage stored|fresh|early] [Decl…]`
  over `Examples/Billing.lean` and `Examples/Spike.lean`.
  - **Load the environment with extensions.** `importModules … (loadExts := true)`
    after `enableInitializersExecution` (so `main` is `unsafe`). Without it,
    matcher info, instances and `@[csimp]` are missing and every pass silently
    does less (`match_1` stays a call, `instHAdd # 0` stays unresolved).
    Default `level := .private` loads every body, including from `module` files.
  - **Three stages compared** (`Leanto/Lcnf.lean`):
    - `stored`: `getBaseDecl? n` (= `getDeclCore? env baseExt n`). Saved after
      `implemented_by` replacement and `specialize`:
      `subtotal` calls `List.foldl._at_.Examples.Billing.subtotal.spec_0`, and
      `Array.foldl` becomes `Array.foldlMUnsafe.fold.0` over `USize`. Some
      decls have none (`Nat.repr`, `String.toList`: `implemented_by` targets
      are not compiled). **Not usable.**
    - `fresh`: `toDecl n` in `CompilerM.run (phase := .base)`. Matchers are
      already inlined as `cases` (that happens in `toLCNF`), but `+` is still
      `instHAdd # 0` applied, and literals are `instOfNatNat 3 # 0`.
    - `early` (**chosen**): `modifyEnv (CSimp.ext.modifyState · fun _ => {})`,
      then `markRecDecls #[← toDecl n]`, then the passes `pullInstances`,
      `cse (shouldElimFunDecls := false)`, `simp { inlineDefs := false }`,
      `findJoinPoints`, `pullFunDecls`, `reduceJpArity`, each run by
      pattern-matching `{ phase := .base, phaseOut := .base, run, .. } : Pass`
      inside `withPhase .base`. Do not run `init` (it writes to `baseExt`).
      With the default `simp` (`inlineDefs := true`), small user functions are
      inlined (`quad` loses its calls to `double`), so we turn it off; instance
      projections are still resolved (`inlineProjInst?` does not depend on it).
      Without disabling `@[csimp]`, `toLCNF` rewrites `List.length` to
      `List.lengthTR` and `List.mergeSort` to `mergeSortTR₂`.
  - **Samples (`early`, `pp.funBinderTypes`/`letVarTypes`/`explicit`):**
    ```
    def Examples.Billing.subtotal (items : List Examples.Billing.LineItem) : Nat :=
      fun _f.34 (acc : Nat) (i : Examples.Billing.LineItem) : Nat :=
        let _x.35 : Nat := i # 1;
        let _x.36 : Nat := i # 2;
        let _x.37 : Nat := Nat.mul _x.35 _x.36;
        let _x.38 : Nat := Nat.add acc _x.37;
        return _x.38;
      let _x.39 : Nat := 0;
      let _x.40 : Nat := @List.foldl Nat Examples.Billing.LineItem _f.34 _x.39 items;
      return _x.40

    def Examples.Spike.firstOr (α : Type) (xs : List α) (d : α) : α :=
      cases xs : α
      | List.nil =>
        return d
      | List.cons (head.13 : α) (tail.14 : List α) =>
        return head.13
    ```
  - **Types survive well.** Every param, let and `cases` result is typed with
    real Lean types (`List Examples.Billing.LineItem`, `Except String Nat`,
    `Prod Nat (Array Nat)`), type params are explicit params (`(α : Type)`),
    and type args are explicit `.type` args (`@List.foldl Nat LineItem …`).
    What is erased: **proofs and `Prop`** (`(h : lcErased)`, args `◾`; a proof field stays in its ctor slot as `◾`:
    `PosNat.mk _x.6 ◾`),
    **dependent indices** (`Fin n` → `Fin lcAny`, `Decidable p` →
    `Decidable lcErased`, `Subtype p` → `Subtype lcErased`), and `OfNat Nat
    lcAny`. Lambdas' params are typed. Extern decls have params from type
    binders with loose bvars (`Array.push (a : Array #0)`), so use
    `ConstantInfo.type` for them.
    **Kernel types are needed for:** structure field names
    (`getStructureInfo`; LCNF projections are `x # i`), ctor field names and
    types for type decls (`InductiveVal`/`ConstructorVal`; `cases` alts carry
    binder names like `head.13`, and these are field names), the source names
    of params (equation-compiled defs get `x.28`; kernel binders are no better,
    so generate `x1…`), dependent indices like `Fin n`, and
    deciding which `lcErased` fields to drop from type decls.
  - **Representation:**
    - `cases x : T | Ctor (f : τ) … => code | _ => code`: one alt per ctor with
      typed field binders; works the same for enums (`Tier`), unions
      (`Shape.rect w h`), `Bool` (`if` becomes `cases` on `Nat.decLt a b # 0`),
      `Option`, `List`, and single-ctor structures (`cases val : … | Prod.mk fst snd`).
    - Ctors: `let x : Pair α := @Pair.mk α a b` (type params as `.type` args).
      Literals: `let x : Nat := 3`, `"small"` (`LitValue.nat`/`.str`).
      Projections: `let x : Nat := p # 0` (`LetValue.proj` with struct name + index).
    - Join points: `jp _jp.97 (_y.98 : Nat) : Nat := …` and `goto _jp.97 x`
      (`joinPt`); `simp` inlines small ones into the branches (`classify`).
      `⊥` (`Code.unreach`) for impossible branches (`safeHead`).
    - Self tail recursion is a plain call followed by `return` (`sumAcc`); the
      decl is not marked as a loop. Core IR lowering must find it.
    - Type classes are passed as dictionaries: `countEq (inst : BEq α)` uses
      `inst # 0` applied. Concrete instances at call sites appear as values
      (`List.sum Nat instAddNat (Zero.ofOfNat0 Nat (instOfNatNat 0))`).
      `if x == y` with `inlineDefs := false` yields
      `Bool.decEq (x == y) true # 0`, a pattern to simplify when lowering.
    - Do-blocks (`checkAll`) are `Except.bind`/`List.forIn'.loop` calls with
      `Monad`/`MonadExceptOf` dictionaries and `ForInStep`; M3 must recognise them.
  - **Imported decls (`Init`):** bodies are available through both `toDecl`
    and `baseExt` for ordinary defs (`List.foldl`, `List.find?`,
    `Option.map`, `List.reverse`). `@[extern]` decls (`String.length`,
    `Nat.add/sub/mul`, `Nat.decLt`, `String.append`, `Array.push`,
    `String.decEq`) have `value := .extern`, and those are exactly the runtime
    primitives. Nothing came back opaque with `level := .private`. With
    `--stage stored`, `implemented_by` decls have no entry. leanto should map
    library functions (`List.foldl`, `List.map`, `List.length`, …) to native
    ops by name, and translate bodies only for user code and the fallback.
  - Open: `simp {inlineDefs := false}` also keeps `@[inline]` library helpers
    (`Except.bind`, `bne`) as calls. If that gets in the way in M3, add a
    leanto pass that inlines a chosen set of library decls.
- Lists: plain arrays (simple interop, O(n) `x :: xs` matching) vs a persistent
  linked list in the runtime. Current plan: arrays, lower common shapes to
  native ops, revisit if needed.
- `Except` in Ruby/Python: result objects (current plan) vs idiomatic exceptions.
- Type class support beyond the fixed set: dictionary passing vs specialisation.
- How generated code reports Lean source locations in host-language stack traces.
