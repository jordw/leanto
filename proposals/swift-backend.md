# A Swift backend (proposal for 0.8)

Status: research and a throwaway spike, 2026-12-10, against `main` at
9c44fc95a. This is not an implementation: it answers what a Swift target
would cost, what Swift forces us to give up, and what to build first. It
changes no spec, no generated code and no API.

The spike ran the Swift compiler in Docker (`swift:6.2`, and the Debian 12
toolchain tarball in the existing dev base image) and compiled and ran
hand-written Swift in a scratch directory outside the repository
(`/tmp/swiftspike`). Every claim below is either a command and its output
or is marked **guess**. The worked example in §3 was checked against Lean's
own `#eval` of the same definitions.

## Verdict in one page

**Go, staged.** Swift is a viable seventh target and the least expensive
of the remaining "big" languages, because Swift's value semantics are
closer to Lean's than Java's, Go's or TypeScript's are: `Array`,
`Dictionary` and `String` are copy-on-write value types, so the Own/InPlace
pass and the Baker's-trick map versions that Java, Go and TypeScript need
do not apply (as with Rust). The runtime's bignum work is bounded by an
MIT-licensed package, and the compiler's arithmetic traps are all reachable
and testable.

The costs are real:

- **Strings are the one dangerous divergence.** Swift `String` is
  grapheme-cluster based and compares by Unicode canonical equivalence;
  Lean strings are UTF-8 bytes and positions are byte offsets. `"e\u{301}"
  == "\u{e9}"` is `true` in Swift and `false` in Lean. A Swift backend must
  not use `String` for Lean `String`; the plan is a small
  `LStr` value type over UTF-8 bytes.
- **Recursive structures cannot be structs.** Swift refuses
  `struct Node { var next: Node? }`; recursive inductives need `indirect`,
  recursive structures need a boxed reference (`Indirect<T>` or a
  `final class` with `let` fields).
- **No bignum in the standard library**, and SwiftPM resolves packages only
  from a repository root: a subdirectory package is impossible (verified).
  The runtime's `Nat`/`LInt` therefore either vendor an MIT BigInt or use a
  root `Package.swift` whose target points into `runtime/swift/`.
- **~7,000–9,000 new lines** (backend + runtime + tests + plumbing) and a
  **+3.2 GB dev image** (4.58 GB → about 7.8 GB, **guess** from the
  measured 3.2 GB install).

The smallest first milestone is one fixture through backend and runtime,
replayed against Lean's vectors (§5). That is roughly 2,500–3,000 lines and
proves every risky piece except the JSON codecs.

---

## 1. Toolchain

### What I tried

`swift` is not on this machine:

```
$ which swift; swift --version
/bin/bash: line 1: swift: command not found
$ uname -m
aarch64
```

Docker is available, so the spike used containers:

```
$ docker pull swift:6.2          # 5.06 GB as docker accounts for it (3.6 GB rootfs)
$ docker run --rm swift:6.2 swift --version
Swift version 6.2.4 (swift-6.2.4-RELEASE)
Target: aarch64-unknown-linux-gnu
$ docker run --rm swift:6.2 cat /etc/os-release | head -2
PRETTY_NAME="Ubuntu 24.04.5 LTS"
NAME="Ubuntu"
$ docker manifest inspect swift:6.2 | ... platforms
['amd64/linux', 'arm64/linux']
```

So the official image covers Linux x86_64 and aarch64. But it is **Ubuntu
24.04, and its compiler needs glibc 2.38**; the dev image is Debian
bookworm (glibc 2.36):

```
$ docker run --rm swift:6.2 objdump -T /usr/bin/swift-frontend | grep -o 'GLIBC_[0-9.]*' | sort -Vu | tail -3
GLIBC_2.34
GLIBC_2.36
GLIBC_2.38
$ docker run --rm ruby:3.4.7-slim-bookworm ldd --version | head -1
ldd (Debian GLIBC 2.36-9+deb12u13) 2.36
```

Copying the Ubuntu toolchain into `docker/Dockerfile` therefore cannot
work. The alternative is swift.org's **Debian 12** build:

```
$ curl -sI https://download.swift.org/swift-6.2.4-release/debian12/swift-6.2.4-RELEASE/swift-6.2.4-RELEASE-debian12.tar.gz
HTTP/1.1 200 OK
Content-Length: 1008306241                    # x86_64
$ curl -sI .../debian12-aarch64/.../swift-6.2.4-RELEASE-debian12-aarch64.tar.gz
HTTP/1.1 200 OK
Content-Length: 993919606                     # aarch64
```

The aarch64 tarball was downloaded (962 MiB, 3.2 GB extracted) and run
inside the existing `ruby:3.4.7-slim-bookworm` base, i.e. the actual dev
image's base. It needs `libncurses6 libcurl4 libxml2 libedit2 libsqlite3-0`
and, to link, `binutils libc6-dev gcc git`; the dev image already has
`gcc` and `libc6-dev` (docker/Dockerfile:35) and `git`, so the added apt
packages are small. It compiled the worked example end to end:

```
$ PATH=/opt/swift/bin:$PATH swift --version
Swift version 6.2.4 (swift-6.2.4-RELEASE)
Target: aarch64-unknown-linux-gnu
$ time swift build -c release        # cold, includes fetching/building BigInt
Build complete! (15.40s)
real 0m16.212s
$ ./.build/release/mv
n=2 rooms=[(0, [5, 7]), ...] sum=2
...
```

The toolchain ships `swift-format`, `swift-test` and XCTest's runtime:
`ls /opt/swift/bin | grep -E 'swift-format|swift-test'` prints both.

### Versions and platforms CI would need

| Where | What | Why |
|---|---|---|
| Linux aarch64 (this machine) | Debian 12 tarball 6.2.4, `usr/` extracted to `/opt/swift` | verified to run in the dev base |
| Linux x86_64 (CI runners) | the same tarball, `x86_64` flavour | exists (HTTP 200, 1.01 GB); **not run here** (no x86 host) |
| macOS | the Swift in Xcode (6.2 needs a recent Xcode; **guess** that the current GitHub `macos-15` image has it — verify on a runner) | the repo has no macOS test job today; release.yml only builds the darwin binary |

`Package.swift` would be `// swift-tools-version: 6.0`, which selects the
Swift 6 language mode; the compiler stays at 6.2.4. A single minor (6.2.x)
is the support target, matching "one Lean version per release": generated
code uses no 6.3 feature, and the CI pins the container tag or the tarball
version.

### Cost to `bin/dev`, `bin/test` and CI

- **Image**: the Debian tarball is 0.99–1.01 GB compressed and 3.2 GB
  installed. The dev image goes from 4.58 GB to about 7.8 GB (**guess**:
  plus the small apt libraries). It is one checksummed layer, in the style
  of the JDK block (docker/Dockerfile:63–78):
  `curl -sSfL -o /tmp/swift.tar.gz ... && echo "$sum ..." | sha256sum -c -`
  then `tar -xzf ... -C /opt/swift --strip-components=1`, plus
  `ENV PATH=/opt/swift/bin:$PATH` and a `LD_LIBRARY_PATH` (or an
  `ld.so.conf.d` entry: the `.build` binaries need `libswiftCore.so`).
- **Local first run**: one ~1 GB download (20 s here), then Swift compiles
  a 170-line package cold in 15.4 s and warm in ~1–2 s. A generated test
  tree of a few thousand lines should be 10–40 s per build (**guess**;
  measure with `-driver-time-compilation` when the tree exists).
- **Per-push CI (`test.yml`) does not change.** The Swift lane needs a
  toolchain and a build, so it belongs in `slow.yml` with the other
  language lanes (nightly, and by hand). `test.yml` stays ~one minute.
- **Alternative, not recommended**: use the `swift:6.2` image as a second
  lane container, the way `runtimes` is a second container
  (`bin/test:19–23`). That adds no dev-image bytes but pulls the 5.06 GB
  image on every machine and puts the lane in a different distro from every other
  lane; the Debian tarball in the existing base keeps one container for
  all languages.

**Recommendation**: install the Debian 12 tarball in `docker/Dockerfile`
(version and sha256 pinned, both architectures), add lane `swift` to
`tests/lanes/` and to `slow.yml`. Do not add it to `test.yml`.

---

## 2. Semantics, each checked by a program that was run

Programs are in `/tmp/swiftspike` (outside the repository), run with
`docker run --rm -v /tmp/swiftspike:/spike swift:6.2 swift /spike/<f>.swift`
or `swiftc -O`. Outputs below are verbatim, trimmed where marked.

### (a) Nat and Int: there is no bignum in the standard library

```
$ echo 'import BigInt; print(BigInt(1))' > /tmp/b.swift; swift /tmp/b.swift
/tmp/b.swift:1:8: error: no such module 'BigInt'
```

The options, checked against GitHub (2026-12-10):

| Option | Licence | State | Verdict |
|---|---|---|---|
| `attaswift/BigInt` 6.0.1 | MIT (GitHub API `license.spdx_id`) | 820 stars, pushed 2026-10-25 | usable; adds a SwiftPM dependency |
| `apple/swift-numerics` | Apache-2.0 | `Sources/` has `ComplexModule IntegerUtilities Numerics RealModule …`; **no BigInt module** | not an option |
| own limb array | ours | — | 500–800 lines, plus tests against Lean's edges; no dependency, no licence notice; slower to get right |

Speed against Java's `BigInteger` (same algorithm; `-c release` for Swift;
Java 25 in the dev image; 2-core aarch64):

| Workload | Swift + attaswift | Java `BigInteger` |
|---|---|---|
| 200 factorials of 300–350, sum (739 digits) | 0.033 s | 0.037–0.047 s |
| 300,000 × (`x *= k; x += 7`, trim to 4096 bits) | 0.215 s | 0.234–0.311 s |

So the package is at least as fast on this Nat-heavy shape; there is no
reason to expect the Go/Rust fast-path-plus-big representation to be
needed for speed, only for memory (a `Nat` field is then one word, not a
pointer to a BigInt).

**SwiftPM offline story.** Resolving a package needs the network; a fresh
checkout with no `.build` cannot build offline:

```
$ docker run --rm --network none -v /tmp/fresh2:/pkg -w /pkg swift:6.2 swift build -c release
Fetching https://github.com/attaswift/BigInt.git
error: Git command '.../repositories/BigInt-...' failed: ...
```

With a populated `.build` (checkouts + `Package.resolved`), the same
no-network build succeeds (`Build complete! (0.67s)`). So the runtime must
either (a) vendor the BigInt sources in `runtime/swift/` with the MIT
notice (simplest; `include_str`-style copying as the Java backend embeds
`Rt.java`), or (b) have the dev image run `swift package resolve` for a
pinned `Package.resolved` at build time and the lane reuse that cache. (a)
is more in the spirit of `runtime/*` (one directory, no fetch) and keeps
the `runtimes` lane's no-network rule; (b) is less code to maintain.
**Recommendation: vendor**; the licence is MIT-compatible.

### (b) UInt8…UInt64, Int64: wrap and trap

```swift
var u8: UInt8 = 250
print(u8 &+ 10)                         // 4
print(UInt64.max &+ 1)                  // 0
print(Int64.min &- 1)                   // 9223372036854775807
print(Int64.min &* -1)                  // -9223372036854775808
print(-7 / 2, -7 % 2, 7 / -2, 7 % -2)   // -3 -1 -3 1
print(-7 >> 1)                          // -4 (arithmetic)
```

- `&+ &- &*` wrap; `+ - *` trap. Generated code uses the wrapping forms
  plus explicit checks exactly where Lean truncates (the IR already
  carries `uintN_*`/`sintN_*` primitives, so this is a printer table, not
  a decision in the backend).
- **There is no `&/` or `&%`**:

  ```
  error: cannot find operator '&/' in scope
  error: cannot find operator '&%' in scope
  ```

  `/` truncates toward zero for negatives, which is Lean's
  `BitVec.sdiv`/`srem` for `IntN` (matches Java's `sintDiv`); but it
  **traps** on division by zero and on `IntN.min / -1`. Lean says
  `div 0 = 0`, `mod 0 = x`, `min / -1 = min`. The runtime must branch on
  these two cases before calling `/`. This is one small helper per width,
  tested by `Fixtures/IntN` and `Fixtures/Replay/Semantics.lean`.
- **Shifts**: Swift's `<<`/`>>` saturate (`1 << 9` on `UInt8` is `0`,
  `Int64(1) << 64` is `0`), while `&<<`/`&>>` mask the amount
  (`UInt8(1) &<< 9 == 2`, `Int64(1) &<< 64 == 1`). Lean masks the shift
  amount modulo the width (design §3.4, Go's `% N`), so the backend must
  print `&<<`/`&>>` with an explicit `% width`, or the runtime helpers do.
- Conversions are explicit and total: `UInt8(truncatingIfNeeded:)`,
  `UInt8(bitPattern:)`, `UInt64(bitPattern:)`, `Int64(bitPattern:)`.
  `Float.toIntN` is **not** free: `Int64(Double.nan)` traps

  ```
  Fatal error: Double value cannot be converted to Int64 because it is either infinite or NaN
  ```

  so Lean's `toIntN` (truncate toward zero, NaN → 0, clamp to ±2^(N-1))
  is a runtime function.

### (c) Float: bits, NaN, and `Float.toString`

- `Double.bitPattern` is exact and round-trips NaN payloads:

  ```
  of_bits 7ff8000000000123           = 7ff8000000000123
  nan payload survives               = true
  signaling nan payload 7ff0000000000001 = 7ff0000000000001
  negzero bits                       = 8000000000000000
  ```

  `Double(bitPattern:)` is the way to build one. `Double(nan:signaling:)`
  **traps** for a payload it cannot encode
  (`Fatal error: NaN payload is not encodable`); avoid it.
- Lean's `Float.toString` is C's `%f`: six decimals of the exact binary
  value, rounding half to even, and `NaN`, `inf`, `-inf`, `-0.000000`
  (design §3.5; runtime/java/leanto/rt/Rt.java:1749). Foundation's
  `String(format: "%.6f", x)` matched a bit-exact reimplementation of
  Lean's algorithm on **1,708 doubles, 0 mismatches** (1,500 random finite,
  the special values, 199 near-ties):

  ```
  compared 1708 doubles, mismatches: 0
  ```

  It prints `nan` (lowercase) instead of `NaN`, so the runtime special-cases
  NaN; `inf`/`-inf`/`-0.000000` already match. It is locale-sensitive in
  principle (`String(format:)` uses the current locale; the test with a
  `de_DE` locale could not load the locale in the image, so the comma
  decimal case is **unverified**). The alternative is the Java/Go/Rust
  exact-integer algorithm, which is ~40 lines on a bignum; since a bignum
  is in the runtime anyway for `Nat`, either is fine. **Recommendation**:
  use the exact algorithm (no locale, no Foundation dependency in the
  canonical path); `String(format:)` is a shortcut only for throwing the
  spike together.

### (d) Strings: Swift `String` is not Lean's `String`

```
pre  = "e\u{301}" (e + combining acute)     utf8 = 3 bytes, 2 scalars, 1 grapheme
comp = "\u{e9}"   (precomposed)             utf8 = 2 bytes, 1 scalar,  1 grapheme
pre.count                         = 1        # grapheme clusters
pre.utf8.count                    = 3
pre.unicodeScalars.count          = 2        # Lean's String.length
pre == comp                       = true     # canonical equivalence
Array(pre.utf8) == Array(comp.utf8) = false  # Lean's byte equality
```

Consequences, all of which the backend/runtime must handle:

- `String.length` (Lean: code points) is `s.unicodeScalars.count`, never
  `s.count` (graphemes) and never `s.utf16.count`.
- String equality, ordering, hashing and `String.length` must be on UTF-8
  bytes. `==` and `<` on Swift `String` are wrong for Lean (`"é"` vs
  `"e\u{301}"`, and any NFC/NFD pair). A wrapper is needed.
- Lean positions are byte offsets, including positions in the middle of a
  character. `String.UTF8View` indices behave as byte offsets and are
  O(1) here: 20,000 random byte offsets in a 1.4 MB string took 0.3 ms
  (`v.index(v.startIndex, offsetBy: o)`), the same as an `[UInt8]` array
  (0.1 ms); `Array(s.utf8)` is a 0.6 ms copy. `utf8.count` is O(1)
  (100 calls: 0.0 s), `unicodeScalars.count` is O(n) (3 ms per 1.4 MB
  call), `s.count` (graphemes) is O(n) and much slower (22 ms). So:
  - keep the Lean value as UTF-8 bytes (`ContiguousArray<UInt8>`), or as
    `String` plus a one-entry UTF-8 cache like the TypeScript/Java/Python
    runtimes (design §3.4);
  - never pass a Swift `String` where the IR means a Lean `String`.
- Swift cannot hold invalid UTF-8 or a lone surrogate:
  `Unicode.Scalar(0xD800)` is `nil`; `String(decoding: [0x61,0xFF,0x62],
  as: UTF8.self)` becomes `a\u{FFFD}b`. Lean's `Char` is a Unicode scalar
  (design §3.4), so this matches the value model; the JSON decoder must
  reject a lone surrogate escape **before** making a string (the other
  runtimes do the same), rather than let it decode lossily.

**Recommendation**: a runtime value type

```swift
public struct LStr: Hashable, Comparable, Sendable, ExpressibleByStringLiteral, CustomStringConvertible {
  public var utf8: ContiguousArray<UInt8>   // the Lean value, byte for byte
  // == and < compare `utf8`; hash(into:) hashes `utf8`; description decodes
}
```

with `ExpressibleByStringLiteral` so generated code still reads
`let name: LStr = "cart"`. `Comparable`/`Hashable` are then byte-based and
`Dictionary<LStr, V>` is safe. The cost is host-boundary conversion:
host code sees `LStr`, not `String` (see §4, "what Swift forces us to
refuse").

### (e) Dictionary/Set order and hashing

Swift hashes with a per-process random seed; iteration order is not
insertion order and changes on every run. The same program, three runs:

```
["h", "g", "b", "e", "a", "c", "d", "f"]
["d", "f", "b", "a", "h", "c", "e", "g"]
["c", "h", "e", "b", "d", "a", "f", "g"]
```

This does not conflict with Lean's contract as the other runtimes
implement it: `Std.HashMap`/`HashSet` iteration (`toList`, `fold`, `keys`,
`forIn`) is already **rejected** (design §3.4), and the canonical JSON of a
map sorts its entries by the JSON text of the key (design §3.5), so no
generated output depends on map order. The rules for the Swift runtime:

- `Map`/`Set` may be a `struct` over `[K: V]`; iteration order is never
  observable in generated code.
- The JSON codec must sort by key text (already required; no change).
- `Std.TreeMap`/`TreeSet` need the runtime AVL tree (`TreeMap.swift`,
  ~300 lines like Java's), because their order *is* observable. Store the
  key kind (the IR already passes `"nat"`, `"int"`, `"string"`, … to
  `tmap_empty`) and switch on it, rather than storing a closure: no
  `Sendable`/`Hashable` trouble, and a faster compare.
- Hashing of user types: Swift synthesises `Hashable` for structs/enums
  whose fields are `Hashable`. `Nat`, `LInt`, `LStr`, `Pair`, `[T]` and
  `Map` must be `Hashable` for this to work. Lean has **no** `Hashable`
  instance for `HashMap` (checked: `#check @HashMap.instHashable` is
  unknown), so a map field never blocks a map key; Swift's `Dictionary`
  not being `Hashable` is therefore not a divergence.

### (f) Deep recursion and stack size

```
$ ulimit -s
8192                                        # 8 MB, the main thread
sumTo(10000) = 50005000                     # ok
sumTo(200000) = 20000100000                 # ok
sumTo(400000) -> stack overflow             # crash
$ # on a Thread with stackSize = 1 << 30:
thread stackSize = 1073741824
sumTo(4000000) = 8000002000000              # fine
```

A non-tail `n + sumTo(n-1)` frame is about 40 bytes at `-O`. The IR's
`Unrecurse` turns self-recursion into loops and `Machine` moves tree and
mutual recursion to heap stacks, entering only below depth 200 (design
§3.4), so ordinary generated code stays shallow. But the Java runtime
still runs generated code on a 1 GB-stack thread (`Rt.BIG_STACK`), because
host code may call deep lambdas. Swift should do the same: exported
`@[leanto]` entry points run their body on a `Thread` with
`stackSize = 1 << 30` (verified above), or the lane's tests are shallow
enough. Cost: one helper and a `DispatchSemaphore` (or a dedicated queue).
Do not rely on the 8 MB default.

### (g) Value semantics / copy-on-write versus the Own/InPlace pass

```
var a = [1,2,3]; var b = a; b.append(4)     # a = [1,2,3], b = [1,2,3,4]
struct P { var xs: [Int] }
var p1 = P(xs: [1]); var p2 = p1; p2.xs.append(2)   # p1.xs = [1], p2.xs = [1,2]
```

Swift arrays, dictionaries, strings and user structs are value types with
COW. That matches Lean's reference-counted values (design §3.4, "Map
updates", "Array updates in place"): a copy is O(1) until one side
mutates, then O(n) — exactly Lean's RC>1 behaviour. So:

- **No `PMap`/Baker's trick, no ownership pass** for Swift, as for Rust.
  The IR's `*_owned` primitives can be printed as the ordinary operation
  on a `var` local (Swift's COW decides), and `array_own`/`array_freeze`
  become the identity or a copy-on-write local `var`.
- `list_cons` on `[T]` is O(n); the list-in-reverse builder
  (`list_rev_own`/`list_unrev`) that the other array-based runtimes use
  applies here unchanged.
- `strbuf_*` can be plain `String` (Swift appends in place when unique),
  as in TypeScript and Rust.
- A structure that host code holds is a value: the generated public
  functions take and return structs, so "host values are never updated
  behind the host's back" is automatic (no `hostIn` copying of lists or
  maps, unlike Java's `Rt.inList`). The boundary still checks refinements
  (`Nat` non-negative, `UInt8` range, `Fin n`, `Vector` length, `Char`
  scalar), which the IR's `hostIn` table already describes.

This is the biggest saving over Java: the Java runtime is 1,985 lines of
`Rt.java` plus 193 of `PMap`; a Swift `Rt.swift` should be ~1,000–1,200
lines. **Guess**: 15–25% less runtime code than Java.

### (h) Codable versus a hand-written JSON codec

Lean has one canonical encoding (design §3.5): declaration-order keys, no
whitespace, Nat/Int/UIntN as decimal **strings**, Float as a `"0x…"` hex
bit string, duplicate keys rejected everywhere with Lean's message, paths
in errors. Foundation's `Codable` machinery fails several of these, and
the failures are not tunable:

```
struct P: Codable { let zeta: Int; let alpha: String; let mid: [Int] }
for _ in 0..<3 { print(String(data: try! JSONEncoder().encode(p), encoding: .utf8)!) }
{"alpha":"é😀\/\"\n","mid":[1,2],"zeta":1}
{"alpha":"é😀\/\"\n","zeta":1,"mid":[1,2]}
{"alpha":"é😀\/\"\n","mid":[1,2],"zeta":1}      # key order varies per call, in one process
```

- Key order is a hash order, not declaration order. `.sortedKeys` sorts
  alphabetically (`alpha, mid, zeta`), still not Lean's declaration order.
- `/` is escaped as `\/`; Lean does not escape `/`.
- A `Double` of `1.0` is encoded as `1`; Lean's Float is a hex string
  anyway, so the codec must not go through `Double`'s JSON number.
- `JSONEncoder` throws on `NaN`/`Infinity` (Lean encodes their bits).
- `JSONDecoder` rejects duplicate keys and lone surrogates (good), but the
  error is a `DecodingError` with a `codingPath`, and its text is not
  Lean's `$: duplicate key "k" in an object`; the tests compare messages
  word for word (design §3.5, "Errors are the TypeScript decoders' word
  for word").
- `JSONSerialization` accepts top-level fragments with
  `.fragmentsAllowed`; strictness is per-call, not per-type.

**Recommendation**: a hand-written `JsonValue` parser and writer plus the
`Codec` protocol, as Go (1,780 lines including codecs), Java
(`JsonValue` 369 + `Codecs` 1,189) and Rust do. Foundation's `Codable` may
be offered to hosts as an *extra* (for their own payloads), never for the
canonical format. Budget: parser + writer + path/error ~500–700 lines;
built-in codecs (Nat, Int, UIntN, Float bits, LStr, lists, maps, tree
maps, options, results, pairs, user types, refinement checks) ~800–1,000
lines, mirroring Java's `Codecs.java`.

### (i) Swift 6 strict concurrency and `Sendable`

A mutable global is an error in Swift 6 language mode:

```
error: var 'plainGlobal' is not concurrency-safe because it is nonisolated
       global shared mutable state [#MutableGlobalVariable]
```

`nonisolated(unsafe) public static var cache: [String: Int]` and
`@unchecked Sendable` on a `final class` compile, and
`swift build -Xswiftc -strict-concurrency=complete` is clean with those
annotations. Generated value types (`struct`/`enum` of `Sendable` fields)
get `Sendable` automatically. Two practical rules:

- The runtime's caches (the UTF-8 cache, if any, a memoised codec) need
  `nonisolated(unsafe)` plus a lock, or `@unchecked Sendable` with
  documented immutability. Do not leave a bare `var` at file scope.
- **Top-level code in an executable is `@MainActor`.** A generated module
  emitted into `main.swift` becomes MainActor-isolated, and tests or host
  async code cannot call it without `@MainActor`:

  ```
  mv.initState:1:23: note: let declared here
  1 | @MainActor public let initState: mv.State
  error: fatalError
  ```

  Moving the generated code into a library target fixed it: `swift test`
  with a Swift Testing `@Test` passed, and the executable imported the
  library:

  ```
  ✔ Test bookAdds() passed after 0.003 seconds.
  ✔ Test run with 1 test in 0 suites passed after 0.004 seconds.
  --- run ---
  n=1 rooms=[(0, [5])] sum=1
  ```

  So the lane must generate a **library target** (one per Lean module or
  one module for all) and a thin executable/test target on top; no
  generated code at top level of an executable.

`swift test` in 6.2 defaults to Swift Testing (`swift-testing` is in the
toolchain); XCTest is available too. The lane can use either; Swift
Testing's `#expect` reads closer to Minitest/pytest.

### Semantics summary

| Lean behaviour | Swift | Status |
|---|---|---|
| `Nat`/`Int` arbitrary precision | no stdlib bignum; attaswift/BigInt (MIT) at Java speed | needs dependency or vendoring |
| `UIntN` wraps | `&+ &- &*`; `+` traps | printer table |
| `IntN` `/`, `%` are `sdiv`/`srem` | `/`, `%` truncate the same way; **trap** on 0 and `min/-1` | runtime branch |
| shifts mask the amount | `&<<`/`&>>` mask; `<<`/`>>` saturate | use `&` forms + `%` |
| `Float` is binary64, one NaN | `Double`, `bitPattern` exact; `Double(nan:)` traps | fine |
| `Float.toString` = `%f` 6dp exact | `String(format:"%.6f")` matched 1,708 doubles; `nan` lowercase | special-case NaN; or exact algorithm |
| string = UTF-8 bytes, positions bytes | `String` is graphemes + canonical equivalence; UTF8View O(1) offsets | **wrapper required** |
| `HashMap` order not reproduced | Dictionary order random per process | already refused; codecs sort |
| recursion depth | 8 MB stack; 1 GB thread runs 4M frames | big-stack entry thread |
| values are COW | structs/arrays/dicts are COW | Own/InPlace not needed |
| canonical JSON | Codable key order random, escapes `/`, Float as number | hand-written codec |
| Swift 6 concurrency | mutable globals error; top-level is MainActor | library target + annotations |

---

## 3. Mapping to Swift

### Names

Swift has no namespaces inside a module, and several Lean names are taken:
`Int`, `Float`, `String`, `Unit`, `Result`, `Error`, `Set`, `Array`, `Option`
(as a type name). The runtime therefore uses:

| Lean | Swift (generated/runtime) | Note |
|---|---|---|
| `Nat` | `Nat` | a struct in the runtime |
| `Int` | `LInt` | `Int` is Swift's |
| `UInt8`…`UInt64`, `Int8`…`Int64` | the same names | native fixed-width types |
| `Float` | `Double` | Swift's `Float` is binary32 |
| `String` | `LStr` | UTF-8 bytes, §2d |
| `Char` | `Unicode.Scalar` | one code point, validates surrogates |
| `Unit` | `LUnit` | `Void`/`()` is not `Hashable` |
| `Prod α β` | `Pair<A, B>` | tuples are not `Hashable`/`Equatable` (verified: `type '(Int, Int)' does not conform to 'Hashable'`) |
| `Except ε α` | `LResult<E, A>` (`.ok`/`.error`) | Swift's `Result` needs `Failure: Error` |
| `Option α` | `A?` | nests without boxing; add `"swift"` to `eraseOptionBoxes`'s list (Leanto/Cli.lean:239) |
| `List`/`Array` | `[T]` | COW; list builder tricks from §3.4 |
| `Std.HashMap`/`HashSet` | `Map<K, V>` struct over `[K: V]` / `Set<K>` | no versions needed |
| `Std.TreeMap`/`TreeSet` | `TreeMap<K, V>` (AVL, key-kind switch) | like Java's `TreeMap.java` |
| `Char` operations | `Unicode.Scalar.value`, `Unicode.Scalar(n)` | `Char.ofNat` invalid → `"\0"` |
| functions | `@Sendable (A, B) -> R` | no `Fn3`…`Fn6` interfaces needed |

One file per Lean module can be a Swift file with an `enum
<Module>_<Name>` namespace, or a library target with free functions
prefixed by the module (`MapValues_book`). Swift has no nested-type
limitation, so `public enum MapValues { public static func book… }` is
valid and reads like Java's class. **Recommendation**: one module per
Lean module, `public enum` namespace, matching `declIdent`/`typeIdents`
from `Leanto/Backend/Common.lean`.

### Mapping table

| Lean / Core IR | Swift | Notes |
|---|---|---|
| `structure` with fields | `public struct Name: Hashable, Sendable { public let f: T }` + a public memberwise init | immutable fields (`let`); `var` only for in-place locals. Swift's synthesized memberwise init is `internal`, so the backend must emit a `public init` (like Java's `compactCtor`). |
| enum-like inductive (no payloads) | `public enum Kind: String, Sendable { case short = "short", long = "long" }` | raw value is Lean's constructor name (JSON tag), so `on'`/`«end»` need `= "…"` and backticks for keywords. |
| inductive with payloads | `public enum Ev: Hashable, Sendable { case book(k: Nat, x: Nat); case copyTo(k: Nat, j: Nat, x: Nat) }` | `switch` is exhaustive (a `default` is unnecessary, and the compiler proves it). |
| recursive inductive | `public indirect enum Tree: Sendable { case leaf(Nat); case node(Tree, Tree) }` | `indirect` is required. |
| recursive structure (`structure Node where next : Option Node`) | a `final class` with `let` fields, or `Indirect<T>` box for the recursive field | **cannot** be a struct: `value type 'Node' cannot have a stored property that recursively contains it`. Classes are safe only because Lean values are immutable; document that host code must not mutate. |
| `Option α` | `A?` | no `_boxed` copies; add Swift to `eraseOptionBoxes`. |
| `Prod` | `public struct Pair<A, B>: Hashable, Sendable { public let fst: A; public let snd: B }` | not a tuple. |
| `Except` | `public enum LResult<E, A>: Sendable { case ok(A); case error(E) }` | codec: `{"ok":…}`/`{"error":…}`. |
| closures | `@Sendable (A1, …, An) -> R` | arity is structural; no `Fn7` interfaces. |
| `Std.HashMap` | `public struct Map<K: Hashable, V>` over `[K: V]`; `subscript`, `insert` returning `Self` | COW; `insert` on a `var` local is in place. |
| `Std.TreeMap` | `public struct TreeMap<K, V>` (AVL, stored `KeyKind`) | order is observable, so this one is in the runtime. |
| `Fin n` | `Nat` + `Nat.inFin(v, n, what)` at the host boundary | proof erased; decoder checks `v < n`. |
| `Vector α n` | `[α]` + `Vector.check(xs, n, …)` | proof erased; decoder checks length. |
| `{x // p x}` | the base type + the generated `check` at the boundary | same as Java's `hostIn`. |
| validators (`T.<field>_ok`) | `static func check(_ v: T) -> Bool` on the type (or a throwing init) | used by the decoder and by `hostIn`; the proposition is already decided by the lowering. |
| `Std.HashMap`/`HashSet` keys | `Hashable` synthesis; `Map` is not `Hashable` (matches Lean, which has no `HashMap` `Hashable`) | |
| workflows | `public struct Workflow<I, S, R, P, A>` + `enum Step<S, P, A>` + a recorder | generated `WorkflowRecorder` like Java's 91-line class. |

### Worked example: `Fixtures/MapValues` (inductive with payloads, a map, a Nat computation)

The fixture's `book`/`copyTo`/`step` with `Room`, `State` and `Ev`
(Fixtures/MapValues.lean:26–75), hand-written as the backend should print
it. The full program, the runtime excerpt and its output are in the
spike; this is the generated part:

```swift
public struct Room: Hashable, Sendable {
  public let cap: Nat
  public let log: [Nat]
  public init(cap: Nat, log: [Nat]) { self.cap = cap; self.log = log }
}

public struct State: Sendable {
  public let rooms: Map<Nat, Room>
  public let n: Nat
  public init(rooms: Map<Nat, Room>, n: Nat) { self.rooms = rooms; self.n = n }
}

public enum Ev: Hashable, Sendable {
  case book(k: Nat, x: Nat)
  case copyTo(k: Nat, j: Nat, x: Nat)
  case twin(k: Nat, j: Nat)
}

public func book(_ s: State, _ k: Nat, _ x: Nat) -> State {
  switch s.rooms[k] {
  case .none:
    return State(rooms: s.rooms.insert(k, Room(cap: 1, log: [x])), n: s.n + 1)
  case .some(let r):
    return State(rooms: s.rooms.insert(k, Room(cap: r.cap, log: arrayPush(r.log, x))), n: s.n + 1)
  }
}

public func copyTo(_ s: State, _ k: Nat, _ j: Nat, _ x: Nat) -> State {
  switch s.rooms[k] {
  case .none: return s
  case .some(let r):
    return State(rooms: s.rooms.insert(j, Room(cap: r.cap, log: arrayPush(r.log, x))), n: s.n)
  }
}

public func mkEv(_ tag: Nat, _ k: Nat, _ j: Nat, _ x: Nat) -> Ev {
  switch tag.value {                       // `nat_*` compare; small fast path
  case 0: return .book(k: k, x: x)
  case 1: return .copyTo(k: k, j: j, x: x)
  default: return .twin(k: k, j: j)
  }
}

public func step(_ s: State, _ e: Ev) -> State {
  switch e {
  case .book(let k, let x): return book(s, k, x)
  case .copyTo(let k, let j, let x): return copyTo(s, k, j, x)
  case .twin(let k, let j):
    let r = Room(cap: 2, log: [k, j])
    return State(rooms: s.rooms.insert(k, r).insert(j, r), n: s.n)
  }
}

public func dump(_ s: State) -> [(Nat, [Nat])] {
  (0..<5).compactMap { k in s.rooms[Nat(UInt64(k))].map { (Nat(UInt64(k)), $0.log) } }
}

public let initState = State(rooms: Map(), n: 0)
```

The runtime pieces it needs (also written and compiled in the spike):

```swift
public struct Nat: CustomStringConvertible, Hashable, Comparable, Sendable,
                   ExpressibleByIntegerLiteral {
  private var small: UInt64
  private var big: BigInt?                 // nil when it fits in `small`
  public init(_ v: UInt64) { small = v; big = nil }
  public init(integerLiteral v: Int64) { self.init(UInt64(v)) }
  public init(_ digits: String) { small = 0; big = BigInt(digits)! }
  public static func + (a: Self, b: Self) -> Self {
    let (s, o) = a.small.addingReportingOverflow(b.small)
    if a.big == nil && b.big == nil && !o { return Self(s) }
    return Self(big: a.value + b.value)
  }
  private init(big b: BigInt) { small = 0; big = b }
  public var value: BigInt { big ?? BigInt(small) }
  public static func < (a: Self, b: Self) -> Bool { a.value < b.value }
  public var description: String { value.description }
}

public struct Map<K: Hashable, V> {
  var d: [K: V]
  public init() { d = [:] }
  public subscript(k: K) -> V? { d[k] }
  public func insert(_ k: K, _ v: V) -> Map { var m = self; m.d[k] = v; return m }
}

public func arrayPush<A>(_ xs: [A], _ x: A) -> [A] { var ys = xs; ys.append(x); return ys }
```

It compiles and runs. The Lean side is the same definitions (a scratch
copy of Fixtures/MapValues.lean without `@[leanto]`, because the fixture
imports Leanto), evaluated with the repo's own toolchain:

```
$ LEANTO_DEV_MOUNT=/tmp/swiftspike bin/dev lean --run /tmp/swiftspike/mv/MV.lean
n=2 rooms=[(0, [5, 7]), (1, [5, 7, 9]), (2, [2, 3]), (3, [2, 3])] sum=2
n=3 rooms=[(0, [5, 7]), (1, [5, 7, 9]), (2, [2, 3, 8]), (3, [2, 3]), (4, [2, 3, 1])] sum=1000000000000000000000000000003
[(0, [5, 7]), (1, [5, 7, 9]), (2, [2, 3, 8]), (3, [2, 3]), (4, [2, 3, 1])]
$ docker run --rm -v /tmp/swiftspike/mv/swift:/pkg -w /pkg swift:6.2 swift run -c release
Build complete! (2.13s)
n=2 rooms=[(0, [5, 7]), (1, [5, 7, 9]), (2, [2, 3]), (3, [2, 3])] sum=2
n=3 rooms=[(0, [5, 7]), (1, [5, 7, 9]), (2, [2, 3, 8]), (3, [2, 3]), (4, [2, 3, 1])] sum=1000000000000000000000000000003
[(0, [5, 7]), (1, [5, 7, 9]), (2, [2, 3, 8]), (3, [2, 3]), (4, [2, 3, 1])]
```

The three data lines are identical (the only diff is Swift's build banner
and a trailing blank line that Lean's `IO.println` of the final `run`
adds). This checks the enum with payloads, the map update and the 30-digit
`Nat` arithmetic against Lean.

---

## 4. Effort and plan

### Pieces, with sizes against the Java equivalents

| Piece | Java today | Swift estimate |
|---|---|---:|
| `Leanto/Backend/Swift.lean` | 2,148 (`Java.lean`, codecs included) | 1,800–2,300 |
| shared changes (`Common.lean`, `Cli.lean` `eraseOptionBoxes`, `Own` list) | — | 50–100 |
| `runtime/swift/Rt.swift` (`Nat`, `LInt`, fixed widths, strings, arrays, maps, float, big-stack thread) | 1,985 (`Rt.java`) + 193 (`PMap.java`) | 1,200–1,600 |
| `runtime/swift/Json.swift` (parser, writer, `DecodeError`) | 369 (`JsonValue.java`) | 500–700 |
| `runtime/swift/Codecs.swift` (built-in codecs) | 1,189 (`Codecs.java`) | 800–1,000 |
| `runtime/swift/TreeMap.swift` | 308 (`TreeMap.java`) | 300 |
| `runtime/swift/WorkflowRecorder.swift` | 91 | 100 |
| BigInt (vendored, MIT) | n/a | 3,318 vendored (measured) + the MIT notice (**or** 0 + a dependency) |
| `tests/lanes/swift.sh` | ~35 (`java.sh` 34, `go.sh` 15) | 40–60 |
| `tests/swift/*` (replay runner, codecs, cases, API shape) | 3,010 in `tests/java/*.java` | 1,500–2,000 |
| `tests/abi-print/swift.sh` (`swiftc -emit-module-interface`) | awk/perl printers today | 30–60 |
| `apps/billing/check/swift/`, `apps/refund` host | 1 harness each | 150–300 |
| packaging (`Package.swift`, `bin/bump-version` places, `bin/verify-release`, docs) | npm/Maven/gem plumbing | 150–250 |

Totals: **about 7,000–9,000 lines of new code** plus ~600 lines of test
infrastructure, and one new dev-image layer. That is in the same range as
the Go backend (2,473 + runtime 2,760 + tests) and less than Rust (3,698 +
4,858). The vendored BigInt dominates the line count but is not written
by us and does not need review beyond the licence notice.

### Order

1. **Runtime core** (`Nat`, `LInt`, fixed widths with the wrap/div/shift
   rules, `LStr`, `[T]`, `Map`, `Pair`, `LResult`, `LUnit`, `Char`): unit
   tests replaying `Fixtures/Replay/Semantics.lean` and `Fixtures/IntN`
   cases. This is where the traps are; it needs no backend.
2. **Backend skeleton**: modules, name mapping, structs, enum-like
   inductives, payload enums, `Option`, `Prod`, `Except`, matches,
   loops, functions, literals; the primitive printer table. First
   generated fixture compiles (a `Fixtures` module with no codecs).
3. **First fixture + replay**: `Fixtures/MapValues` and
   `Fixtures/BookingNames` (or `Collections`) through
   `tests/vectors/replay.json`.
4. **The full Replay suite** (`Fixtures/Replay/*`): 8,500 semantics cases,
   arrays, strings and positions, tree maps, floats, deep recursion. Add
   `swift` to `bin/gen`, `bin/test`, the `build` lane's generation list.
5. **JSON codecs** (canonical), then **API JSON** (`--json api`), then the
   **workflow recorder**, then the **ABI snapshot** printer.
6. **Lane, vectors, CI**: `tests/lanes/swift.sh` (build with
   `-warnings-as-errors`, `swift test`, `swift-format lint` if it is to be
   the analogue of `gofmt`/`clippy`), the vector runners, the `slow.yml`
   job.
7. **Packaging and docs**: root `Package.swift`, `bin/bump-version`
   places, `bin/verify-release`'s `swift` piece, `docs/swift.md`, the
   guide's install section, changelog fragment(s).

Each step is one commit, as CONTRIBUTING requires; steps 4–6 each touch
one file per concern so parallel branches do not conflict.

### Packaging: SwiftPM, a root `Package.swift`, no registry token

SwiftPM can resolve a package from a git URL at a tag, but **only from the
repository root**. The experiment: a repository with `Package.swift` in
`sub/`, tagged `v1.0.0`, depended on as `.package(url:
"file:///tmp/subrepo", exact: "1.0.0")`:

```
Fetching /tmp/subrepo
error: the package manifest at '/Package.swift' cannot be accessed
       (/Package.swift doesn't exist in file system)
```

So a `#subdirectory=`-style dependency does not exist (unlike pip/gems).
The fix used by the spike, and the recommendation, is a **root**
`Package.swift` whose target points into `runtime/swift/`:

```swift
// swift-tools-version: 6.0
import PackageDescription
let package = Package(
  name: "leanto",
  products: [.library(name: "LeantoRt", targets: ["LeantoRt"])],
  targets: [.target(name: "LeantoRt", path: "runtime/swift/Sources/LeantoRt")])
```

Tested end to end with a git tag: a second package with
`.package(url: "file:///tmp/rootrepo", exact: "0.8.0")` built and printed
`0.8.0`. A real host uses
`.package(url: "https://github.com/jordw/leanto", exact: "0.8.0")`. No
registry, no token; tags are the version. (`lakefile.toml` at the root is
harmless.)

Two consequences:

- The `LeantoRt` target path is the unit of truth: `runtime/swift/` must
  build both as `leanto gen --runtime file` output copied next to
  generated code (like `runtime/java/leanto/rt`) and as a SwiftPM target.
  The generated modules can be in the host's own target; the runtime is
  the dependency.
- The Swift Package Index lists packages whose manifest is at the root and
  which build on the supported Swift; submission is a PR to
  `SwiftPackageIndex/PackageList` (a URL, no token). **Guess**: SPI would
  accept it, but it is not part of the promise and can wait.

### The three biggest risks

1. **String semantics.** Swift's `String` is the wrong type for Lean's
   `String` in four independent ways (grapheme count, canonical
   equivalence for `==`/`<`/hash, UTF-8 byte positions, invalid UTF-8).
   The `LStr` wrapper and byte-based `Hashable`/`Comparable` fix it, but
   every string primitive, the JSON codec, the ABI and the host examples
   must go through it. A single `==` on a `String` in generated code is a
   silent wrong answer, which is the failure mode the project exists to
   prevent. Mitigation: `LStr` has no `==` against `String` (a compile
   error, not a coercion — Swift's `ExpressibleByStringLiteral` helps
   literals but not comparisons), and `tests/vectors/Strs`/`StrPos` replay
   all byte offsets.
2. **Concurrency and `Sendable`.** Swift 6 rejects shared mutable state,
   and top-level code is MainActor. Generated code in a host app must
   compile under the host's language mode, including from `async`/
   actor contexts. Value types are `Sendable` for free, but the runtime's
   caches and the workflow recorder need locks or `nonisolated(unsafe)`,
   and the lane must build with `-strict-concurrency=complete
   -warnings-as-errors` or the host will discover the problems. This is
   new work that no other backend has, and it is easy to make the
   generated API `@MainActor` by accident (verified: a top-level `let` in
   an executable).
3. **Toolchain and packaging.** The Ubuntu toolchain cannot run in the
   Debian dev image (glibc 2.38 vs 2.36), so the build must pin the
   Debian 12 tarball (or keep a second image). SwiftPM has no
   subdirectory packages and needs the network for a fresh resolve, so
   the runtime either vendors BigInt or the image must pre-resolve it.
   Get this wrong and `bin/test` is nondeterministic or offline-hostile.
   Mitigation: the Dockerfile pins both tarballs by version and sha256;
   the lane resolves nothing at test time; `Package.resolved` is
   committed if the dependency route is chosen.

A fourth, smaller: **recursive structures** need a class or an `Indirect`
box, which changes equality/`Sendable`/codec shape for exactly the types
where Lean's own model is recursive. The IR has `TypeDecl.struct`; the
backend must detect the cycle (the `deep`/`Deep` machinery already
computes which types nest) and print a box. Budget a day, not a week.

### What Swift would force us to REFUSE, and how the refusal reads

- **`String` and `Int` as the host-facing types.** Lean `String` and `Int`
  become `LStr` and `LInt` in the public API (the ABI snapshot would show
  them). A host that wants `String` converts with `String(lstr)`/
  `LStr("…")`; a generated function that took Swift `String` directly
  could not promise byte semantics. The refusal is in the *design*:
  "Swift's `String` compares by canonical equivalence; Lean's compares
  UTF-8 bytes, so the API uses `LStr`."
- **A recursive `structure`** is emitted as a `final class` with `let`
  fields (or an `Indirect<T>` box), not a value type. It is not refused,
  but the ABI says so; a host must not expect `var` mutation to be
  value-local. If we ever decide reference types are unacceptable, the
  refusal would read: `` `Fixtures.Foo` is recursive (`next : Option
  Foo`); Swift cannot hold it in a struct. Rewrite it with an `inductive`
  or a `List`/`Option` layer. `` (same shape as existing
  `Unsupported.lean` messages: location, the type, the reason, a fix).
- **`HashMap`/`HashSet` iteration** stays refused with the existing
  message (it is not Swift-specific). Swift's random hashing is
  mentioned in the message's "why": the order is not even stable within
  one program's runs.
- **A `HashMap` as a `HashMap` key** is already refused by Lean's own
  missing `Hashable` instance; Swift's `Dictionary` not being `Hashable`
  adds nothing. A *user type* containing a map as a key is refused the
  same way in Lean, so the Swift message needs no new case.
- **`Float` NaN payloads**: Lean has one NaN (0x7ff8000000000000);
  Swift preserves payloads. The codec and every operation canonicalise
  (as the other runtimes already do), so a non-canonical NaN is
  **rejected at the decoder** with the existing canonical-form message,
  not refused at generation.
- **Functions with more than the supported arity** are structural
  closures in Swift, so nothing is refused for arity (unlike Java's
  `Fn7`…`FnN` files).
- **Offline builds without the vendored BigInt**: if we choose the
  dependency instead of vendoring, a host without network cannot resolve
  the runtime. The install docs would say so; vendoring avoids the
  refusal entirely, which is another reason to vendor.

## 5. Recommendation and first milestone

**Go for 0.8, staged, with the string representation settled before any
backend code is written.** Swift is a language where a wrong `==` compiles
and returns a plausible answer; that is exactly the class of bug the
project's promise forbids, so the first commit of the work must be the
`LStr` decision and its tests, not the printer.

If 0.8's scope is fixed and cannot absorb a seventh target, this proposal
should be **deferred to 0.9** rather than half-built: a Swift backend
without the string and codec work is worse than no Swift backend, because
it would be the first target that cannot replay the full suite.

### Smallest first milestone (one fixture, replayed against Lean)

**Goal**: `leanto gen Fixtures.MapValues --to swift` (and
`Fixtures.BookingNames`) produces Swift that compiles, and the replayed
cases for those suites pass against `tests/vectors/replay.json`.

Contents, in one branch, one commit per step:

1. `runtime/swift/` with `Nat`, `LInt`, `UInt8…64`, `Int8…64`, `LStr`,
   `[T]`, `Map`, `Pair`, `LResult`, `LUnit`, `Unicode.Scalar` helpers, and
   a vendored BigInt (MIT notice). No JSON, no TreeMap.
2. `Leanto/Backend/Swift.lean` handling exactly what the two fixtures
   use: structures, payload enums, `Option`, `Except`, `Prod`, arrays,
   maps, matches, `if`, loops, `Nat`/`Int`/fixed-width/string/char
   primitives, and the `@[leanto]` entry-point boundary checks.
3. `tests/lanes/swift.sh` and a generated-library + test target layout
   (`swift test`, `-warnings-as-errors`, `-strict-concurrency=complete`),
   wired into `bin/gen` and `bin/test --lang swift`.
4. A replay runner that reads `tests/vectors/replay.json` and calls the
   generated functions; the same file the other runners use, no
   hand-written expected value.
5. `bin/gen-diff main` byte-identical for the other six languages.

**Exit criteria**: `bin/test --lang swift` green; the `MapValues` and
`BookingNames` suites pass every Lean-computed case; `swift build` of the
generated tree has no warnings; the runtime's `Nat`/`Int` tests pass the
`Semantics` and `IntN` replays that the milestone's subset covers.

**Rough size**: 1,200 backend + 1,200 runtime + 300 test/lane ≈ **2,700
lines** (±40%, a **guess**), and it retires the four risky decisions
(strings, bignum, recursion, concurrency) before the expensive codec and
vector work starts.

After the milestone, the remaining 0.8 work is the full replay suite,
canonical and API JSON, the workflow recorder, the ABI snapshot, the
`slow.yml` job and packaging — roughly 4,000–6,000 more lines (**guess**),
in the order of §4.

---

## Appendix A: what was run (commands and results)

All Swift programs are under `/tmp/swiftspike` and `/tmp/swifttc`; no
repository file was changed by the spike.

| Command | Result |
|---|---|
| `which swift; swift --version` | not found (host) |
| `docker pull swift:6.2` | 5.06 GB as docker accounts for it (3.6 GB rootfs) |
| `docker run --rm swift:6.2 swift --version` | 6.2.4, aarch64-unknown-linux-gnu |
| `docker manifest inspect swift:6.2` | `amd64/linux`, `arm64/linux` |
| `objdump -T /usr/bin/swift-frontend \| grep GLIBC` | needs `GLIBC_2.38`; bookworm has 2.36 |
| `curl -sI .../debian12[-aarch64]/.../swift-6.2.4-RELEASE-*.tar.gz` | 200; 1,008,306,241 / 993,919,606 bytes |
| extract + run in `ruby:3.4.7-slim-bookworm` + apt deps | `swift --version` 6.2.4; `swift build -c release` 15.4 s cold |
| `swift /spike/sem.swift` | §2b–2e, 2g outputs above |
| `swiftc -O` + 1,708-double exact `%.6f` comparison | 0 mismatches |
| `swiftc -O /spike/strperf.swift` | UTF-8 offsets O(1); grapheme count 7× slower |
| `swift /spike/json.swift` | key order varies, `\/`, `1.0`→`1`, NaN throws |
| `swift /spike/deep.swift` / `thr.swift` | 8 MB stack: 200k ok, 400k crash; 1 GB thread: 4M ok |
| `swiftc /spike/fl.swift` | `Int64(Double.nan)` traps |
| `swiftc -typecheck /spike/map2.swift` | recursive struct rejected |
| `swiftc -typecheck /spike/tup.swift` | `(Int,Int)` is not `Hashable` |
| SwiftPM subdir repo | `error: ... '/Package.swift' doesn't exist` |
| root `Package.swift` with target path + git tag | builds; prints `0.8.0` |
| `swift build -Xswiftc -strict-concurrency=complete` | clean with `nonisolated(unsafe)`/`@unchecked Sendable` |
| `swiftc -emit-module -emit-module-interface -enable-library-evolution` | prints the declarations (an ABI snapshot source) |
| `swift test` (library target, Swift Testing) | 1 test passed |
| `bin/dev lean --run /tmp/swiftspike/mv/MV.lean` | Lean's three data lines, identical to Swift's |
| BigInt benchmark (Swift vs Java BigInteger) | 0.033 vs 0.037–0.047 s; 0.215 vs 0.234–0.311 s |
| `bin/dev lean /tmp/swiftspike/H.lean` | `BEq (HashMap …)` exists, `Hashable` does not |

## Appendix B: FINDINGS ENTRY (2026-12-10)

- **A Swift backend: viable, but `String` is the trap (2026-12-10).**
  `swift:6.2` is Ubuntu 24.04 and needs glibc 2.38, so it cannot be
  copied into the Debian bookworm dev image; swift.org's
  `debian12[-aarch64]` tarball (0.99–1.01 GB, 3.2 GB extracted) runs in
  the existing base after `libncurses6 libcurl4 libxml2 libedit2
  libsqlite3-0` and compiles the spike in 15.4 s. Lean's `Float.toString`
  (`%f`, 6 decimals, exact, half-to-even) matches Foundation's
  `String(format: "%.6f")` on 1,708 doubles, except that it prints `nan`,
  so NaN is special-cased. Swift has no `&/`/`&%`: `/` and `%` truncate
  toward zero (Lean's `IntN`), but division by zero and `min / -1` trap;
  `<<`/`>>` saturate while `&<<`/`&>>` mask, and Lean masks. `String` is
  grapheme-based and compares by canonical equivalence (`"e\u{301}" ==
  "\u{e9}"` is true) while Lean compares UTF-8 bytes, so Lean `String`
  must become a byte-backed `LStr`; `unicodeScalars.count` is
  `String.length`, `String.count` is not. `String.UTF8View` yields O(1)
  byte offsets (20k random accesses in 1.4 MB: 0.3 ms). `Dictionary`
  iteration order is seeded per process (three runs, three orders), which
  is harmless because `HashMap` order is already refused and codecs sort.
  Swift structs cannot be recursive (`struct Node { var next: Node? }`
  is an error) and tuples are not `Hashable`, so recursive inductives are
  `indirect` and `Prod` is a `Pair` struct. `JSONEncoder` writes keys in
  hash order (varies per call), escapes `/`, and throws on NaN, so the
  codec must be hand-written. Swift 6 rejects mutable globals and makes
  top-level code `@MainActor`; generated code must live in a library
  target (a test failed with `@MainActor public let` until moved). A
  1 GB-stack `Thread` ran 4M frames (8 MB crashes at 400k). `BigInt`
  (attaswift/BigInt, MIT) is at least as fast as Java's `BigInteger`
  (0.033 s vs 0.037–0.047 s; 0.215 vs 0.234–0.311 s), but SwiftPM has no
  subdirectory packages (`/Package.swift doesn't exist`), so the runtime
  vendors it or the repo root gains a `Package.swift` whose target points
  at `runtime/swift/` (both tested).

## Appendix C: what was not verified

- **x86_64 Linux** (the CI arch): the Debian 12 x86_64 tarball exists and
  downloads, but this machine is aarch64; the x86 lane is untested.
- **macOS**: no Mac was available. The claim "current Xcode has Swift 6.2"
  is a **guess**; the repo has no macOS job today.
- **A real comma-decimal locale**: `String(format:)` output with a locale
  the image does not have; the exact algorithm avoids the question.
- **Swift 6.2 on the hosted CI runner**: the Docker image and the tarball
  were run here, not on GitHub's runners.
- **Generated Swift from an actual backend**: the worked example is
  hand-written to the mapping, not emitted by `leanto`; the line counts in
  §4 are estimates and marked as such.
- **Performance of generated code** (retain/release, COW, codecs) beyond
  the microbenchmarks above: not measured. The `bin/test --perf` lane
  would need a Swift entry, which is part of the plan, not this spike.
- **`swift-format lint` as the analogue of `gofmt`/`clippy`**: the tool
  ships in the toolchain and was listed, but no lint run over generated
  code was done.
- **The brief's "468 primitives"**: measured with Lean,
  `Leanto.IR.Prim.all.length` is **296** names (the `float` and `tmap`
  sub-inductives expanded, the `uintN_*`/`sintN_*` families counted once).
  The per-width expansion is what makes the backends' tables larger. The
  Swift backend would implement the same set as Java's `prim`
  (Java.lean:734–1044), so the target's size does not depend on the exact
  count.
