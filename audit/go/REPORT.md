# Go backend audit (2026-12-05)

Audit of `Leanto/Backend/Go.lean` and `runtime/go/rt` on `main` at efa0ee2
(after the Own.lean in-place arrays, String positions and Option-shape
copies). Nothing in leanto was changed; every finding below has a runnable
reproduction in this directory, and **Lean computes every expected value**
(the probes' `#eval`s write `probe/expected/*.txt`; no value is written by
hand).

## Status after the fixes (2026-12-05)

| # | Status | How |
|---|---|---|
| G1 | **fixed** | marker method takes the type parameters (`isTree(A)`); a parameter seen only through `none`/empty collections is instantiated at `rt.Unit` (Rust had the same bug: `f::<()>(None)`); fixture case `generic.tree` in all six languages |
| G2 | **fixed** | `rt.MaxJSONDepth` (100,000): a `DecodeError`, not a fatal stack overflow (`TestDeepNesting`) |
| G3 | **fixed** | `*rt.Path`, a parent link rendered only on failure; linear (`TestDeepDecodeQuadratic`: 20,000 deep in ms). the same eager paths in the Ruby, Java and Rust runtimes are not fixed here (audit/fuzz FZ-08–FZ-12); Python's were fixed by audit/py F6 |
| G4 | **fixed** | encoders panic with `*rt.InvalidValueError`; `Codec.TryEncode` returns it (`TestEncodersRejectInvalidValues`) |
| G5 | **fixed** | `init`/`main` helpers get `_` (fixture `Fixtures.Regress.usesInit`) |
| G6 | **fixed** | import aliases avoid the file's package-level names (`probeutil`) |
| G7 | **fixed** | `X.Main` is `package main_` |
| G8 | **fixed** | a top-level `Rt` goes to `rt_/` (and a top-level `lean` other than Lean's to `lean_/`) |
| G9 | **fixed** (rejected) | `leanto gen` exits 1 naming both modules, in every language (`CaseClash`) |
| G10 | **fixed** (2026-12-06) | enums are structs with an unexported tag (`Color("purple")` does not compile; zero value = first constructor; `String()`); a `nil` union passed to an exported function, nested too, panics there with `*rt.InvalidValueError` naming the argument (`tests/go/gohost_test.go`); a union is a sealed interface, `nil` its only invalid value |
| G11 | **fixed** (2026-12-06) | functions in a call-graph cycle count their depth: every `rt.StackChunk` (4,096) calls they continue on a new goroutine, past `rt.MaxDepth` (1,000,000) they panic with a recoverable `*rt.DepthError` (`TestGoHostDeepLambdaRecursion`; 900,000 deep returns Lean's answer). A chain of closures with no function in a cycle is still not counted |
| G12 | **fixed** | `MarshalJSON`/`UnmarshalJSON`: `Nat`, `Int` as the codecs; `Option`, `Except`, `HashMap` return an error naming the codec (unions: documented) |
| G13 | **fixed** | Lean's functions in `internal/leanfn`; package `lean` keeps the types |
| G14 | **fixed** (2026-12-06) | exported functions check strings, runes (and `Nat53`/`Int53`) in their arguments, nested in structures, lists, options, pairs, maps and host functions' results: `*rt.InvalidValueError` with `Arg`; O(argument) per host call, ~27 ns per tree node, no allocation (guide.md); not under a type parameter |
| G15 | **fixed** | words in place (`tests/go/bignat_test.go`); costs.md |
| G16 | **fixed** | `--no-go-mod` (`nested_module.sh` prints 42) |
| G17 | **fixed** (2026-12-06) | `rt.HashMap` holds a `[0]func()`: `==` on it, or on a struct holding it, does not compile; `Equal`, `rt.MapEqual` compare entries |
| G18 | **documented** (2026-12-06) | first fixed by copying the slices an exported function's result may hold; that copy made host-driven state machines quadratic (samples/Go F1), so it was removed again: the result shares the slices it is passed, and the docs forbid writing one afterwards (guide.md, docs/go.md; `TestGoHostSliceShared`) |
| G19 | **fixed** (2026-12-06) | deterministic names with a gen-time warning naming the Lean declarations: `AuditFn` (function next to a type), `Shape_Circle`, `Type_Codec`, same-kind collisions numbered in Lean-name order, subscripts as digits; unresolvable collisions are an error; the warnings are snapshot in `tests/errors/GoNames.txt` (`Fixtures/GoNames.lean`) |
| G20 | **not fixed** | style only |

The tests in `driver/` that failed on purpose now pass for G4 and G10
(`TestZeroValueEncode`, `TestInvalidEnumEncode`, `TestInvalidChar`,
`TestNilUnionPanics`) and G2 (`TestDeepParseCrash`); `TestEncodingJSON`
(G12: unions, and `Option` now an error) still fails, by design. The
fixes of 2026-12-06 (G10, G11, G14, G17, G18, G19) are tested in
tests/go/gohost_test.go (Fixtures/GoHost.lean); the driver tests written
against the old API (`TestInvalidUTF8`, `TestDeepRecursion`,
`TestHostMutatesSlice`, `TestMapEquality`, the enum conversions) need
porting to it (not done: the driver is not part of bin/test). `patch_generic.sh` is gone: G1 needs no hand patch.

## How to run

```sh
bin/dev sh audit/go/run.sh --test       # build probes, generate Go, vet, go test -v
bin/dev sh -c 'cd audit/go/driver && go test -race -run MapRace .'
bin/dev sh audit/go/nested_module.sh    # G16
bin/dev sh -c 'cd audit/go/probe && lake build deepmain && .lake/build/bin/deepmain parity 10000000'   # Lean's side of G11
```

- `infer/` is G1 in plain Go, without leanto.
- `probe/` is a host Lean project requiring leanto by path (as tests/host
  does). `Probe/*.lean` are the probe programs; `Rt.lean` and
  `DeepMain.lean` are separate roots (G8, G11).
- `driver/` is a Go module (`replace leanto.gen => ../probe/gen`) with the
  tests: `diff_test.go` and `generic_test.go` replay Lean's lines through
  the generated code (they pass); `host_test.go`, `deep_test.go` and
  `bang_test.go` exercise the host boundary; each test named in a finding
  fails on purpose. `bench_test.go` has the microbenchmarks.
- `patch_generic.sh` is the fix suggested for G1, applied by hand to one
  generated package to show that it compiles and is right afterwards.

## Top 5 to fix first

1. **G1** Generic functions over generic inductives do not compile
   (`cannot infer A`): ordinary Lean code (`Tree.toList`), never covered by
   the fixtures.
2. **G2** ~1.2 MB of `[` kills the process (fatal stack overflow, not a
   `DecodeError`): any Go service decoding untrusted JSON with the codecs.
3. **G3** Decoding a deeply nested *valid* value is quadratic in time and in
   live memory: 440 KB of JSON takes 2.9 GB.
4. **G4** Encoders silently write text that is not JSON, or that no
   decoder accepts, for values a Go host makes by accident (the zero value
   of any struct with an enum or inductive field, `Color("x")`, a bad rune).
5. **G5–G8** Names that break the build of the whole generated module: a
   helper called `init`, a helper named like an imported package, a module
   ending in `.Main`, a top-level module `Rt` (and G9: modules differing
   only in case overwrite each other).

## Findings, ranked

Severity: **wrong result** / **crash** / **build failure** / **type
unsoundness** / **perf cliff** / **ergonomics** / **style**. All are
**confirmed** by the runs above unless marked *suspected*.

| # | Finding | Severity | Test / repro |
|---|---|---|---|
| G1 | generic function over a generic inductive: `cannot infer` | build failure | `Probe/GenTree.lean`, `Probe/Generic.lean`; go vet |
| G2 | JSON nesting ~1.2 MB deep: fatal stack overflow | crash (DoS) | `TestDeepParseCrash` |
| G3 | nested decode: O(depth²) time and live memory | crash (OOM) / perf cliff | `TestDeepDecodeQuadratic` |
| G4 | encoders write invalid JSON for host-made values | wrong result (data) | `TestZeroValueEncode`, `TestInvalidEnumEncode`, `TestInvalidChar` |
| G5 | private helper named `init` → `func init(n rt.Nat)` | build failure | `Probe/Names.lean` |
| G6 | private helper named like an imported package | build failure | `Probe/UseUtil.lean` |
| G7 | module `X.Main` → `package main`, cannot be imported | build failure | `Probe/Main.lean` |
| G8 | top-level module `Rt` → `rt/rt_.go` next to the runtime | build failure (whole module) | `Rt.lean` |
| G9 | modules differing only in case → one file, the other lost | wrong result (code lost) | `Probe/CaseA.lean`, `Probe/Casea.lean` |
| G10 | enums are `string`s, unions may be `nil`: invalid values type-check, fail late and opaquely | type unsoundness | `TestInvalidEnumEncode`, `TestNilUnionPanics` |
| G11 | mutual / tree recursion: Go dies at depth 10^7 (1 GB stack) where compiled Lean returns | crash | `TestDeepRecursion`, `deepmain` |
| G12 | `encoding/json` on generated types silently drops `rt.Nat`, `rt.Option`, `rt.HashMap` | ergonomics (silent data loss) | `TestEncodingJSON` |
| G13 | exported `lean.*` owned variants write into the caller's slice | type unsoundness (host) | `TestLeanPackageInPlace` |
| G14 | invalid UTF-8 / non-scalar runes from the host are accepted and break Lean facts | type unsoundness (host) | `TestInvalidUTF8`, `TestInvalidChar` |
| G15 | big `Nat` arithmetic 37× slower than `math/big`, 1,100× the allocation | perf (constant factor) | `BenchmarkFib*` |
| G16 | `--module` cannot target a package inside the host's module (always a nested `go.mod`) | ergonomics | `nested_module.sh` |
| G17 | `==` on a `HashMap` (or a struct holding one) compares versions, not entries | ergonomics | `TestMapEquality` |
| G18 | host slices passed in are kept, not copied: later host writes change returned Lean values | ergonomics (doc) | `TestHostMutatesSlice` |
| G19 | exported names silently renamed on collision (`FooBar2`, `XCodec2`) | ergonomics | `Probe/Names.lean` |
| G20 | lint-level style in the output | style | golangci-lint |

---

### G1. Generic functions over a generic inductive do not compile — build failure

Go cannot infer a type argument through a generic *interface* type whose
method set does not mention the parameter. leanto prints a generic
inductive as exactly that (`type Tree[A any] interface { isTree() }`), and
`callE` leaves inference to Go whenever a parameter's type mentions the
variable. Every generic function taking a `Tree α` (recursive or not) fails,
at its own recursive calls and at every call site, including `none` passed
for an `Option (Tree α)` (`rt.None()` without a type).

```lean
@[leanto] inductive Tree (α : Type) where
  | leaf
  | node (l : Tree α) (v : α) (r : Tree α)
def Tree.toList {α : Type} : Tree α → List α
  | .leaf => []
  | .node l v r => l.toList ++ [v] ++ r.toList
@[leanto] def sortT (xs : List Nat) : List Nat := (xs.foldl Tree.insert .leaf).toList
-- Lean: sortT [3, 1, 2] = [1, 2, 3]
```

```go
func treeToList[A any](x Tree[A]) []A {
	...
		return slices.Concat(slices.Concat(treeToList(l), []A{v}), treeToList(r))
func SortT(xs []rt.Nat) []rt.Nat {
	return treeToList(rt.Foldl(xs, Tree[rt.Nat](TreeLeaf[rt.Nat]{}), ...))
```

```
probe/gentree/gentree.go:167:48: in call to treeToList, cannot infer A
probe/gentree/gentree.go:175:19: in call to treeToList, cannot infer A
probe/generic/generic.go:173:15: in call to opt2IsJust, cannot infer A   (non-recursive: Opt2.isJust)
probe/generic/generic.go:330:25: in call to rt.None, cannot infer T
probe/generic/generic.go:337:16: in call to optTree, cannot infer A
```

`infer/main.go`, the same shape in 20 lines of plain Go, fails the same
way (`go run .` in audit/go/infer): it is Go's inference rule, not a
printer slip. The fixtures' only generic union (`Fixtures/UnusedParam`
`Either`) is never passed to a generic function, so bin/test cannot see it.
Exported generic functions over such types also force host code to write
`pkg.F[rt.Nat](t)`.

- Responsible: `Leanto/Backend/Go.lean:720-721` (`inferable` counts a
  variable as inferable when it occurs only under a union type), and the
  marker method at `Go.lean:1561-1564`.
- Fix: in `callE`, treat a variable as inferable only through a parameter
  type where it occurs outside a union's type arguments (else instantiate
  explicitly: `treeToList[A](l)`, `optTree[rt.Nat](rt.None[Opt2[rt.Nat]]())`);
  alternatively make the marker mention the parameters
  (`isTree(A)`), which lets Go infer. `patch_generic.sh` applies the
  explicit form by hand: the package then vets clean and `TestGeneric`
  (20 lines of 11 generic shapes) matches Lean. Add a fixture with
  `Tree α` and `Tree.toList`.

### G2. Deeply nested JSON crashes the process — crash (DoS)

`rt.ParseJSON` is recursive (`jsonParser.value`). Go's stack limit (1 GB)
is a fatal runtime error, not a panic, so `recoverDecode` never sees it and
`Codec.Decode` cannot return its `DecodeError`: the whole process exits.

| input | result |
|---|---|
| `strings.Repeat("[", 1_000_000)` (1 MB) | `$: not JSON: unexpected end at byte 1000000` |
| `strings.Repeat("[", 1_500_000)` (1.5 MB) | `runtime: goroutine stack exceeds 1000000000-byte limit` / `fatal error: stack overflow`, exit 2 |

(Bisection: `AUDIT_CHILD=1 AUDIT_DEPTH=n go test -run 'TestDeepParseCrash$'`.)
Each level of nesting costs about 800 bytes of stack, and the process
first grows a 1 GB stack. TypeScript's `JSON.parse` throws a catchable
`RangeError` on the same input. Any Go service that decodes request bodies
with the generated codecs can be killed with one request.

- Responsible: `runtime/go/rt/json.go:139` (`value`, recursive for `[` and `{`).
- Fix: a nesting limit in the parser (e.g. 10,000, as many JSON libraries
  use), reported as `not JSON: nesting deeper than N at byte i`; or an
  explicit stack. The decoders (`ListCodec`, union `Dec`) recurse too, but
  only as deep as the parsed value, so the parser's limit bounds them.

### G3. Decoding nested values is quadratic in time and live memory — crash (OOM) / perf cliff

Every decoder builds its JSON path eagerly
(`fmt.Sprintf("%s[%d]", path, i)`, `KeyPath(path, key)`) before it knows
whether there is an error. At depth d the path is ~11·d bytes, and all the
paths of the levels in progress are live at once:

```lean
@[leanto] inductive Node where
  | mk (kids : List Node)
```

`NodeCodec().Decode(strings.Repeat(`{"tag":"mk","kids":[`, d) + strings.Repeat(`]}`, d))`:

| depth | bytes | time | from the OS |
|---|---|---|---|
| 2,500 | 55,000 | 33 ms | 61 MB |
| 5,000 | 110,000 | 79 ms | 206 MB |
| 10,000 | 220,000 | 266 ms | 824 MB |
| 20,000 | 440,000 | 1.17 s | 2,941 MB |
| 40,000 | 880,000 | — | killed (OOM on this 3 GB machine) |

This is valid input of a type the host declared, so G2's fix (a nesting
limit) bounds it but does not make it linear.

- Responsible: `runtime/go/rt/json.go:693`, `:814`, `:852`, `:875`
  (`DecodeField` → `KeyPath`), and the generated union/struct `Dec`s.
- Fix: pass the path lazily (a parent pointer plus a key or index, a
  linked list) and render it only in `decodeFail`. *Suspected*: the TS,
  Python, Ruby and Java decoders build paths the same way (not measured
  here).

### G4. Encoders write invalid JSON for values a host makes by accident — wrong result (data)

Encoding never validates, and Go makes invalid values easy (zero values,
untyped string constants):

```go
var o host.Order                       // or host.Order{Items: xs}: a field left out
host.OrderCodec().Encode(o)            // {"color":"","shape":,"items":[],"note":null}   not JSON
host.ColorCodec().Encode(host.Color("purple"))     // "purple"   rejected by every decoder
rt.CharCodec().Encode(0xD800)          // "\ud800"   rejected by CharCodec itself
rt.CharCodec().Encode(-1)              // "\u-001"   not JSON
rt.CharCodec().Encode(0x110000)        // "�"        decodes to U+FFFD: a different value
```

(`Probe/Host.lean`: `structure Order where color : Color; shape : Shape;
items : List Nat; note : Option String`.) The text goes to another service
or to storage and fails, or decodes to something else, far from the
mistake. TypeScript's types rule out the first two at compile time.

- Responsible: `Leanto/Backend/Go.lean:1464` (union `Enc`: a type switch
  with no `default`), `Go.lean:1456` (enum `Enc` writes `string(v)`),
  `runtime/go/rt/json.go:326` (`jsonRune` writes surrogates and negative
  runes), `:633` (`CharCodec`).
- Fix: `Enc` panics (or `Encode` returns an error) on a `nil` union, an
  enum value that is no constructor, and a rune that is not a scalar value;
  better, make `Encode` return `(string, error)` like `Decode`. See G10 for
  making the invalid values unrepresentable.

### G5. A helper named `init` — build failure

```lean
namespace Probe.Names
def init (n : Nat) : Nat := n + 100        -- not @[leanto]: unexported in Go
@[leanto] def useInit (n : Nat) : Nat := init n
```
```go
func init(n rt.Nat) rt.Nat {      // probe/names/names.go:11: func init must have no arguments and no return values
func UseInit(n rt.Nat) rt.Nat { return init(n) }   // undefined: init
```
`init` is a natural name for a state machine's initial state.
- Responsible: `Go.lean:94` (`unexport`: checks `keywords` and
  `predeclared`, `Go.lean:46-58`, but not `init`, which is reserved only at
  package level).
- Fix: add `init` (and `main`, harmless elsewhere but confusing) to the
  names `unexport` suffixes with `_`.

### G6. A helper named like an imported package — build failure

```lean
-- Probe/Util.lean
namespace Probe.Util
@[leanto] def triple (n : Nat) : Nat := 3 * n
-- Probe/UseUtil.lean
namespace Probe.UseUtil
def util (n : Nat) : Nat := n + 1
@[leanto] def both (n : Nat) : Nat := Probe.Util.triple (util n)
```
```go
import "leanto.gen/probe/util"
func util(n rt.Nat) rt.Nat {        // util already declared through import of package util
	return util.Triple(util(n))      // use of package util not in selector
```
- Responsible: `Go.lean:1598-1610` (`printModule` picks import aliases
  avoiding only `rt`, `slices` and the codec locals, not the file's own
  package-level names).
- Fix: seed `taken` with `unexportedNames ctx.symbols ctx.ctors m.name`
  (the alias then becomes `probeutil`).

### G7. A module whose last component is `Main` — build failure

```lean
-- Probe/Main.lean
namespace Probe.Main
@[leanto] def answer : Nat := 42
```
generates `package main` in `probe/main/main.go`: `go build ./...` fails
with `function main is undeclared in the main package`, and no other
package can import it (`is a program, not an importable package`).
- Responsible: `Go.lean:121` (`pkgName`).
- Fix: treat `main` like a keyword in `pkgName` (`main_`), or always
  suffix it.

### G8. A top-level module `Rt` — build failure of the whole module

`leanto gen Rt --to go` writes the module to `rt/rt_.go` (`package rt_`,
since `rt` is in `predeclared`) in the directory of the runtime
(`rt/rt.go`, `package rt`):
```
found packages rt (json.go) and rt_ (rt_.go) in /tmp/rtgen/rt
```
Every generated package imports `rt`, so nothing builds. *Suspected*: a
user module whose directory is `lean/` (Lean's library package) would
clash the same way; Lean itself reserves the top-level name `Lean`, so
only `Rt` was tried.
- Responsible: `Go.lean:119` (`pkgDir`) and `Go.lean:1707-1709` (the
  runtime's fixed paths).
- Fix: reserve the directories `rt` and `lean` in `pkgDir` (as
  `pathComp` already does for `internal`, `vendor`, `testdata`), or move
  the runtime and library under `internal/` (see G13).

### G9. Modules differing only in case overwrite each other — code lost

`Probe.CaseA` and `Probe.Casea` both become `probe/casea/casea.go`;
`leanto gen` prints `wrote …/probe/casea/casea.go` twice and the first
module's `FromUpper` is gone (no error). On macOS/Windows the Lean files
themselves would clash, but Lean on Linux accepts them, and
`Foo.Bar`/`Foo.bar` directories differ only in case on any system.
- Responsible: `Go.lean:111` (`pathComp` lowercases).
- The probe files (`Probe/Casea.lean`, `CaseClash.lean`) were removed after
  the fix: two files differing only in case cannot both be in the repository
  (macOS checkouts merge them). Fixtures/ModuleClash.lean checks the refusal
  on module names alone, for every language.
- Fix: detect duplicate output paths in `generate` and fail with both
  module names (or disambiguate with a suffix).

### G10. Enums are plain strings and unions may be `nil` — type unsoundness

`type Color string` accepts any string, including untyped constants with no
conversion (`host.Order{Color: "Red"}` compiles), and its zero value `""` is
no constructor. A union field's zero value is `nil`. Generated code meets
them in a `default:` arm:

```go
host.Describe(host.Order{Color: host.ColorRed})   // Shape left nil
// panic: leanto: unreachable code was reached
```
`rt.ErrUnreachable` says "Lean proved this impossible", which sends the
reader to leanto, not to the host's missing field.
- Responsible: `Go.lean:1559` (enum as `type T string`), `Go.lean:1313`
  (`dfltB`: unreachable for the default arm), `Go.lean:1561` (unions).
- Fix: enums as a defined non-string type with unexported representation
  (`type Color struct{ v uint8 }` with exported `var ColorRed = Color{1}`,
  zero value invalid but detectable), or at least a `Valid()` method; in
  the default arm of an exported function's match, panic with
  `rt.InvalidValue("Shape", x)` naming the type and the value (`nil`).
  Document that zero values of such structs are not Lean values.

### G11. Deep mutual or tree recursion: Go dies where compiled Lean returns — crash

docs/limitations.md says these use the host's stack; in Go that means a
fatal, unrecoverable error after allocating a 1 GB stack:

| | compiled Lean (`deepmain`) | Go |
|---|---|---|
| `parity 10^6` (mutual `isEven`/`isOdd`) | true | true |
| `parity 10^7` | true | `goroutine stack exceeds 1000000000-byte limit`, exit 2 |
| `spine 10^7` (`T.size` on a left spine) | 20000001 | same fatal error |
| `parity 10^8` | stack overflow | — |

- Responsible: `Leanto/Unrecurse.lean` (mutual and two-call recursion are
  not made loops), Go's 1 GB default.
- Fix: extend Unrecurse to mutual recursion (a tagged loop over the group),
  or document Go's depth limit (~10^6–10^7) and that a server should call
  `debug.SetMaxStack` or run such calls in a goroutine it can afford to
  lose. *Not a regression*, but Go's failure mode is a process exit.

### G12. `encoding/json` silently drops leanto's types — ergonomics (silent data loss)

Generated structs have exported fields, so a Go developer's first move is
`json.Marshal(order)`:
```go
json.Marshal(wire{N: rt.NatOf(42), O: rt.Some("x"), M: m})  // {"N":{},"O":{},"M":{}}, err = nil
json.Unmarshal(...)                                          // N=0 O=none M=map[], err = nil
```
- Responsible: `runtime/go/rt/rt.go:38` (`Nat`), `:279` (`Int`), `:652`
  (`Option`), `:1116` (`HashMap`): unexported fields, no `MarshalJSON`.
- Fix: implement `json.Marshaler`/`Unmarshaler` on these four (and
  `Except`, `Pair` already marshal by field) with the codecs' encoding
  (`"42"`, `null`/value, `[[k, v], …]`), or make them fail loudly
  (`MarshalJSON` returning an error that points to `TCodec()`). Unions
  cannot unmarshal through `encoding/json` at all; document the codecs as
  the way.

### G13. Package `lean` exports in-place helpers — type unsoundness (host)

Lean's library functions go to package `lean`, exported because other
generated packages call them (docs/guide.md: "Go has no package-to-package
privacy"). Some are owned variants that update their first argument in
place, so a host call writes into the host's backing array:
```go
back := []rt.Nat{1, 1000, 1000}            // (rt.NatOf elided)
lean.ArrayAppendListFoldl(back[:1], []rt.Nat{2, 3})
// back is now [1 2 3]
```
(`Probe/Host.lean` `flat`, a loop of `acc := acc ++ l`, makes
`Array.appendList` an owned variant under its own name.)
- Responsible: `Go.lean:1639` (`vis`: exported whenever used across
  packages), Leanto/Own.lean (owned variants renamed in place).
- Fix: Go does have module privacy: put `lean` (and any cross-package
  helper) under `internal/lean`; host code outside the generated module
  then cannot import it. (`pathComp` already renames a user module called
  `internal`, so the name is free.)

### G14. Invalid UTF-8 and non-scalar runes from the host — type unsoundness (host)

A Go `string` may hold any bytes and a `rune` any int32; Lean's `String`
is valid UTF-8 and `Char` a scalar value. Nothing checks at the boundary:
```go
host.StrInfo("a\xffb")   // "3 3 5 3": utf8ByteSize 3 ≠ Σ utf8Size over toList 5 (a Lean theorem)
host.CharInfo(-1)        // "18446744073709551615 3 4": Char.toNat 2^64-1
rt.StringCodec().Encode("a\xffb")   // "a�b": silently changed
```
- Responsible: `runtime/go/rt/json.go:353` (`JSONStr` ranges over bytes as
  runes), `rt.go` `CharOfNat`/`NatOf(uint64(c))` (printer:
  `char_to_nat`, `Go.lean` `prim`).
- Fix: document the precondition on exported functions' `string`/`rune`
  parameters; have `Encode` reject invalid UTF-8 and runes (G4); optionally
  an `rt.ValidString` helper for hosts.

### G15. Big `Nat`/`Int` arithmetic: 37× slower than `math/big` — perf (constant factor)

A value ≥ 2^64 is kept as bytes in a string (so `==` works); every
operation converts both operands to new `big.Int`s and the result back.
Fibonacci(20,000) by repeated `Add` (4,180-digit numbers):

| | ns/op | B/op | allocs/op |
|---|---|---|---|
| `rt.Nat` | 41,428,207 | 95,600,219 | 139,358 |
| `*big.Int` | 1,129,630 | 84,272 | 92 |

Still O(digits) per operation, as docs/costs.md says, so no benchmark
flags it. Also `Nat.String()` on small values uses `fmt.Sprint`: 106 ns
vs 42 ns for `strconv.FormatUint` (golangci-lint `perfsprint`).
- Responsible: `runtime/go/rt/rt.go:38-67` (representation, `Big()`),
  `:99` (`String`).
- **Fixed (2026-12-06):** a big value's string now holds the memory of its
  `[]big.Word` (little-endian, normalized; `Int` keeps its sign in `small`),
  viewed in place as an operand (`SetBits` over `unsafe.Slice`; math/big
  never writes an operand) and taken over from the result without a copy.
  `String` on small values uses `strconv`. Same benchmark, arm64, 2 cores
  (numbers vary ±15% between runs):

  | | ns/op | B/op | allocs/op |
  |---|---|---|---|
  | `rt.Nat` before | 58,563,419–66,512,843 | 95,600,091 | 139,357 |
  | `rt.Nat` after | 15,576,629–22,565,036 | 19,253,403 | 19,912 |
  | `*big.Int`, new result per `Add` | 19,120,446–22,128,425 | 19,897,801 | 40,003 |
  | `*big.Int`, in place | 1,311,319–1,693,155 | 84,272 | 92 |

  What is left is immutability's own cost (one new result per operation),
  the same as `math/big` used without reuse. `Nat.String()` on a small
  value: 144–182 → 74–81 ns/op; `Low64` of a big value 7–8.5 → 3 ns/op.
- Fix: avoid the double conversion on big values, e.g. hold an immutable
  `*big.Int` (never mutated after construction) next to the canonical
  string, building the string only when the value is compared with `==`
  or used as a map key; or word loops over the bytes for `Add`/`Sub`.
  `strconv.FormatUint` in `String`.

### G16. `--module` cannot put the output inside the host's module — ergonomics

leanto always writes `go.mod`, so `--out app/rules --module
example.com/app/rules` inside module `example.com/app` makes a nested
module: `no required module provides package
example.com/app/rules/probe/basic`. Deleting `rules/go.mod` makes it build
(`nested_module.sh` prints 42). Hosts must add `require` + `replace`, or
delete the file after every regeneration.
- Responsible: `Go.lean:1709`.
- Fix: a `--no-go-mod` flag (or omit `go.mod` when `--module` is given and
  the output is inside a `go.mod` tree); document the `replace` setup.

### G17. `==` on maps compares versions — ergonomics

`HashMap` is a pointer to a version, so two maps with equal entries are
`!=`, and so are structs holding them (`TestMapEquality`: `a == b` false,
`a.String() == b.String()` true). Generated code never uses `==` on maps,
but host code comparing Lean values will. `reflect.DeepEqual` happens to
work here (it follows the version pointers), not in general (different
undo histories).
- Responsible: `runtime/go/rt/rt.go:1116`.
- Fix: an `Equal` method (`SetEq` exists for sets only), and a doc comment
  saying `==` is identity.

### G18. Host slices are kept, not copied — ergonomics (doc)

```go
xs := []rt.Nat{rt.NatOf(1), rt.NatOf(2)}
l := host.Wrap(xs)       // Log{Entries: xs, N: 2}
xs[0] = rt.NatOf(100)
host.Total(l)            // 102 (was 3), while l.N still says 2 entries
```
Consistent with "values are immutable" only if the host never writes a
slice it passed in. Copying at every boundary would cost O(n) per call,
so documenting the rule (docs/design.md §3.3 says "never written through"
for generated code only) is the fix.

### G19. Exported names are silently renamed on collision — ergonomics

`@[leanto] def fooBar` and `@[leanto] def foo_bar` become `FooBar` and
`FooBar2` (order-dependent; field names that collide are rejected with a
clear error, functions are not). Likewise a type `ShapeCircle` next to
`Shape.circle` renames the constructor struct `ShapeCircle2`, and a
function `fooCodec` renames `Foo`'s codec `FooCodec2`.
- Responsible: `Go.lean:1630-1650` (`assignNames`, `uniq`).
- Fix: reject collisions between exported names at elaboration time, as
  for fields (the message already exists for Ruby/Python/Rust/Go fields).

### G20. Style (golangci-lint, all linters, generated-file exclusion off)

On tests/go/gen, after the noisy linters are disabled (`exhaustruct`,
`varnamelen`, …): 25 × `i = i + 1` (gocritic `assignOp`), 12 × De Morgan
(staticcheck QF1001), 7 × if-else chains, 3 × single-case `switch`,
`unlambda` (`func(c rune) bool { return isIdentChar(c) }`), a redundant
`continue` closing loop bodies that end in an `Option` match
(`dropTailContinue` handles `if_` but not `match_`, `Go.lean:1262`),
`fmt.Sprint`/`fmt.Errorf` without formatting (perfsprint). gosec G115
(`uint64(c)` on a rune) is G14. gofmt, `gofmt -s`, go vet, staticcheck
`-checks all` and the `shadow` analyzer are clean on every package that
compiles, probes included.

## Checked and found right

- **Numbers** (`Probe/Num.lean`, 5,644 lines): `+ - * / %`, `<`, `≤`,
  `==`, `&&& ||| ^^^ <<< >>>`, `min`/`max`, `^` on 30 `Nat` edge values
  (0 … 2^200+7) pairwise; `Int` `/ %` (Euclidean), `bmod`, `bdiv`, `-`,
  `toNat`, `natAbs`, `sign`, `^` on 62 `Int` values pairwise incl. ±2^63±1;
  every `UInt8/16/32/64` op, conversions and shifts by ≥ width. All match.
- **Strings** (`Probe/Str.lean`): 3,000 random strings over 1–4-byte
  characters through `splitOn` (12 patterns incl. `""`, overlapping
  `"aba"`), `replace`, `length`, `<`, `compare`, `take/drop(End|While)`,
  `trimAscii`, `intercalate`, …; 2,000 position lines (`get`, `next`,
  `prev`, `isValid`, `extract` at mid-character offsets, `find`, `split`,
  `revFind?`); `toNat?`/`toInt?` on hostile text; 5,000 `Char`
  classification lines incl. surrogate `Char.ofNat`. All match.
- **Printer inference** (`Probe/Typing.lean`, 25 shapes: `none`/`[]` in
  exact positions, functions in structures, point-free calls, nested
  `Option`, `Except` in `do`, tuple map keys, `set!` out of range, record
  updates that swap fields in a loop, `Option` of a function, mutual
  recursion, early `return`) and `Probe/Generic.lean` after G1's fix: match.
- **Aliasing** (`Probe/Alias.lean`, 13 cases × 30 sizes: snapshots of an
  array pushed in a loop, `extract` then push twice, two pushes onto one
  array, old structure kept across `step`, `set!` with the old array kept,
  `drop` then `++` in two loops, arrays stored in a map, captured by a
  closure, inside `some`, `a ++ a`): match, with 12 in-place updates in the
  output. Host slices with spare capacity are never written
  (`TestSpareCapacity`).
- **Equality and keys**: `==`/`contains` on structures and inductives with
  list fields go through `BEq` dictionaries (no Go `==` on non-comparable
  values); set/map keys outside the comparable subset, colliding field
  names, `Nat.gcd`, `Int.tdiv`, `Int8`, `ByteArray`, … are rejected at
  elaboration time with clear messages.
- **`!` accessors** print Lean's exact messages and return the default
  (`TestBangMessages`). `Fin n` arithmetic and `Vector` match.
- **Concurrency**: `go test -race` on goroutines updating and reading one
  map's versions is clean (`TestMapRace`).
- **Scaling** (`tests/go/perf` against Lean, `compare.py`): Go's growth
  matches docs/costs.md on every benchmark. (Lean's harness timed
  `fieldPush`, `fieldShared`, `posWalk`, … at a constant 5 µs in this
  container, so those rows compare against nothing; that is the harness,
  not Go.)
- **API**: no exported function exposes an unexported type; `go.mod`'s
  `go 1.23` agrees with the standard library used (vet's `stdversion`).
- Big `Nat` JSON decoding is subquadratic (400,000 digits: 0.22 s;
  `TestBigNatDecode`), not a finding.
