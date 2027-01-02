# Guide

How to use leanto in a project: set it up, write rules in Lean, generate
code, prove things about it and test against it.

## Set up: `leanto init`

`init.sh` (README, "Get started") installs Lean if needed and
runs `leanto init` in your repository. It creates a Lean project next to your
code and wires generation into your build:

| | |
| --- | --- |
| `logic/` | the Lean project: `lakefile.toml` (requires leanto), `lean-toolchain`, `bootstrap.sh` (the managed toolchain setup above), `leanto.toml` and one model folder (`<Name>/Api.lean`, `Spec.lean`, `Proof.lean`, `schema.json`) — the model convention below |
| the output directory | the generated code (`src/logic`, `lib/logic`, `logic_gen`, `gen/logic` or `src/generated/java`, by language) |
| `npm run logic:gen`, `logic:check` (TypeScript) or `bin/logic gen`, `bin/logic check` | `leanto models update` (build, check proofs, generate); `leanto models check` (the same, to scratch) |
| `.github/workflows/logic.yml` | CI: check the proofs, regenerate, fail if the committed code differs |
| `AGENTS.md`, `CLAUDE.md` | a short block telling coding agents how the rules are owned and checked |
| `.gitattributes` | the output directory marked `linguist-generated` |

### No manual Lean setup: the managed bootstrap

Setup has three entry points, all ending in the same `leanto init`:
`./init.sh` (or the curl one-liner in the README), a standalone
`leanto init` binary, and `npx leanto init` from the thin npm
launcher in `npm/leanto/` (not yet published; see its README for the
maintainer's publication steps — until then use a local tarball).

Thereafter nobody installs Lean by hand. `leanto init` commits
`logic/bootstrap.sh`, and every host command (`bin/logic …`,
`npm run logic:…`) goes through it. On a fresh clone it is the whole
setup: the first command reads `logic/lean-toolchain`, and if the
pinned elan/Lean are not in `$ELAN_HOME` (default `~/.elan`) it
downloads them — elan is a pinned release, sha256-verified before it
runs, installed with `--no-modify-path`, and concurrent first runs
wait for one installation instead of racing. A warm cache is reused
with no network and no prompt. It never edits shell profiles, pins
or lakefiles, and it puts the pinned lake first on PATH, so a
different lake on `PATH` cannot shadow the version the project asks
for (a mismatch is reported against the host command you ran).

Downloads need consent: an interactive terminal is asked, and
`LEANTO_BOOTSTRAP_YES=1` (or `CI=true`, as the generated CI workflow
sets) counts as yes for agents and CI. Without consent a
noninteractive run exits promptly and prints the retry command, e.g.
`LEANTO_BOOTSTRAP_YES=1 bin/logic check`. Set `ELAN_HOME` to cache
elsewhere (CI caches do); a failed download or checksum refusal
leaves nothing half-installed — fix the connection and rerun the
same command. Once cached, everything runs offline and the app
itself never needs Lean.

`leanto init --help` lists the options: `--lang`, `--dir`, `--out`, `--name`,
`--ts-imports`, `--go-module`, `--package` (Java), `--ref` or `--leanto-path`
(which leanto to require), `--build`, `--force`. Run it again at any time:
it adds what is missing, updates what it wrote, keeps what you changed (unless
`--force`), never touches your Lean sources, specs or proofs, and remembers its
options in `logic/.leanto-init.json`.

When `logic/` requires leanto at a release tag (the default), `lake build`
downloads the build the release published for your platform
(`leanto-<platform>.tar.gz`, built from the tagged source) instead of
compiling leanto. It compiles leanto from source, with a warning, when that
fails: a platform the release has no archive for, a branch or commit instead
of a tag, or no network.

## Write the rules

Mark what your application calls with `@[leanto]`: functions, and the
structures and inductives they take and return.

```lean
@[leanto] structure LineItem where
  sku : String
  unitCents : Nat
  qty : Nat

@[leanto] def subtotal (items : List LineItem) : Nat :=
  items.foldl (fun acc i => acc + i.unitCents * i.qty) 0
```

Everything an exported function calls is translated with it. Keep effects
(I/O, the clock, randomness, the database) in your application and pass their
results in as values, or write a state machine with effects as a
`Leanto.Workflow` (apps/refund is one). Write ordinary Lean in the subset: integers for money, and no generic functions — but a helper inside Lean may take a function
parameter when every call passes a known function (a definition, a lambda, or a partial application):
leanto specialises a first-order copy for each. An exported function may instead take a function
parameter of one or two arguments (a callback) and only call it (see "What is trusted").

For a map or a set use `Leanto.Map` and `Leanto.Set`. Both have `ofList`, `toList` (in the keys' order), `size`, `contains`,
`insert` and the empty one, `{}`; a map also `get?`, `getD`, `erase` and `keys`, and a set `insertAll`, `filter` and `any`
(`s.filter (· != x)` takes `x` out). A key can be a `Nat`, an `Int`, a `Char`, a `String`, or a pair of two that can. A type of your
own can if you say how its values are ordered, and prove that it is an order:

```lean
@[leanto] structure Sku where
  code : Nat

instance : Leanto.Key Sku where
  lt a b := Leanto.Key.lt a.code b.code
  trans := Leanto.Key.trans
  irrefl a := Leanto.Key.irrefl a.code
  total h g := by cases ‹Sku›; cases ‹Sku›; exact congrArg Sku.mk (Leanto.Key.total h g)
```

`for` works in `Id.run do`, over a list, an array or a range of `Nat`s (`[a:b]`, `a...b`), with `let mut`,
`break`, `continue` and `return`:

```lean
@[leanto] def firstOver (limit : Nat) (cents : List Nat) : Option Nat := Id.run do
  let mut total := 0
  for c in cents do
    total := total + c
    if limit < total then return some total
  return none
```

If you mean to prove something about the function, write it with `foldl` or as a function that calls itself: a proof
about a `for` first has to take apart what Lean's `do` makes of it.

`while`, `for h : x in xs`, a range `a...b` beside a list (`for x in xs, i in …`: write `[a:b]`) and `for` in
another monad aren't supported. A function can call itself for an element, but not at every turn of a range.
Adding to an array (`out.push x`) copies it at every turn, except in Rust: for thousands of elements, make a list
(`x :: out`) and reverse it at the end. A string that grows by a character at a time (`w.push c`) is copied too, in
every language: collect the characters in a list, and make the string of them once (`String.ofList cs.reverse`).

Your own structures and inductives can be made of themselves: in a field (`and (a b : Rule)` in a
`Rule`), inside of a list, an array, an option, a pair or a map (`all (rules : List Rule)`), and by way
of each other (`mutual`). Lean makes no `==` that leanto can translate for a type inside of a list of
itself: compare two with a function of your own. Not supported: indexed types, and, in a type of yours
that is made of itself, a value of another such type that holds the first (`List` and the others above are fine).
A public function can't take or give a type that has itself in a `Map` and also a list: use a list of pairs for the map.

A function can call itself on a part of an argument, or on anything that makes a number smaller: the size of an argument,
or what `termination_by` says (`xs.size - i`, in a function that counts up). A pair there, as in `termination_by (a, b)`, works only
if the size of an argument, or of two, gets smaller too.

A function that goes through a list (an argument of it is one) has to be a loop: what it gives for the rest of the list is what
it returns, or it is a fold or one of the list's own functions. So a parser that calls itself for a part of its
tokens and goes on with the rest is refused: keep what is open in a list of your own, as a stack, and make each step
a turn of one loop. Recursion on a type of yours that is a tree, or on a number, needn't be a loop.

A call that you write twice runs twice in the generated code, where Lean may share it: in a recursive
function, bind it with `let` (`let d := depth l; if d < 3 then d else 3`), or the time doubles with each level.

## Generate: `leanto gen`

```sh
lake exe leanto gen Logic --to ts --out ../src/logic
lake exe leanto gen Logic --to ts --out ../web/logic --to go --out ../svc/logic
```

In a project `leanto init` scaffolded with the model convention, use the
host command instead (`npm run logic:gen` or `bin/logic gen`): it
generates every model, with its proofs checked. Direct `gen` there names
a model's Api module (e.g. `Logic.Api`), not the model folder.

`--to` is `ts`, `py`, `rb`, `go`, `java` or `rs`. Repeat `--to … --out …` to
write several languages in one run: the proofs they share are done once. The other options can be
before, between or after them.
The Rust code needs Rust 1.88 or later and the crates `num-bigint` (0.5.1),
`num-integer` and `num-traits`, which its `Cargo.toml` names; the others need
nothing but the language (Go 1.24 or later). The crate is named for the last part of the module's name, or the
part before a last `Api` (`Company.Billing.Api` gives `billing`), and
`--crate-name <name>` names it otherwise. The one crate that
`leanto models` makes keeps the name that it has; a new one that holds several
models is `api`.

In Rust, a type that is made of itself has an `impl Drop`, so that a deep
value is freed without overflowing the stack (printing one with `{:?}`, or `==`, still can). So you can't move a field out of
a value of it that you own (`let Rule::Not { r } = rule;`), or with `..old`
take one out of `old` in a struct update: match on `&rule` and `clone()` what
you keep, and in a struct update name the fields and clone them.

Every exported function is translated and **proved** to return what the Lean
returns, or refused. Nothing is written unless every function is proved. A
successful gen prints one summary line; set `LEANTO_VERBOSE=1` for the
per-phase progress lines. A
refusal names the function, where it is and why:

```
Logic.lean:12:1: error: Logic.total: Std.HashMap isn't supported: use Leanto.Map, which every language has and whose order is the keys'
leanto: Logic: 4 of 5 functions proved from Lean to TypeScript; nothing written
```

Options:

| | |
| --- | --- |
| `--emit-schema <file>` | also write a JSON description of the public interface (below) to `<file>` |
| `--ts-imports ts\|js\|bare` | TypeScript: how generated files import each other (`./rt.ts`, `./rt.js` or `./rt`) |
| `--module <path>`, `--no-go-mod` | Go: the module path; write no `go.mod` (the packages join the host's module) |
| `--rb-namespace <A::B>` | Ruby: the module the code goes in |
| `--package <a.b>` | Java: the package of the generated classes |
| `--proofs <Modules…>` | your specs and proofs: each function's doc comment lists its specs and whether they are proved |
| `--require-spec[=one\|any\|all]` | with `--proofs`: refuse unless every exported function has a proved spec (`one`, the default), any spec (`any`), or all its specs proved (`all`) |
| `--check` | with `--proofs`: write nothing; fail if the spec comments in `--out` are out of date |
| `--compile` | before anything is written, the language's own compiler or checker reads the code, and the code of the models it uses (`tsc`, `mypy` or `pyright`, `ruby` and `rbs`, `go vet`, `javac`, `cargo check`, which needs the crates `num-bigint`, `num-integer` and `num-traits`), from your project or `PATH`. The proofs say what the code computes; that a compiler takes it is not proved, so run this in CI if nothing else there compiles it. `leanto models check` and `update`, and `bin/logic gen`, take it too |
| `--certificate <dir>` | also write the proofs to `<dir>`: `LeantoCert.olean`, a compiled Lean module, and `certificate.json`, which names the theorem of each function and has the SHA-256 of each generated file, the options, and which model and printer of each language the theorems are in terms of, with the SHA-256 of their compiled modules |

The output directory gets the code, the small runtime it calls (no package to
install) and `.leanto-files`, the list of files leanto wrote. A later run
replaces and removes only files on that list, and refuses to overwrite a file
of yours. Don't edit generated files: change the Lean and regenerate.

#### Proved now, or proved before

A repeat `gen` with the same inputs (the leanto binary, the toolchain, the
options, and the `.olean` hashes of the module, the `--proofs` modules and all
they import) doesn't prove again. It says `proved before on these exact inputs`,
prints the files anew, and takes the earlier proof's word only if they are what
was proved then, to the byte; if they aren't, it proves again. So a quick `gen`
rests on an entry in `.lake/leanto-gen-cache/`, and on whoever can write there.

| To have it proved now | |
| --- | --- |
| `leanto verify` (below) | without the cache, against the files on disk; for a release, or in CI |
| `LEANTO_GEN_CACHE=0 leanto gen …` | without the cache, once |

`--check` is not cached. `LEANTO_GEN_CACHE_DIR` puts the cache elsewhere. Lake
keeps results of its own: `lake build` checks your proofs again only if they, or
what they import, changed.

`leanto verify`, with the module and the options that it was generated with,
proves everything again without the cache (give it `--proofs` too if `gen` had it: the specs are in the
files' comments), and compares each file in `--out`
with what was proved, to the byte. It writes nothing, fails if a file was
changed, is missing or is left over, and refuses to run if the kernel's checks
are turned off:

```sh
lake exe leanto verify Logic --to ts --out ../src/logic
```

With `--independent`, two other checkers that come with Lean, con-ron and
nanoda, check the proofs too. They share no code with Lean's kernel. Both have
to accept each theorem about the files and all that it rests on, with no axioms
but Lean's three. It takes a minute or more. A certificate on disk isn't
used for this: its theorems could have the right names and say something else,
so verify makes them again.

### `--emit-schema`: the public interface as JSON

```sh
lake exe leanto gen Logic --to ts --out ../src/logic --to go --out ../svc/logic --emit-schema logic-schema.json
```

writes, besides the code, a machine-readable description of the generated
public interface: what tools that enumerate exported functions and types,
or generate dispatchers need
— no function bodies, no core language, no proof details. (This replaces
the old `dump-ir` output.)

```json
{ "schema": 1, "module": "Logic",
  "functions": [ { "lean": "Logic.subtotal",
                   "params": [ { "name": "items", "type": {"list": {"ref": "Logic.LineItem"}},
                                  "pass": {"ts": "value", "go": "value"} } ],
                   "returns": "nat",
                   "names": {"ts": "subtotal", "go": "Subtotal"} } ],
  "types": [ { "lean": "Logic.LineItem", "kind": "record",
               "fields": [ { "name": "sku", "type": "string",
                             "names": {"ts": "sku", "go": "Sku"} } ],
               "names": {"ts": "LineItem", "go": "LineItem"} } ] }
```

Functions and types are in declaration order. `names` holds the identifier
as generated — after the printer's renaming for reserved words and clashes
(`Clone_`, `match_`, `range_` where a language needs it) — for each language
generated in that run, keyed by that language's `--to` code. A type is a
`record` (its one constructor's `fields`), an `enum` (variants with no
fields), or a `union` (its constructors with their fields); every variant
and field carries its own `names`. A type with parameters has `params`, the
ones it is declared with in each language: in some an option of one takes a
second (`{"ts": ["A", "AHeld"]}`). Every type the exported signatures
mention is listed, transitively through fields, variants and the elements
of lists, options, pairs, maps and sets, so every `{"ref": …}` in the file
resolves to a type in it.

A type is one small grammar: `"nat"`, `"int"`, `"u8"`–`"u64"`, `"string"`,
`"bool"`, or `{"list": T}`, `{"array": T}`, `{"option": T}`,
`{"pair": [T, T]}`, `{"except": [T, T]}`, `{"map": [T, T]}`, `{"set": T}`,
`{"ref": "<Lean name>"}` (with `"args": [T, …]` if the type has parameters), or `{"param": "<type parameter name>"}` for a
generic type's own parameter in a field. It describes the host interface
callers see, not the core types: a `List` is an array at the boundary, and
a record carrying a list is mirrored under its host name and fields. A
type the grammar cannot spell (a `Char`) makes the gen refuse rather than
write an approximation.

Each parameter's `pass` says how that language's generated function takes
it. Every language passes by `"value"`, except Rust, whose wrapper takes
some parameters by reference: `"owned"` (by value), `"ref"` (`&T`),
`"str"` (`&str`, a `String` that is only read) or `"slice"` (`&[T]`, a list
that is only read) — the same decision the Rust printer makes for its
wrapper.

`"schema": 1` versions the format. Adding keys (a new key in an object, a
new language in `names`/`pass`) is compatible and does not bump it.
Removing or renaming a key, changing a type's spelling, or changing what a
name or pass value means is incompatible and bumps it.

## Call the generated code

These programs are next to `logic/`, the folder that `Examples.SplitBill` was
generated into. Each prints 3333, 3333 and 3334.

```ts
import { split } from "./logic/Examples/SplitBill.ts";

console.log(split(10000n, 3n));
```

```python
from logic.examples.split_bill import split

print(split(10000, 3))
```

The files import each other as a package, so import them from outside of
`logic/`; one of them can't be run by itself.

```ruby
require_relative "logic/examples/split_bill"

p Examples::SplitBill.split(10000, 3)
```

```go
package main

import (
	"fmt"

	"leanto.gen/examples/splitbill"
	"leanto.gen/rt"
)

func main() {
	fmt.Println(splitbill.Split(rt.NatOf(10000), rt.NatOf(3)))
}
```

`logic/` is a Go module of its own, which yours finds after
`go mod edit -require=leanto.gen@v0.0.0 -replace=leanto.gen=./logic`. Or
generate it into your module, with `--module <yours>/logic --no-go-mod`, and
import `<yours>/logic/rt`.

```java
import examples.SplitBill;
import java.math.BigInteger;

class Main {
  public static void main(String[] args) {
    System.out.println(SplitBill.split(BigInteger.valueOf(10000), BigInteger.valueOf(3)));
  }
}
```

```rust
use split_bill::{examples::split_bill::split, rt::Nat};

fn main() {
    println!("{:?}", split(Nat::from(10000), Nat::from(3)));
}
```

`logic/` is a crate: `split_bill = { path = "logic" }` under `[dependencies]`.

How to write a value of each type, with these three types in a module `Shop`:

```lean
structure Line where
  name : String
  cents : Nat
inductive Pay where
  | cash
  | card (last4 : String)
inductive Size where
  | small
  | large
```

| Lean | TypeScript | Python | Ruby |
| --- | --- | --- | --- |
| `(3 : Nat)` | `3n` | `3` | `3` |
| `(-3 : Int)` | `-3n` | `-3` | `-3` |
| `true` | `true` | `True` | `true` |
| `"tea"` | `"tea"` | `"tea"` | `"tea"` |
| `[1, 2]` | `[1n, 2n]` | `(1, 2)` | `[1, 2]` |
| `(none : Option Nat)` | `null` | `None` | `nil` |
| `some 3` | `3n` | `3` | `3` |
| `(3, "tea")` | `[3n, "tea"]` | `(3, "tea")` | `[3, "tea"]` |
| `Line.mk "tea" 3` | `{ name: "tea", cents: 3n }` | `Line("tea", 3)` | `Shop::Line.new("tea", 3)` |
| `Pay.cash` | `{ tag: "cash" }` | `PayCash()` | `Shop::Pay::Cash.new` |
| `Pay.card "1234"` | `{ tag: "card", last4: "1234" }` | `PayCard("1234")` | `Shop::Pay::Card.new("1234")` |
| `Size.small` | `"small"` | `"small"` | `:small` |
| `(.ok 3 : Except String Nat)` | `{ tag: "ok", a: 3n }` | `ExceptOk(3)` | `Leanto::Result::Except::Ok.new(3)` |

| Lean | Go | Java | Rust |
| --- | --- | --- | --- |
| `(3 : Nat)` | `rt.NatOf(3)` | `BigInteger.valueOf(3)` | `Nat::from(3)` |
| `(-3 : Int)` | `rt.IntOf(-3)` | `BigInteger.valueOf(-3)` | `Int::from(-3)` |
| `true` | `true` | `true` | `true` |
| `"tea"` | `"tea"` | `"tea"` | `"tea".to_string()` |
| `[1, 2]` | `[]rt.Nat{rt.NatOf(1), rt.NatOf(2)}` | `List.of(BigInteger.ONE, BigInteger.TWO)` | `vec![Nat::from(1), Nat::from(2)]` |
| `(none : Option Nat)` | `nil` | `null` | `None` |
| `some 3` | `&n`, where `n := rt.NatOf(3)` | `BigInteger.valueOf(3)` | `Some(Nat::from(3))` |
| `(3, "tea")` | `rt.PairOf(rt.NatOf(3), "tea")` | `new Rt.Pair<>(BigInteger.valueOf(3), "tea")` | `(Nat::from(3), "tea".to_string())` |
| `Line.mk "tea" 3` | `shop.Line{Name: "tea", Cents: rt.NatOf(3)}` | `new Shop.Line("tea", BigInteger.valueOf(3))` | `Line { name: "tea".to_string(), cents: Nat::from(3) }` |
| `Pay.cash` | `shop.PayCash{}` | `new Shop.Pay.Cash()` | `Pay::Cash` |
| `Pay.card "1234"` | `shop.PayCard{Last4: "1234"}` | `new Shop.Pay.Card("1234")` | `Pay::Card { last4: "1234".to_string() }` |
| `Size.small` | `shop.SizeSmall` | `Shop.Size.SMALL` | `Size::Small` |
| `(.ok 3 : Except String Nat)` | `result.ExceptOk[string, rt.Nat]{A: rt.NatOf(3)}` | `new Result.Except.Ok<>(BigInteger.valueOf(3))` | `Except::Ok { a: Nat::from(3) }` |

An `.error e` is the same with `error` for `ok`. `Except` is Lean's own and no model's, so it is in a file beside the runtime, one for
all of your models: import it from `leanto/result` (`leanto.Result` in Java). In TypeScript a type is what it holds, and each file has it.

In Go, Java and Rust, a number that you have comes in, and an answer goes out, like this (`n` and `m` are of type `Nat`, `i` of type
`Int`):

| To do | Go | Java | Rust |
| --- | --- | --- | --- |
| read a `Nat` | `rt.NatFromString("300")` | `new BigInteger("300")` | `"300".parse::<Nat>()` |
| read an `Int` | `rt.IntFromString("-7")` | `new BigInteger("-7")` | `"-7".parse::<Int>()` |
| `n` as 64 bits | `n.Uint64()` | `n.longValueExact()` | `n.to_u64()` |
| `i` as 64 bits | `strconv.ParseInt(i.String(), 10, 64)` | `i.longValueExact()` | `i.to_i64()` |
| `n` as text | `n.String()` | `n.toString()` | `n.to_string()` |
| `n + m` | `n.Add(m)` | `n.add(m)` | `&n + &m` |

These numbers have no largest one, so each says when 64 bits aren't enough: Go's `Uint64` with a second result, `false`, and `ParseInt`
with an error; Java with an `ArithmeticException`; Rust with `None`. Text that is no number is an `Err` in Rust, but a panic in Go: check
what a user typed before you read it. Compare Go's numbers with `==`, `n.Lt(m)` and `n.Cmp(m)`, Rust's with `==` and `<`, and Java's with
`compareTo`. The [refund hosts](../apps/refund/host/) do this in a whole program.

- An option of an option, a list or a map is in a box in TypeScript, Python, Ruby
  and Java, so that `some none` isn't `none`. If your module uses a type of yours with an
  `Option α` in it at such a type (`Cell (Option Nat)`), its declaration there is in terms
  of what the option holds: `Cell[rt.Some[int | None]]`. A type that has an `α` too
  gets a second parameter for it, `Limit[A, AHeld]`.
- An argument that isn't a value of its type is refused, with its name and what
  was expected: -1 for a `Nat` is a `TypeError` in TypeScript, a `ValueError`
  in Python (a `TypeError` where it is in a tuple or an object), an `ArgumentError` in Ruby and an `IllegalArgumentException` in
  Java. In Go and Rust the type of a `Nat` has no negative values. Go panics on
  what its types let through, such as a string that isn't UTF-8.
- Go: `encoding/json` writes an `rt.Nat` or an `rt.Int` as a number with all its digits, and an `rt.Chars` as
  a string, and reads them back. (JavaScript reads such a number above 2^53 as another one.) As with `math/big`,
  give it a field with a name: a struct that embeds one is written as the number alone.
- Python: a `list` is refused: pass `tuple(xs)`.
- Rust: a function takes `&Nat` for what it only reads, and `Nat` for what it
  keeps. A change to the Lean function can change which, and
  `leanto schema diff` reports it.

- Java: a function takes any `java.util.List` for a `List`. For an `Array`, and in a record of yours that you make, it can be an
  `Rt.Array` (the signature says): `Rt.Array.of(a, b)`, or
  `Rt.Array.copyOf(list)`.
- TypeScript: in a type of yours with a parameter, an option of an option shows in the type: a `Slot α` with an `Option α` in it is a
  `Slot<{ readonly val: bigint | null }>` at `Option Nat`, and `{ val: null }` is `some none`.
- Ruby: `--rb-namespace` goes before the module's own name: `Acme` and the model `Escrow` give `Acme::Escrow::Api`, and
  `Acme::Escrow` gives `Acme::Escrow::Escrow::Api`.
- Linters: the files say `# ruff: noqa`, since a fix would change what was proved. Error Prone has only the extra parentheses to say
  of `Rt.java`; of the other files it can warn of style too, and take a comparison that your Lean makes of two equal constants for a mistake: where
  your build stops at either, leave the generated folder out (`-XepExcludedPaths:.*/gen/.*`).

## Models

A **model** is a folder of your Lean project: `Placement/Api.lean` and
`Placement/Internal.lean` are the model Placement (Placement/ is a model: a
folder of the Lean project). A flat project (one module, `Logic.lean`) is
one model. A model is exactly the folder that holds the module: a subfolder
(`Placement/Internal/Fees.lean`) is a model of its own, so keep a model's
modules side by side in one folder. Modules outside any model folder, such
as a top-level helper module or the standard library, are shared helpers,
and any model may call them.

`@[leanto]` marks a model's **public operations**; the types they mention
are public with them (a type needs no tag of its own). `leanto gen
Placement.Api` exports only Placement's `@[leanto]` declarations, even
though Placement imports other models: what it calls of theirs is
translated with it, but not exported as its own.

Across models, only public operations may be called. Translation reaching
another model's declaration that is not `@[leanto]` (or is
`@[leanto private]`) is refused, with the caller's place and the reason:

```
error: A.score calls B.helper, which is not part of B's public API (B/ is a model: a folder of the Lean project)
```

And no private type may appear in a public signature: a function whose
parameters or result mention a `@[leanto private]` or Lean-`private` type
(transitively) is refused, naming the function and the type.

### Models import each other's generated code

When model A uses model B — B's public operations, or B's types in A's
public signatures — A's generated file **imports B's generated file**
instead of copying B's code into A's: a TypeScript import from B's file, a
Rust `crate::` path, a Python relative import, a Go package import, Java's
fully-qualified class, a Ruby `require_relative`. Inside A's code, calls
go to B's *core* functions and type mentions are B's *core* types (lists as
linked lists; a mirrored record's `Core` type). So B's output also exports
its core layer under internal names (`totalCore`, `_total_core`,
`unchecked_total`, `TotalCore`, `totalUnchecked`, `total_core`); only the
host-shaped wrappers are B's public API, and B's schema lists only those.
A host using A and B then has one `Decision` type, not two.

Generate the models together, into the same `--out` (B first): A's proof
still covers B's code as part of A's program, and referring to B's file
instead of repeating it is sound only if that file is what this leanto
generates from this B. So `gen` checks B's file against what this run
would write for B, and refuses — before writing anything — when it is
missing or differs. A's own boundary conversions for B's types (the
host twins' code, proved with A) stay in A, pointed at the imported types. Only identifiers are pointed at B: string
literals and comments are left as Lean and the printer wrote them, so a
Lean string that spells one of B's names comes out unchanged.

A type with a parameter is in the file of the model that declares it, and A may use it at types that B doesn't. gen refuses
the uses that B's file can't serve, and says what to do:

- a type of B's made of itself (`Tree α`), whose Python, Ruby or Java classes check the types that B uses it with: have a
  function of B mention the one that A needs. A `Leanto.Map` is the runtime's, and A may use it at any;
- in Python, Ruby, Java and TypeScript, a type with both `α` and `Option α` in it, which A uses at an option, a list or a map and B doesn't:
  have a function of B mention it with such a type.

Lean's `Except` is one type for all models: what a function of one returns, a function of another takes.

In Python, pyright (not mypy, and not Python) takes some values of an enumeration that are inside of a class and a sum, such
as an `Except String (Array Side)` in a `Page`, for any `str`, and says so in the generated file.

### The schema's model fields

The `--emit-schema` JSON also carries: `"model"` (the folder, e.g.
`"Placement"`; a flat project's module), `"targets"` (the languages
generated), `"dependencies"` (`[{"model", "operations"}]` — the other
models this one uses, with the public operations it reaches), and per
operation `"guarantees"` and `"testedOnly"`: the specs from `--proofs` that
constrain it, as `leanto summary` reports them, each with its Lean name,
doc comment and status; tested-only specs are listed separately.

### `leanto schema diff <old.json> <new.json>`

Compares two schemas; run it in the Lean project (`logic/`), as all of `lake exe leanto`. Incompatible (exit 1): a removed or renamed
operation, type, field or variant; a changed parameter list, type, passing
convention, generated name or number of type parameters; an added record field or union variant (host
code builds those records and matches on those unions); a removed target
language; and a guarantee that is no longer proved, whether removed or now
tested only. Compatible (exit 0): added operations, types, targets and
guarantees. One change
per line, incompatible changes first:

```
incompatible: removed operation Placement.total
incompatible: operation Placement.score parameter d changed type from Decision to String
compatible: added operation Placement.extra
```

### `leanto lint`: can this be translated?

`leanto lint [Model…]` (`bin/logic lint`, `npm run logic:lint`) translates and prints the rules in every language that
`leanto.toml` names, and writes nothing. It takes a second or a few for a model that is built, since it checks no spec and no
proof, neither yours nor those of the translation. Run it before you prove anything about a new function. What it refuses, `gen`
refuses for the same reason and at the same place. `gen` can still refuse what `lint` takes: when the generated text can't be proved.
Without a `leanto.toml`, name the module: `leanto lint Shop --to py`.

It also notes recursion that is no loop, and which exported functions get there: ``` `depth` calls itself as deep as its `a` makes it.
Called by way of `fits` → `tooDeep` → `depth`. ``` Limit what a user can pass to `fits`, or make `depth` a loop.

### `leanto api --lang <language>`: what to call

`leanto api --lang ts Shop` (`bin/logic api Shop`) prints the import, the types and the signatures that your code uses, cut out
of the code that `gen` would write, with each function's specs as of the last `gen`. It needs no proof. Paths are from the folder that
you are in; Python's package is from the nearest folder above the code with a `pyproject.toml`, and below its `src`.

### `leanto api <schema.json>`

Prints each operation as plain text: its inputs and output, its guarantees
(the specs' doc comments) and tested-only specs, and the targets:

```
Model: Placement
Targets: ts, go
Placement.score
  inputs: d: Placement.Decision
  output: Nat
  guarantees:
    - Placement.Spec.score_ge (proved): Score is at least the total.
  tested only: none
  targets: ts, go
```

### The convention: `leanto.toml` and `leanto models`

A project can adopt a fixed layout and have one command check all of it.
A **model** is a folder holding `Api.lean` — its `@[leanto]` declarations
are the public API — beside `Spec.lean`, `Proof.lean` and a committed
`schema.json` (`Internal.lean` is allowed too). Specs may import other
models' Specs and proofs may import other models' Proofs, so related
state machines can be proved jointly. Exported names live in namespace
`<prefix>.<Model>`. `leanto.toml` at the Lean project root configures it:

```toml
prefix = "App"                       # optional
[out]                                # one folder per language, all models
ts = "../host/src/gen"
rs = "../host/rules/src/gen"
[defaults]
targets = ["ts", "rs"]
[model.Run]
targets = ["rs"]
[model.Legacy]
require-spec = "one"
reason = "checked by host tests for now"   # required when lowering
```

All of the keys of `[defaults]`, which are the command's options:

| Key | Value | The same as |
|---|---|---|
| `targets` | `["ts", "rs"]` | the languages, `--to` |
| `ts-imports` | `"ts"`, `"js"` or `"bare"` | `--ts-imports` |
| `go-module`, `no-go-mod` | `"example.com/app"`, `true` | `--module`, `--no-go-mod` |
| `package` | `"com.example"` | Java's `--package` |
| `rb-namespace` | `"A::B"` | `--rb-namespace` |
| `crate-name` | `"billing-rules"` | `--crate-name` |
| `tier`, `jobs` | `"extended"`, `4` | those of `leanto machines` |

The models' Rust is one crate. Without `crate-name` it keeps the name that its `Cargo.toml` has; a new crate of several
models is called `api`.

Under the convention, `require-spec` defaults to `"all"`: every exported
function needs a proved spec (a constant export is exempt — its value is
in the schema). Lowering it for a model needs a `reason`; the schema
records the level and the reason. Unknown keys, models and languages in
`leanto.toml` are refused by name, as is an export outside its model's
namespace or a model no `[[lean_lib]]` covers (the stanza to add is
printed).

- `leanto models` — each model, its dependencies, targets and
  require-spec level (and reason when lowered).
- `leanto models check [Model...]` — in dependency order: build, check
  Spec/Proof, generate with `--proofs` and the model's require-spec into
  one shared scratch folder per language, then require the schema diff
  clean and byte-identical to the committed one and the code identical
  to `[out]`. Naming a model checks it and what it depends on. With `--json`
  (`leanto machines check` has it too) the output is one JSON object: `ok`, what each
  model came to up to the first that failed, and `problems`: a message of Lean's or gen's
  with its file and line, a spec that is missing or isn't proved, or what is stale.
- `leanto models update [Model...]` — the same, writing code to `[out]`
  and `schema.json` into each model's folder.
- `--jobs N`, of both: how many models at once, each after those that it uses. Without it, as many
  as there are cores, 4 at most, and 3 GiB of free memory for each (2 where the system isn't Linux).
  If all is right the result is the same; if a model isn't, those begun with it are still finished.
- `leanto models update --without-proofs [Model...]` — the code alone,
  from the rules alone, while a proof is broken. Don't commit it.
- `leanto model new <Name>` — write a model's files (`Api`, `Spec`, `Proof`
  and an example `Machine`), its lakefile entry and its place among the
  default targets, then update it; refuses if the folder exists.

What each command builds and verifies (each ends with a line saying so):

| command | builds | verifies | does not verify |
| --- | --- | --- | --- |
| `bin/logic check` (convention) | every model's library | Spec/Proof proofs, schema and generated code against the committed copies (to scratch) | machines |
| `bin/logic check` (older layout) | the whole Lean project | specs in `Specs/` and `proposals/` proved, and any machines in those named modules | machines in other modules, generated code freshness |
| `bin/logic gen` | every model's library | proofs (as `models check`), then writes code and `schema.json` | committed-vs-generated freshness (just written), machines |
| `bin/logic machines` (convention) | the discovered machine modules | as `leanto machines check` | specs/proofs, schemas, generated code |
| `bin/logic gen-dev` | every model's rules (`<Model>.Api`) only | nothing beyond translation to the target language | proofs, specs, schemas, machines — do not commit its output as final |
| `leanto check <Module>...` | (already built) | specs/proofs of the named modules, and the machines in them | machines elsewhere, generated code |
| `leanto models check` | every model's library | as `bin/logic check` (convention) | machines |
| `leanto machines check` | the discovered machine modules | the machines (routine tier by default; `--tier extended` adds extended) | specs/proofs, schemas, generated code |
| the CI workflow `init` generates | as `bin/logic check`, plus the machine modules if any `Machine.lean` is present | proofs, schemas, machines if present, and committed generated code (regenerate and diff) | extended-tier machines |

`leanto init` scaffolds this layout for a new project (existing projects
keep theirs, and plain `leanto gen` keeps today's no-requirement
default). In a project without `leanto.toml`, `leanto models` says how
to adopt the convention and changes nothing.

## Specify and prove

A spec is a `Prop` about your functions, in the namespace `<Module>.Spec`
under `Specs/`; its proof is a theorem whose type is the spec, under `Proofs/`:

```lean
-- Specs/FeatureFlags.lean
namespace Examples.FeatureFlags.Spec
def monotone : Prop :=
  ∀ flag userId p q, p ≤ q → inRollout flag userId p = true → inRollout flag userId q = true
end Examples.FeatureFlags.Spec

-- Proofs/FeatureFlags.lean
theorem Examples.FeatureFlags.monotone : Spec.monotone := by
  ...
```

```sh
lake exe leanto check Specs Proofs     # every Spec.* proved, no sorry, no extra axioms (exit 1 otherwise)
lake exe leanto summary Specs Proofs   # the specs as Markdown, for a pull request
```

In a model-convention project the host's `check` (`bin/logic check` /
`npm run logic:check`) runs the same checks for every model;
`leanto check <Model>.Spec <Model>.Proof` names one model's.

`leanto gen … --proofs Specs Proofs` writes each function's specs into its doc
comment, so a reader of the generated code sees what is guaranteed. Two
different things are proved, and the comments keep them apart: that the
generated code does what the Lean does (always, or nothing is written), and
that the Lean meets your specs (only what you specified). A function with no
spec says `specs: none`.

What counts as a function's spec is one that says something of its result:

- A spec that has the function only in a hypothesis assumes it, and doesn't count: `∀ s e s', step s e = .ok s' → Valid s'` says
  nothing of a `step` that always fails. Say what each result means instead, which does count:

  ```lean
  def stepValid : Prop := ∀ s e, match step s e with | .ok s' => Valid s' | .error _ => ¬ Allowed s e
  ```

  (With `| .error _ => True` it would count too, and still promise nothing of a `step` that always fails.)
- A spec of what never happens counts: `¬ (ships (step s e) ∧ refunds (step s e))`, where both sides mention the function. Where the type
  of the result already rules it out (one `Step` holds one request), it counts too, and promises nothing: it is true of any function.

- A spec counts for the functions that it names, itself or by way of a definition in a module of specs (`Spec.lean`). Definitions
  elsewhere aren't looked into. So for a `Leanto.Workflow`, put `def workflow : Workflow … := { start, resume }` in `Spec.lean`, not
  in `Api.lean`: a spec of `workflow.requests` is then one of `start` and of `resume`.

Review specs before proofs: a spec can be proved and still say too little
(always returning zero satisfies "a discount never raises the price").

## Test with Lean's answers

Expected values in tests come from Lean, never from a person:

```sh
bin/logic eval 'subtotal #[⟨"a", 250, 2⟩]'   # "500" (npm: npm run -s logic:eval -- '...')
bin/logic eval renew account.json now.json   # arguments decoded from JSON
bin/logic eval --model Rates 'doubled 21'    # in the model Rates, not the first one
bin/logic eval --batch cases.jsonl           # many values, from one run of Lean
```

A line of a batch is an expression as a JSON string, or `{"expr": "subtotal", "args": [[…]]}`, and its value is the same line of
the output. If one has no value, the error names its line, and nothing is printed.

The host command opens the model's namespace and builds it first. Directly
in the Lean project, `leanto eval <Module> '<expr>' …` takes the module
that holds the rules (`Logic` in a flat project, `Logic.Api` in a
model-convention one); an `Array` argument is written `#[…]`, not `[…]`.

`eval` prints the value as JSON: records as objects, enums as strings, unions as
objects with a `tag`, and numbers as strings, so none loses digits.

## State machines

### Machines: `leanto check`

A **machine** (`Leanto.Machine`, tagged `@[leanto_machine]`) is a TLA+-style
state machine written as Lean functions: an initial state, a step function
(`none` when an input is not enabled), a finite list of inputs, named
invariants, and a `settled` predicate (states the machine may rest in):

```lean
@[leanto_machine] def counter : Leanto.Machine Nat In where
  init := 0
  step := step                      -- @[leanto]: the function `gen` compiles too
  inputs := [.add1, .add2]
  invariants := [⟨"atMostFour", fun s => s ≤ 4⟩]
  settled s := s == 4
```

A `Leanto.Workflow` is a machine by `Leanto.Machine.ofWorkflow workflow input responses`: its states are the workflow's steps and its inputs the
host's answers. The invariants can follow.

`leanto check <Module>` searches the reachable states (breadth first),
re-checks the visited set and the no-stuck-states ranking as certificates,
and prints `OK` with the state and transition counts, or `FAIL` (exit 1)
with the shortest counterexample trace. `leanto check` always runs both
parts over the named modules — the machines, then the Spec↔Proof check —
and exits 1 if either fails; a module with machines but no specs is not a
spec failure. The machines' steps run as compiled code when the project is
built (`lake build`): `leanto check` links the build's objects into a
library under `.lake/build/leanto-check/` and loads it, many times faster
than Lean's interpreter; if it cannot it says so on stderr and interprets
(`LEANTO_INTERPRET=1` forces that), with the same output. The search,
certificate re-checks and symmetry audit use all cores (`LEANTO_THREADS=N`
sets the worker count; `LEANTO_THREADS=1` is the sequential path, with the
same output). Tagging a machine requires `BEq`/`Hashable`/`EncodeJson` on
its state type (and `EncodeJson` on its inputs) and a `LawfulBEq` instance
on both — `deriving DecidableEq` gives one; without it the tag is refused
by name. (With a `Leanto.Map` in the state, too: derive `DecidableEq` and not `BEq`, whose `==` of two maps
compares their entries, where `=` compares the trees that they are.) Every machine result is about the **bounded model**: only
inputs from the machine's own list, never inputs outside it. A machine's
`atBound` marks states that exist only because of a bound (e.g. a clamped counter's self-loop): a liveness lasso wholly there prints `INCONCLUSIVE (bound)` and `leanto check` exits 3.

**Liveness.** `live` lists properties (`⟨name, goal, trigger⟩`; no trigger
is `◇goal` from the start, a trigger `p` is the leads-to `□(p → ◇goal)`),
checked on runs that are fair for the machine's `fair` classes (weak
fairness: a family enabled from some point on is taken infinitely often)
and `strong` classes (strong fairness: a family enabled infinitely often
is taken infinitely often). A pass is certified the same way as safety
(`liveCertified`, discharged by `native_decide`; `live_of_certified`). In a machine with the inputs `.go` and `.nap`:

```lean
  fair := [⟨"go", fun i => i == .go⟩]
  live := [⟨"served", fun s => s.pc == .crit, some fun s => s.pc == .trying⟩]
```

**Symmetry reduction.** A machine whose nodes are interchangeable may declare
`canon : some (fun s => …)`, a canonical representative of each state's class
under the symmetries; the search then visits one state per class. The result
is about the whole machine if `canon` is a symmetry (`Machine.IsSymmetry`, or
`GroupSymmetry` for a group action: invariants and `settled` symmetric, the
step commuting with the symmetry; or `Machine.IsSymmetryOn Good canon` when
that holds only on well-formed states — it is false on ill-formed states
for Paxos and Raft); `Machine.symmetric_certificate_sound` (and its
`_on` form) proves what the reduced certificate then gives for every reachable state of the
unreduced machine (its canonical form is visited and every invariant holds;
no stuck states). Prove that obligation and name the theorem in
`provedSymmetry := some "<theorem>"`: `leanto check` accepts it only if its
type is exactly `m.IsSymmetryOn Good canon` for that machine and it uses
standard axioms only, then skips the run-time audit and says `symmetry
proved: <theorem>` (a name that does not validate is refused, by `leanto machines check` as well). Without one,
`symAudit` must list the whole symmetry group, identity included, and
`leanto check` verifies on every visited state that they commute with the
step (and that `canon` stays in each state's orbit); `canon` with neither
is refused. Counterexamples are lifted to real runs and replayed;
`fair`/`strong`/`live` are refused with `canon`. Paxos: only nodes that never propose
are interchangeable (ballots order by node id): `Examples/PaxosSymmetric.lean`.

**The machines convention** (a stable part of 0.9). Put a model's machines in `<Model>/Machine.lean`
beside its `Api.lean`, or one combining models in `Machines/<Name>/Machine.lean`,
and `leanto machines check` discovers them (no hand-written entry per machine):

```sh
leanto machines check                                    # routine tier
leanto machines check --tier extended --jobs 4           # + the extended tier, 4 at a time
leanto machines check Placement.Machine Placement.counter
```

It prints per machine its states, transitions, time and verdict, then a summary
that keeps the trust visible: results hold only within each machine's stated
bounds, and which machines used a symmetry reduction (`proved: <theorem>`
for a validated `provedSymmetry`, otherwise audited at run time).
Exit codes are `leanto check`'s (0/1/3, 2 on usage errors). `leanto check
<Module>` still runs every tagged machine in the named modules.

*Tiers.* `@[leanto_machine]` is routine by default;
`@[leanto_machine (tier := extended)]` is the slower tier, included only by
`--tier extended` (which includes routine). *Mutants.* A broken variant is
`@[leanto_mutant (of := deployWait) (fails := "heldDeployRestarts")]`: the run
passes only if it **fails with exactly that property** — a bare name, or
`"invariant:<name>"`, `"liveness:<name>"`, `"vacuous:<name>"`, `"stuck"` (no
settled state reachable). Passing, inconclusive, or failing differently fails
the run; an unknown `of` machine or property is an elaboration error naming it,
as is an `of` that is the mutant itself, a mutant, or a declaration not tagged
`@[leanto_machine]` (and a declaration cannot be both).

*What a machine may rest on.* Both commands refuse a machine (exit 1, the
constant named) when a constant it reaches outside `Init`/`Std`/`Lean` has
`implemented_by`, `extern`, a project `csimp` lemma or is `opaque` (the
kernel's proofs would be about other code than the search runs; `partial def`
is fine), or when its `BEq`/`Hashable`/`LawfulBEq` instances use anything but the standard
axioms (no `sorry`).
*Vacuous triggers* (in `leanto check` too, not only here). A liveness
property whose trigger holds in no visited
state fails (`trigger never reached: vacuous`) instead of passing silently;
the only escape is explicit and per-property in the Lean:
`vacuousAllowed := [("myProperty", "the reason it is intended")]` on the machine
(a reason of at least 3 words and 12 characters, one entry per property); the
`machines check` line then reads `OK (routine; vacuous allowed: myProperty)`.
For machines `leanto.toml` holds only defaults for the command, under `[defaults]`:
`tier = "extended"`, `jobs = 4` (jobs × each child's workers share one core
budget, so parallel machines do not oversubscribe).

To keep a per-machine result as a theorem, discharge the certificate once:

```lean
theorem counter_ok : counter.certified = true := by native_decide
theorem counter_invariants (s : Nat) (hr : counter.Reachable s) :
    counter.AllInvariants s :=
  counter.invariant_of_certified counter_ok hr
```

That theorem trusts the Lean compiler (`native_decide` adds the
generated `…._native.native_decide.ax_…` axiom) — unlike leanto's generated-code proofs, which
the kernel checks. A `leanto check` run is likewise evidence, not a kernel
proof, until that theorem is in your tree. The exemption in `leanto check`
is narrow: only a theorem discharging a machine certificate (or a lifting
theorem built only from those) may rest on a validated `native_decide`
axiom; an unrelated `native_decide` in a machine module still fails. Keep the step (and the state and
input types) in leanto's provable subset — no loops, generics or
first-class functions — and `leanto gen` compiles the same step the
checker runs. `Examples/RaftMachine.lean` is a real one: Raft's leader election,
wrapped in a bounded model, with election safety as an invariant.
`Examples/PaxosMachine.lean` is another: single-decree Paxos in a bounded
model (3 acceptors, 1 proposer, no timeouts), with agreement and the
proposed transition specs as invariants.

## What is trusted

The translation proofs go from your Lean, through a small core language, to a
model of each target language. They trust Lean's kernel, and the language to
behave as modeled; the project tests the generated code against Lean's answers
in all six languages to check that.

The proofs are about syntax trees of the target language, and each file is
printed from the tree that was proved. The runtime is such a tree too, in all
six languages: the functions that generated code calls are proved to give
Lean's answers.

The kernel compares each function of the file's tree with the one the proofs
are about; in Python, Ruby and Java, the classes of the values too. The theorem is about the
function your code calls. If a function isn't as the proofs say, gen writes
nothing. A file that calls another model's is proved together with it. Where
such a call can't be proved (a name there is another thing's here, say), gen
gives the calling file the function itself instead, from the same Lean.

What stays trusted, for each language:

- the model of the language, `Model.lean` (or `PyModel.lean`, `RbModel.lean`,
  `GoModel.lean`, `JavaModel.lean`, `RustModel.lean`) in its folder of
  [Leanto/Backend/](../Leanto/Backend/); the tests run programs made at random
  on the real engine and compare;
- the printer, which writes the tree as text, and the step from the tree that is written to
  the plainer one that the proofs are about (in Java it also works out which class each name stands for, and the types). Nothing in Lean reads the text: the tests have the language's own parser
  read it (for Rust `syn`, which Rust's macros use), and compare the trees;
- what the runtime is written in. TypeScript's `rt.ts` needs no more than the
  model above, but for `made` and `asked`, which remember what a function
  returned; Go's `Asked` remembers which maps were checked. That they remember
  only what was checked, or proved, to be of its type isn't proved: the models
  take it for granted, and tests try to get other values past them. Python's `rt.py`, Ruby's `rt.rb`, Java's `Rt.java`, Go's
  `rt/*.go` and Rust's `rt.rs` and `num.rs` use more of their language, so each
  has a second model (`PyRt.lean`, `RbRt.lean`, `JavaRt.lean`, `GoRt.lean`,
  `RustRt.lean`), which the tests compare with the language as well. Trusted
  there: that Python's `record` makes a class with those fields, that `refuse`
  raises, what Java's `Array` holds, what Go's `math/big`, `unicode/utf8` and
  atomics do, and its `unsafe` views of a big number's words as a string; that
  `Asked` can tell a map by its address (`weak`, `unsafe`) and a check by its
  code's (`reflect`); that `bad_map` (Ruby's `map_of`, Java's `badMap`) marks a map's node as checked only if
  all in it passed, and that the mark's text, which names each type and the file that has its class, tells the types apart; and what Rust's `num-bigint` and `Arc`
  do; of the errors nothing else is said, nor of a value that is too long (2^31
  or more in Java, 2^60 or more in Go, 2^63 or more in Rust);
- that freeing a value ends and changes no answer, which in Rust includes leanto's own
  code for it: the `impl Drop` of each type that is made of itself, the lists of
  parts that it takes apart, and the functions of `rt.rs` that only it calls.
  No
  theorem is about what it does; tests free values a million deep, shared parts
  included;
- the declarations of types in TypeScript, Rust and Go, and Python's `type`
  lines and annotations. gen checks only that they are declarations, not what
  they say; that is left to the compiler or type checker;
- the files around the code, which hold no logic: Rust's `lib.rs` and
  `Cargo.toml`, `go.mod`, Python's `__init__.py`, Ruby's signatures. gen writes
  them, or refuses if a used model's differ from what it writes;
- that an entry of the gen cache was written by a gen that proved it. gen writes
  the text that it makes, never the cache's, and proves again if they differ.
  `leanto verify` proves everything again;
- the compiler or engine that runs the code, and Lean's kernel, which
  `leanto verify --independent` has two others check.

Three examples of what that leaves to you:

- `split(10000n, 3n)` gives what Lean's `split 10000 3` does: that is proved. That `split` is the right way to share a bill isn't, unless
  a spec of yours says what is right (`--proofs`): the function's comment lists the specs, and which of them are proved.
- In Python, `m.val = -5` on a node of a `Map` that a function has checked isn't seen by the next one (below). The theorem is about values
  of the type, and that map is none any more.
- `Array.prototype.map = …`, a subclass of `int`, or a field set by reflection makes the language another one than the model is of.

The theorem is about calls that finish within the engine's limits. Recursion
that isn't a loop can overflow the stack when it goes deep, and strings and
big integers have a largest size. Such a call returns nothing wrong: it fails.
In TypeScript, Python, Ruby and Java a stack overflow is an error that you can
catch. In Go and Rust it ends the whole process, and neither `recover` nor
`catch_unwind` stops that, so limit what a user can pass to such a function.
Its comment in the generated code says so and names the argument to limit, and
`gen` prints the same as a note.

A value of a type made of itself is as deep as whoever built it made it. Besides
the functions that go through it, so does the check of an argument in Go, and in
TypeScript where the type is inside of a list or another type of its own (its own
fields are checked by a loop). In every language, so does the conversion of an
argument or a result whose type holds a list. Rust frees values in a loop, but for a
few types with a parameter, where every constructor holds a value and leanto has none
to leave in its place: two such types made of each other, or one made of itself through
a pair or an option. gen says so of a function that these reach. A TypeScript object
that has itself inside of it is no value of such a type, and its check doesn't end.

The theorem also takes for granted that arguments are of the declared types, that a
function you pass in returns what the Lean one does, and that nothing has
replaced the language's own functions.

An exported function checks its arguments, and refuses one that isn't of its
type: with an error in TypeScript, Python, Ruby and Java, and a panic in Go,
where the compiler leaves only a few values to look for (an enum that is none of
its constants, an interface that is nil, a string that isn't UTF-8, a rune that
is no character). Rust's compiler leaves none. That a right argument gets
through is proved; that every wrong one is refused is tested. Not looked at: the
order and the sizes in a `Map` or `Set` that you built yourself, instead of getting
it from a generated function, the elements of Go's `rt.Chars`, and a Go function that is nil.
In Python, Ruby and Java also not looked at: most of what a parameter stands for in a type of yours that
is made of itself and used at two types (a `Tree Nat` and a `Tree String`). In a module that uses both, a
function often checks the key at the top of a tree that it is given, where that takes no walk, but don't count on
it: it depends on the key's type and on the fields around it. Keys further down are let through, and so are those
of trees in an array.

Nor does a check look at a proof in a structure (`n : Nat`, `le : n ≤ 100`; `Leanto.Nat53`): a host can build a value that breaks it, and
what is proved with it isn't so of that value. With `--proofs` the function's comment says `not checked at the call`.

A check goes through the whole argument, except for what is known to be right:

- TypeScript doesn't check again what a generated function returned, if you pass
  it back as it is, or as the `state` it returned beside something else. A copy
  (`{ ...s }`), a value that you built, and an array that is a Lean list or `Array`
  are checked at every call. (A Lean pair is an array of two in TypeScript: one that
  is inside of what a function returned can be known, as a record is.)
- Go checks a map of 64 entries or more once. After an insertion it checks
  only the new nodes. Python, Ruby and Java do so for a map of any size (in Ruby, not for
  nodes that you froze: those are checked at every call).

So don't change a value in place after passing it in or getting it back: the
change isn't seen. In TypeScript it throws: an object that such a function returns as known is frozen, with all that is in it, and so is an
object of yours that ends up in it. (A getter on an object of yours can still give another value than it gave the check.) (Strict mode, which every module is in, throws at such a change.) To make a `Map` or a `Set`, export a function that calls
`Map.ofList` or `Set.ofList`, instead of building the nodes yourself. Two maps with the
same entries can have different nodes, and then the language's `==` says that they differ.
To read one, export what you need of it too: `m.toList` gives the host an array of pairs in the keys' order, and
`s.toList` one of the elements.

Both languages also export the functions without their checks, as `<name>Core`
(Go only for those that check). It is what another model's code calls, and its
lists are linked lists. You need it only for large values that are checked at every call, such as
long lists in Go, or arrays of states. There, a value whose parts are shared is
gone through once for each way to them.

In Python, Ruby and Java a record or a variant checks its fields when it is made,
with what is in their lists. A field whose type is the type's parameter
(`value : α`) is looked at by the functions that take the object: the class
doesn't know what `α` is. If generated code makes objects of that type too, as
a loop does, the elements are looked at by the functions that you pass one to.
So a function that takes a state with a long list and gives the next one goes
through that list at every call: a Raft step in Python takes 3 µs with an empty
log, and 170 µs with one of 10,000 entries.

In Go and Ruby, code of yours that changes a slice or an `Array` after passing it
in, after making a record with it, or after getting it back, isn't covered: it is
kept as it is, not copied. In Ruby, `freeze` it if other code can reach it.

The boundary is proved too. An exported function whose signature holds a
list keeps core types inside (under `<Name>Core` / `<name>Core`), and gen
writes, in Lean, its host twin: the same function over arrays, with a twin
of each of your types that holds a list (arrays for lists) and the
conversions between them. The twins are translated and proved with the
rest, and the public function calls its twin. The proofs include the step
at each end in Java, which copies a `List` argument into an `Rt.Array`
(`Rt.Array.copyOf`, no copy for an `Rt.Array`), and in Rust, which moves a
`Vec` into an `rt::Array` and back (`rt::Array::from`, `rt::into_vec`).
`Map`/`Set`
values keep their runtime types, and lists inside map keys or values are
not converted. An exported function may take function parameters of one or two arguments (callbacks) and only call them (or pass them on unchanged to a definition that only calls them); the host's function must be pure, total and deterministic, and it is called as often as Lean calls it, but for a result that is read on some paths only, or never (`let y := f b; a == 3 && y == 4`), for the same call made twice by way of helpers or under two names (`g f a + g f a`, `let c := a; f a + f c`), where an operator or a `Decidable` instance of your own makes the calls, for a call in a pair that is compared or in `min` and `max`, and for the order of two calls in `s ≤ t` of strings: there the generated code can make more or fewer calls than Lean, or make them in another order; what it returns is checked (a value of the wrong type is an error, not an answer), and the proofs hold for any host function that agrees with the Lean one. Its arguments and result must be numbers, characters, strings or booleans. Storing, returning or partly applying a callback, or giving it a list, array, map, set or twin type, is refused; a function with a callback is left out of the schema, with a note.
