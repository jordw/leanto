# Differential fuzzing: findings (2026-12-05)

Harness: `bin/fuzz` (tests/fuzz/README.md). Lean generates every input and
computes every expected output (tests/fuzz/Gen.lean evaluating
`Fixtures.Fuzz`); each language runs the same inputs through its generated
code (`tests/<lang>/gen`) and runtime, and the outputs are diffed.

**Campaign:** seeds 1000–1013, 3000 cases each, sizes 0–30: **42,000 cases ×
6 languages** (`bin/fuzz --seed 1000 --count 3000 --time 900`), plus seeds
3 and 100 while building the harness, a per-language depth sweep (100 to
100,000 levels) and the fixed seed bin/test runs (`--seed 1 --count 480`).

**Agrees with Lean everywhere** (no divergence in any language over the
campaign): `Nat`/`Int` arithmetic, shifts, bitwise ops, powers, `repr`,
truncating subtraction and `Int` `/` `%` `ediv` `emod` `bmod` around
2^31/32/53/63/64/128 and beyond; `UInt8/16/32/64` wrapping, shifts,
complement, negation, `ofNat`/`toNat` and conversions between widths;
nested `Option`/`Except` (values, `bind`, `map`, boxing of `Option (Option
_)`, `Option Unit`); `Char` predicates, case mapping, `Char.ofNat` on
surrogates and out-of-range values; `List`/`Array` operations at indexes 0,
len−1, len, len+1 and 2^31…2^64+1; `HashMap`/`HashSet` with structure and
pair keys (insert/erase/alter/insertIfNew, encoded sorted); the aliasing
machine (arrays, lists, strings, maps kept, captured, self-appended); every
`Fixtures.Strs` operation; `Fixtures.Cases` (`toNat?`, `toInt?`, `Nat53`,
`Int53`, `Fin`, `alias.*`); `Fixtures.StrPos` and `String` functions except
FZ-04; codec round trips of every field kind; and the verdict on malformed
JSON (whitespace, reordered and unknown fields, big and odd numbers, `"007"`,
`"-0"`, `"256"` for `UInt8`, JSON numbers for `Nat`, missing fields, wrong
types, escapes, lone high surrogates, truncation, garbage, single quotes,
`Option`/`Except`/pair/map/set/`Char`/enum/union forms) except as below.

Every finding has a one-line repro; `bin/fuzz --case <id> --lang <lang>`
replays it (the case is a function of its id). Each open finding is listed
in tests/fuzz/expected.tsv so the fixed-seed run in bin/test stays green
and its probe stays in place; delete the line with the fix.

| id | backend | owner | what | severity |
|---|---|---|---|---|
| FZ-01 | all six | dusty-panda (shared core / codec spec) | duplicate object keys accepted (Lean rejects) | low (spec gap) |
| FZ-02 | all six | dusty-panda | `Except` with both `ok` and `error` accepted as `ok` | low (spec gap) |
| FZ-03 | all six | dusty-panda | field named `get?` is `"get?"` in `Leanto.EncodeJson`, `"get_"` in generated codecs | medium (interop); **fixed** 2026-12-05 (TS audit #2: codecs use Lean's names, all six) |
| FZ-04 | TS | early-rabbit | U+FEFF dropped: `TextDecoder` strips it as a BOM → wrong `String` results and a crash | high (silent wrong output); **fixed** 2026-12-05 (`ignoreBOM: true`) |
| FZ-05 | TS | early-rabbit | decoding ≥ ~4000-deep value: `RangeError` (crash), not `DecodeError` | medium; **fixed** 2026-12-05 (TS audit #9; the fuzz driver's own `JSON.stringify` was the last overflow) |
| FZ-06 | Ruby | kind-horse | invalid escapes (`\x41`, `\U0041`, stray `\`) accepted | medium, **fixed 2026-12-05** |
| FZ-07 | Ruby | kind-horse | lone low surrogate: `ArgumentError` crash; high surrogate + non-low accepted | medium, **fixed 2026-12-05** |
| FZ-08 | Ruby | kind-horse | decoding ≥ ~3000-deep value: `SystemStackError` (crash) | medium, **fixed 2026-12-05** (the Ruby audit: deep JSON is a `DecodeError`, up to 10,000 levels) |
| FZ-09 | Python | bold-sparrow | non-tail recursion over a ≥1000-deep tree: `RecursionError` (Lean: fine) | high (Lean program fails); **fixed** 2026-12-05 |
| FZ-10 | Python | bold-sparrow | JSON ≥ ~10,000 deep: `RecursionError` from `json.loads` (crash) | medium; **fixed** 2026-12-05 |
| FZ-11 | Java | coral-yak | decoding ≥ ~8000-deep value: `StackOverflowError` (crash) | medium; **fixed 2026-12-05** by the Java audit's J1: decoding stops at 512 levels with a `DecodeError` |
| FZ-12 | Rust | rapid-wren | decoding deep values is quadratic (10k: 6 s, 20k: 26 s) then aborts on stack overflow | high (process abort, DoS); **fixed 2026-12-05** by the Java audit's J1: decoding stops at 512 levels with a `DecodeError` |
| FZ-13 | Go | plain-toad | decoding deep values is quadratic (100k-deep: 11 s) — **fixed** (audit/go G3) | low (perf) |
| FZ-14 | Rust | rapid-wren | generated code not clippy-clean (`question_mark`, `manual_ok`, `map_identity`) | low (bin/test would fail) |

Depth thresholds (from the sweep; `.` = agrees with Lean, `C` = crash, `X`
= process died, `T` = over 30 s). Lean itself handles every depth here.

| | echoTree (decode+encode) | treeSummary (decode + recursion) | 2 levels of junk `[[…]]` in an ignored field |
|---|---|---|---|
| ts | ok ≤3000, C ≥4000 | ok ≤3000, C ≥4000 | ok ≤100,000 |
| rb | ok ≤2000, C ≥3000 | ok ≤2000, C ≥3000 | ok ≤50,000, C 100,000 |
| py | ok ≤8000, C ≥10,000 | ok ≤900, **C ≥1000** | ok ≤8000, C ≥10,000 |
| java | ok ≤5000, C ≥8000 | ok ≤5000, C ≥8000 | ok ≤10,000 (arrays), C ≥20,000 |
| go | ok ≤100,000 (11 s) | ok ≤100,000 (12 s) | ok ≤100,000 |
| rs | ok ≤10,000 (6 s), X 20,000 (26 s), T ≥50,000 | same | ok ≤20,000, X ≥50,000 |

(Rust measured in the `test` profile, opt-level 1, as bin/test builds it;
in the plain debug profile it already aborted at depth 4152.)

## Shared core / codec spec (dusty-panda)

### FZ-01 Duplicate object keys are accepted by every language

`Lean.Json.parse` rejects an object with a repeated key ("duplicate object
key"); all six decoders accept it and keep one of the values (`JSON.parse`
semantics: the last). docs/design.md §3.5 says decoders reject duplicate
*map* keys but says nothing of object members. Either reject (as Lean's
parser does; the safer choice for a validating decoder, since two parsers
picking different duplicates is a classic smuggling bug) or write the
JSON.parse rule into §3.5 and the fuzzer's reference decoder.

    repro: bin/fuzz --case bad:14057074644186251170:2 --lang ts   (any language)
    input: {"a":[],…,"tree":{"tag":"leaf","tag":"leaf"},…}  → Lean: reject; all six: ok

### FZ-02 `Except` with both `ok` and `error` decodes as `ok`

`{"ok":"1","error":"x"}` for an `Except String Nat` is accepted by all six
(as `.ok 1`); the reference decoder rejects it (exactly one key). Not
covered by §3.5; decide and document.

    repro: bin/fuzz --case bad:16606839219978939772:9 --lang go   (any language)

### FZ-03 Field names that are not identifiers: Lean and generated codecs disagree

A structure field named `get?` (or `head?`, `toNat?`, …: common in Lean)
is written `"get?"` by `Leanto.EncodeJson` (derived, Leanto/Json.lean) but
`"get_"` by every generated codec, which also require `"get_"` when
decoding. JSON written by Lean is rejected by the generated code ("missing
field") and vice versa. §3.5 says objects are "keyed by Lean field names";
the escaping of `tag` to `tag_` is documented, this one is not. Found by the
first fuzz run (the probes' output types had such fields; they were renamed
to keep the probes useful).

    repro: a @[leanto] structure with a field `get? : Option Nat`; compare
    Leanto.encodeJson with the generated TS encoder: {"get?":null} vs {"get_":null}

## TypeScript (early-rabbit)

### FZ-04 U+FEFF disappears: `TextDecoder` strips it as a byte-order mark

runtime/ts/runtime.ts:131 creates `new TextDecoder()`, whose default
(`ignoreBOM: false`) **removes a leading U+FEFF** from the decoded text.
Wherever the runtime decodes UTF-8 bytes that start with EF BB BF (a
character read at a byte offset, a slice, an extract), the character
vanishes: `String.back "&﻿"` returns `""` (not even one code point:
an invalid `Char`), `String.Pos.Raw.get` at the offset of a U+FEFF
returns `""`, `extract`/`sliceTo` lose a leading U+FEFF, and
`splitArray` on text containing one throws `TypeError: Cannot convert
undefined to a BigInt`. Silent wrong output on ordinary text (U+FEFF
appears in pasted and Windows-sourced strings). Fix:
`new TextDecoder("utf-8", { ignoreBOM: true })`. All 22 TS string/position
failures of the campaign contain U+FEFF; none without it.

    repro: bin/fuzz --case str:10549608718780838988:0 --lang ts
      input  {"s":"&﻿",…}   lean back="﻿"   ts back=""
    repro: bin/fuzz --case pos:7142333349972319637:6 --lang ts   (to= / ext= lose the U+FEFF)
    repro: bin/fuzz --case pos:3340394831342087214:28 --lang ts  (crash)
      input  {"op":"splitArray","s":"XP㜄q﻿qéǾ퟿😀} 𠀀𐀀8","p":"ẞı_","r":"","n":"35"}
      lean   1 [XP㜄q﻿qéǾ퟿😀} 𠀀𐀀8] legacy=[…]   ts  TypeError: Cannot convert undefined to a BigInt

### FZ-05 Deep values overflow the stack while decoding

A tree 4000 levels deep (`{"t":{"tag":"node","l":{"tag":"leaf"},"v":"…","r":{…}}}`)
throws `RangeError: Maximum call stack size exceeded` in the generated
decoder: a crash, not a `DecodeError`, on input any client can send. Lean
decodes and processes it. (Junk nesting in an ignored field is fine: it is
only `JSON.parse`.) Either decode without recursion or turn the overflow
into a `DecodeError` with a documented depth limit.

    repro: bin/fuzz --case deep:1250133617996546232:29 --lang ts   (depth 4241)

## Ruby (kind-horse)

### FZ-06 Invalid escapes are accepted

**Fixed (2026-12-05):** `parse_json` checks every escape before parsing (`Leanto::Rt.check_escapes`).

The Ruby JSON parser accepts escapes RFC 8259 forbids: `"\x41"` decodes to
`"x41"`, `"\U0041"` to `"U0041"`, and a stray backslash inserted before
another character is taken literally. Lean (and the other five) reject the
text. Validate escapes (or pre-scan) before `JSON.parse`.

    repro: bin/fuzz --case bad:274758474516381080:6 --lang rb    ("\x41")
    repro: bin/fuzz --case bad:6122983124290008787:19 --lang rb  ("\U0041")
    repro: bin/fuzz --case bad:10840129327956437032:4 --lang rb  (inserted \)

### FZ-07 Surrogate escapes: a crash and an acceptance

**Fixed (2026-12-05):** the same check rejects any unpaired surrogate escape (a `DecodeError` at `$`).

`"a\udc00"` (a lone *low* surrogate) makes `JSON.parse` produce an invalid
UTF-8 string, and decoding then raises `ArgumentError: invalid byte
sequence in UTF-8`: a crash instead of a `DecodeError` (§3.5: "a lone
surrogate is rejected"; Ruby already rejects a lone *high* one, as §3.5
notes). `"\ud83dA"` (a high surrogate followed by a non-surrogate) is
accepted; Lean and the others reject it.

    repro: bin/fuzz --case bad:12977928833305112747:21 --lang rb   (crash)
    repro: bin/fuzz --case bad:5567332232196942360:28 --lang rb    (accepted)

### FZ-08 Deep values: `SystemStackError`

**Fixed (2026-12-05)** with audit/rb #6: parsing stops at 10,000 levels, and a decoder that runs out of stack raises `DecodeError` (Ruby decodes about 900-3,000 levels; docs/limitations.md).

Decoding a tree ≥3000 levels deep raises `SystemStackError` (crash), and
`JSON.parse` itself fails on 100,000 levels of `[` in an ignored field.

    repro: bin/fuzz --case deep:8831092582738588531:26 --lang rb   (depth 3020)

## Python (bold-sparrow)

### FZ-09 Non-tail recursion fails at depth 1000

**Fixed (2026-12-05):** the runtime raises the recursion limit to 200,000
when generated code is imported (never lowers it); Python frames live on the
heap since 3.11. A host-built tree 50,000 deep gives Lean's answer
(tests/py/semantics_test.py). Recursion that passes through C (a generator
inside `tuple(...)`) still has CPython's C limit; moving recursion off the
stack (golden-panda) removes it.

`Tree.size`/`Tree.sum` (plain structural recursion, `Fixtures/Fuzz.lean`,
`treeSummary`) raise `RecursionError` on a tree 1000 levels deep: Python's
default recursion limit. Lean runs it (as do TS and Ruby to ~3000, Java to
~5000, Go and Rust further). This is a Lean program giving no answer, not
just a malformed input: 623 of the campaign's 42,000 cases. Options: the
`Leanto/Unrecurse.lean` treatment for these functions in Python, or raise
the recursion limit (and thread stack size) in the runtime, documented.

    repro: bin/fuzz --case deep:13901101779169785203:7 --lang py   (depth 1108)

### FZ-10 Deep JSON: `RecursionError` from `json.loads`

**Fixed (2026-12-05, audit/py F6):** past `json`'s C recursion the runtime
parses and writes iteratively; nesting past the codecs' depth is a
`DecodeError` ("nested too deeply").

≥10,000 levels of nesting (a deep tree, or junk in an ignored field) make
`json.loads` raise `RecursionError` ("maximum recursion depth exceeded while
decoding a JSON array"), which the codec does not turn into a
`DecodeError`.

    repro: bin/fuzz --case bad:5245256558081669296:14 --lang py

## Java (coral-yak)

### FZ-11 Deep values: `StackOverflowError`

Decoding a tree ≥8000 levels deep, or ≥10,000–20,000 levels of junk in an
ignored field (`JsonValue.parse`), throws `StackOverflowError`, an `Error`
that ordinary `catch (Exception e)` handlers in a host app do not catch.

    repro: bin/fuzz --case deep:15485983152101121377:23 --lang java
    repro: bin/fuzz --case bad:14888656227843164861:25 --lang java

## Rust (rapid-wren)

### FZ-12 Deep values: quadratic decoding, then a process abort

Decoding a 10,000-deep tree takes 6 s and 20,000 takes 26 s (Lean:
milliseconds), then the process **aborts** ("thread 'main' has overflowed
its stack"): a stack overflow cannot be caught, so one request kills a
server. 50,000 levels of `[` in an ignored field abort too. The quadratic
part: rt.rs builds the JSON path of every value eagerly
(`key_path`: `format!("{path}.{key}")`, runtime/rs/rt.rs:1966, and
`format!("{path}[{i}]")`), so depth d costs O(d²) bytes. Build paths lazily
(only on error), and bound recursion (a depth limit giving a
`DecodeError`).

    repro: bin/fuzz --case bad:14888656227843164861:25 --lang rs
    repro: bin/fuzz --kinds deep --lang rs --count 400

### FZ-14 Generated code that clippy rejects

`cargo clippy -D warnings` (bin/test) fails on code generated from three
ordinary Lean shapes:

    def flatten (o : Option (Option Nat)) : Option Nat :=
      match o with | some (some n) => some n | _ => none   -- clippy::question_mark
    match e with | .ok v => some v | .error _ => none      -- clippy::manual_ok (e : Except _ _)
    (s.find? c).map (·.offset.byteIdx)                     -- clippy::map_identity

Fixtures/Fuzz.lean is written around them (see its `flatten`, `eOpt`,
`findC`); revert those three to reproduce.

## Go (plain-toad)

### FZ-13 Deep values: quadratic decoding

No crash at any depth tried (Go's stacks grow), but 100,000 levels take
11–12 s, for the same reason as FZ-12: `rt/json.go:472` builds
`path + "." + key` at every level. Build the path only on error.

    repro: bin/fuzz --kinds deep --lang go  (or a 100,000-deep tree by hand)

**Fixed** (audit/go G3, 2026-12-05): decoders take a `*rt.Path`, a link to
the parent rendered only when decoding fails. tests/go `TestDeepNesting`
decodes a tree 100,000 JSON levels deep in about 0.3 s; nesting beyond
`rt.MaxJSONDepth` (100,000) is a `DecodeError`.

## Notes on the harness itself

- Lean's verdict on malformed JSON is `Lean.Json.parse` plus the §3.5 rules
  (tests/fuzz/Gen.lean, `RefDec`); it agrees with RFC 8259 on every
  mutation tried. Lone surrogate escapes, which `Lean.Json.parse` turns
  into U+FFFD, are checked on the text, per §3.5.
- `deep` cases accept a `DecodeError` (a depth limit is legitimate); only
  crashes and wrong output count.
- Go renames a function that collides with a type (`treeStats` next to
  `TreeStats` became `TreeStats2`): correct, but a surprising public name;
  the probe was renamed `treeSummary`.
