# Proposal: an opt-in "API JSON" codec

Status: accepted (2026-12-10; proposed 2026-12-06); implemented for all six
languages behind `--json api`. From the TypeScript sample's
friction log (`FRICTION.md` #4): the generated codecs suit persistence but
not a public API.

## The problem

Every generated codec reads and writes one encoding (docs/design.md §3.5,
Leanto/Json.lean), chosen to be exact, canonical and the same in all six
languages:

| Lean | Today |
|---|---|
| `Nat`, `Int`, `UInt8`…`UInt64` | a string of decimal digits, `"250"` |
| `Nat53`, `Int53` | a JSON number, `250` |
| `Std.HashMap κ ν` | `[[key, value], …]`, sorted by the key's JSON text |
| `Std.HashSet α` | `[elem, …]`, sorted |

That is right for state a program saves and loads back: no number loses
precision in any parser, any key type works, and equal values give equal
text. It is wrong for an API that people and other tools call. A client
expects `{"capacity": 4}`, not `{"capacity": "4"}`, and
`{"rooms": {"r1": …}}`, not `{"rooms": [["r1", …]]}`. The sample wrote
its own wire layer for events and effects (`src/wire.ts`) for this reason.

## Proposal

A second, opt-in encoding, **API JSON**, generated next to the canonical
one, never instead of it:

- `leanto gen … --json api` adds `<T>ApiCodec` (TS), `<t>_api_codec`
  (Ruby, Python), `<T>ApiCodec()` (Go, Java, Rust) for each public type.
  The canonical codecs stay as they are, so saved state keeps its format.
- It differs from the canonical encoding in two places only:

| Lean | API JSON |
|---|---|
| `UInt8`, `UInt16`, `UInt32` | a JSON number (every value is below 2⁵³) |
| `Nat53`, `Int53` | a JSON number (as today) |
| `Nat`, `Int`, `UInt64` | a string of decimal digits (as today) |
| `Std.HashMap String ν` | an object, `{"key": value, …}`, keys sorted |
| other maps, sets, everything else | as today |

- The Lean side gets the same mode (`Leanto.EncodeJson` with an `api`
  flag, or a class `EncodeApiJson` derived alike), so conformance vectors
  (`tests/vectors/ApiCodecs.lean`) say what every language must write and
  accept, character for character, as `tests/vectors/Codecs.lean` does today.

### What it deliberately does not do

- **No "number when it fits" for `Nat`.** Writing `4` for a small `Nat` and
  `"18446744073709551616"` for a large one makes a field's JSON type depend
  on its value: a client's schema (or TypeScript type) would be
  `number | string`, and code tested on small values breaks on the first
  large one. A field's JSON type must follow from its Lean type alone. A
  number that is a JSON number is declared `Nat53`/`Int53` in Lean, which
  is what docs/guide.md ("Numbers") now recommends for ids, counts and times
  anyway: the API mode and that advice reinforce each other.
- **No objects for non-string keys.** JSON object keys are strings. A map
  keyed by `Nat53` could be `{"7": …}`, but then `"07"` and `"7"` are
  different keys in JSON and the same in Lean, and decoders must parse and
  canonicalise keys. Left as an open question (below), not in the first
  version.
- **No renaming.** Field names stay Lean's (camelCase in TS and the JSON).
  `snake_case` JSON, `@[json_name]` overrides and OpenAPI/JSON Schema output
  are separate proposals; a schema generator would fit naturally on top of
  this one, since every field's JSON type is fixed by its Lean type.

### Decoding rules (the same in six languages)

The hard part of "the same in all six languages" is what decoders accept,
since parsers differ:

- **Numbers.** Accept any JSON number whose value is an integer in the
  type's range: `4`, `4.0` and `4e0` all decode to `4`. JavaScript cannot
  tell them apart after `JSON.parse`, so the other languages must accept
  the same (Python's `4.0` is a `float`, Go and Java see the literal).
  Reject fractions, out-of-range values and, in the languages that can see
  them, integers past 2⁵³ that JavaScript would have rounded (`2**53 + 1`
  must not decode to `2**53` in one language and fail in another: decoders
  reject anything above 2⁵³ − 1 for `Nat53`/`Int53`, as `rt.n53Codec` does).
- **Duplicate keys** in an object (a structure or a string-keyed map): the
  last one wins, as `JSON.parse` does and as Python, Go and serde already
  do; Java's parser is configured to match, and Ruby's is passed
  `allow_duplicate_key: true` (the json gem warns on a repeated key from
  2.13 and refuses it in 3.0 unless told to keep the last value).
- **Unknown fields** are treated as the canonical decoders treat them.

## Trade-offs

For:
- A public API without a hand-written wire layer: the sample's
  `src/wire.ts` would shrink to validation that Lean cannot express.
- Opt-in and additive: no change for existing users, saved state or the
  canonical vectors.
- Pairs with `Nat53`: the friendly encoding exactly where values are
  bounded, the exact one where they are not.
- Go: with the API encoding, generated structs could carry `encoding/json`
  tags that agree with the codec (the Go host work adding those tags would
  then have one encoding to match, not two).

Against:
- Two encodings per type: twice the codec code generated, and a second set
  of vectors and tests in six languages. The canonical codecs' tests run as
  they do; the API ones need their own, which is most of the cost.
- Users must choose per use: state in canonical JSON, API in API JSON. A
  value written in one and read with the other fails loudly (a string where
  a number is expected), not silently, which is the right failure, but it
  is one more thing to get right.
- `Nat` fields still come out as strings, which some API clients will find
  surprising; the answer (declare it `Nat53`) is a Lean change, not a flag.
- Object keys sorted for canonical text cost a sort per encode, as the
  pairs do today.

## Open questions (decided 2026-12-10)

- **Maps keyed by `Nat53`/`Int53`/enums as objects: out of the first
  version.** They stay canonical pairs. A key's JSON text would need a
  canonical form (no leading zeros, no `-0`) that every decoder checks, and
  nothing asked for it yet. Revisit as its own proposal once a host needs it.
- **One flag for the whole run: `leanto gen … --json api`.** Both codecs are
  generated side by side, so a per-type attribute buys nothing the flag does
  not. `--json` takes `api` only; without it the output is unchanged.

## Design (as built, 2026-12-10)

The decisions the implementation rests on. Where a backend cannot follow a
rule, its section says so and refuses (below).

**Lean.** Two classes beside the canonical ones, not parameters of them, so
no existing instance or signature changes:
`Leanto.EncodeApiJson α` (`encodeApiJson`, `nullable`) and
`Leanto.DecodeApiJson α` (`decodeApiJson`, `nullable`). `deriving
Leanto.EncodeApiJson, Leanto.DecodeApiJson` derives them with the same
handler code as the canonical pair, parameterised by the class and the
names of the leaf functions. Leaves that have one encoding in both modes
(`Nat`, `Int`, `UInt64`, `Float`, `Bool`, `String`, `Char`, `Unit`, `Fin`,
`Int8`..`ISize`, `Nat53`'s container-free forms) reuse the canonical
instance; the containers (`List`, `Array`, `Option`, `Except`, `×`,
`Subtype`, `Vector`, the four collections) and the API leaves are
instances of their own. `Std.HashMap κ ν` is an array of pairs for any κ
except `String`, which is an object (a more specific instance, declared
after the general one).

**The API number rule** is exact, not "what the host's parser reads". A
`JsonNumber` is `mantissa / 10^exponent`; it is an integer when the
division is exact, and then it is checked against the type's range.
`Nat53`/`Int53` reject anything with magnitude above 2^53 − 1. This is the
only rule that the six parsers can all decide the same way, and only where
a parser keeps the literal (see the languages below).

**Duplicate keys.** Lean's `Json.parse` rejects them, so the API decoders
read text with `Leanto.ApiParse.parseLast`, a copy of Lean's parser that keeps
the last value of a repeated key (`Json.parse` rejects it). Every object in
the text, not only structures and string-keyed maps, takes the last value:
the API decoders have no duplicate-key error at all.

**Keys.** A `HashMap String` object's keys are sorted by code point (Lean's
`String` order), not by UTF-16 code unit, which JavaScript's default sort
uses; the TypeScript encoder sorts by code point.

**Flag.** `leanto gen <M> --to <lang> --json api` (in each language's
options, where `--no-codecs` is). The API codecs are generated after the
canonical ones: `<T>ApiCodec` etc. Without the flag the output is
byte-identical to before.

**Vectors.** tests/vectors/ApiCodecs.lean writes the values of the API
encoding (`encodeApiJson`) of the same fixture types as Codecs.lean, plus
decoder cases `{ "kind", "json", "ok", "value"|"error" }`: each language
checks what it decodes from `json` (equal to the Lean value, or the error
word for word) and that its encoder writes the same text.

## Plan (accepted)

1. Lean: the API mode of `EncodeJson` (and `JsonDecode`), with tests in
   `tests/lean/`.
2. `tests/vectors/ApiCodecs.lean`: the cases of `Codecs.lean` that differ
   (UInt8–32 fields, string-keyed maps) plus decoder rejections (`4.5`,
   2⁵³, a duplicate key).
3. Each backend's codec generator behind `--json api`, one language per
   step, with that language's `apicodec` test replaying the vectors.
4. docs/typescript.md and the guide: when to use which.
