---
section: Added
---
- `leanto eval <Module> <expr> [<file.json>|-]...` (and `bin/logic eval`,
  `npm run -s logic:eval --`): the value of a Lean expression, applied to
  arguments decoded from JSON files, printed as JSON in the generated
  codecs' format, so a host's golden tests get their expected values from
  Lean without a hand-written Lean program. It derives
  `Leanto.EncodeJson`/`DecodeJson` for the module's `@[leanto]` types that
  have none. `Leanto.Nat53` and `Int53` get the `DecodeJson` instance they
  lacked (a JSON integer in range, as the generated decoders read them).
  Guide: "Golden tests" (tests/init/run.sh, against the generated
  TypeScript, Ruby and Java).
