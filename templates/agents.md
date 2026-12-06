## Lean rules ({{dir}}/, leanto)

Business rules live in Lean in `{{dir}}/` and are translated to
{{lang_name}} in `{{out}}/` by [leanto](https://github.com/jordw/leanto).

- Never edit `{{out}}/`: it is generated. Change the Lean, then run
  `{{gen}}` and commit the Lean and the regenerated code together. CI
  regenerates it and fails if it differs. (`{{gen}}` builds the rules
  only, so a proof you are still fixing does not block it.)
- The rules are in `{{dir}}/{{name}}.lean` (and modules under
  `{{dir}}/{{name}}/`, imported from it). Mark what the app calls with
  `@[leanto]`; helpers it uses are generated too, as private code.
- Promises about the rules are `def … : Prop` in `{{dir}}/Specs/` (in a
  `Spec` namespace), each proved by a theorem of that type in
  `{{dir}}/Proofs/`. `{{check}}` must pass: no `sorry`, no new `axiom`.
  When you change a rule, keep its promises and fix the proofs; change a
  promise only when the requirement changed, and say so.
- Expected values in host tests come from Lean, not from you:
  `{{eval}} '<expr>' [<arg.json>...]` prints the value of `<expr>`
  (`{{name}}`'s namespace open), applied to arguments read from JSON
  files, as JSON the generated decoders read.
- `lake build` in `{{dir}}/` reports, at the line, anything leanto cannot
  translate (no `Float`, `IO` or `partial def`;
  https://github.com/jordw/leanto/blob/main/docs/limitations.md). Rewrite
  that code; do not work around it in {{lang_name}}.
- `{{dir}}/lean-toolchain` pins the Lean version leanto supports; do not
  change it, or leanto's version in `{{dir}}/lakefile.toml`, unless asked.
- In {{lang_name}}: {{lang_notes}}
