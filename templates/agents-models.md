## Lean rules ({{dir}}/, leanto)

Business rules live in Lean in `{{dir}}/` as **models** — one folder per
model (`{{dir}}/<Model>/Api.lean`, `Spec.lean`, `Proof.lean`, committed
`schema.json`) — and are translated by [leanto](https://github.com/jordw/leanto)
into {{lang_name}} in `{{out}}/`. The full workflow is in the installed
skill: `.agents/skills/leanto/SKILL.md` (`.claude/skills/leanto/SKILL.md`
mirrors it), with the Lean that translates and proves well in `lean.md`
beside it. Read both before changing a rule or a spec.

- The order: rules, then `{{lint}}` until it is clean (seconds, no proofs),
  then specs, which a person approves, then proofs, then `{{gen}}`.
  `{{api}}` prints the import, types and signatures to call.

- Never edit `{{out}}/` or a model's `schema.json`: they are generated.
  Change the Lean and run `{{gen}}` (which is `leanto models update`:
  builds, checks every proof, and regenerates with `--require-spec=all`
  by default), and commit the Lean and the regenerated output together.
  `{{check}}` (`leanto models check`) verifies the same to a scratch
  folder and fails if a proof is broken, a schema or the generated code
  is stale, or an export is outside its model's namespace; it does not
  run machines — `{{machines}}` does (`leanto machines check`, routine
  tier by default). While a proof
  is being repaired, `{{gen_dev}}` regenerates from the rules only so
  host work can continue — finish with `{{gen}}`.
- A model's public API is its Api.lean's `@[leanto]` declarations, in
  namespace `<prefix>.<Model>`; its specs are `def … : Prop` in
  `<Model>/Spec.lean`, each proved in `<Model>/Proof.lean`. Lowering a
  model's require-spec in `leanto.toml` needs a reason.
- A new model: `{{model_new}} <Name>` (writes the
  four files, its lakefile entry, and generates it).
- Expected values in host tests come from Lean, not from you:
  `{{eval}} '<expr>' [<arg.json>...]` prints the value of `<expr>`
  (`{{name}}`'s namespace open), applied to arguments read from JSON
  files, as JSON. `--model <Model>` first: of another model.
  `--batch cases.jsonl` instead of `<expr>`: many values from one run.
- `{{dir}}/lean-toolchain` pins the Lean version leanto supports; do not
  change it, or leanto's version in `{{dir}}/lakefile.toml`, unless asked.
  The commands above provision that toolchain themselves through
  `{{dir}}/bootstrap.sh` (cached in `$ELAN_HOME`); on a machine without
  it they download it once, asking first, or taking
  `LEANTO_BOOTSTRAP_YES=1`/`CI=true` as consent. A warm cache needs no
  network; if a bootstrap message names a missing tool or a failed
  download, fix that (or set `ELAN_HOME`) and rerun the same command.
- In {{lang_name}}: {{lang_notes}}
