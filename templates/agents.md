## Lean rules ({{dir}}/, leanto)

Business rules live in Lean in `{{dir}}/` and are translated to
{{lang_name}} in `{{out}}/` by [leanto](https://github.com/jordw/leanto).
The full workflow (propose, prove, approve, generate, test) is in the
installed skill: `.agents/skills/leanto/SKILL.md`
(`.claude/skills/leanto/SKILL.md` mirrors it). Read it before changing
a rule or a spec.

- Never edit `{{out}}/`: it is generated. Change the Lean, run
  `{{gen}}`, and commit the Lean and the regenerated code together.
  `{{gen}}` builds the rules, specs and proofs and writes the approved
  specs into the generated comments; CI regenerates it and fails if it
  differs or a proof is broken. While you are repairing a proof,
  `{{gen_dev}}` regenerates from the rules only so host work can
  continue — finish with `{{gen}}`; do not commit `gen-dev` output as
  final, because it carries no contracts.
- The rules are in `{{dir}}/{{name}}.lean` (and modules under
  `{{dir}}/{{name}}/`, imported from it). Mark what the app calls with
  `@[leanto]`; helpers it uses are generated too, as private code.
- Promises are `def … : Prop` in `{{dir}}/Specs/` (`Spec` namespace),
  each proved by a theorem of that type in `{{dir}}/Proofs/`.
  **Specs/ is human-owned**: to propose a new or changed promise, draft
  and prove it in `{{dir}}/proposals/` (see
  `{{dir}}/proposals/README.md`) and ask for approval — an approved
  spec moves there by a person's decision, and only then appears in
  generated contracts. `{{check}}` must pass: no `sorry`, no new
  `axiom`. Instructions alone cannot stop a weakened spec that was
  re-proved; a person reviews the `Specs/` diff, so keep it visible.
- Two kinds of failure, two fixes. *Generation* refuses (exit 1,
  nothing written) when Lean cannot be translated faithfully or the
  translation cannot be proved: fix the Lean at the named line
  (no `Float`, `IO` or `partial def`).
  *Proof checking* (`lake build`, `{{check}}`) fails when a spec has
  no valid proof: fix the proof in `{{dir}}/Proofs/`.
- Before you prove anything about a new rule, run `{{lint}}`: in seconds,
  whether it translates. `{{api}}` prints the signatures to call.
- Expected values in host tests come from Lean, not from you:
  `{{eval}} '<expr>' [<arg.json>...]` prints the value of `<expr>`
  (`{{name}}`'s namespace open), applied to arguments read from JSON
  files, as JSON.
- `{{dir}}/lean-toolchain` pins the Lean version leanto supports; do not
  change it, or leanto's version in `{{dir}}/lakefile.toml`, unless asked.
  The commands above provision that toolchain themselves through
  `{{dir}}/bootstrap.sh` (cached in `$ELAN_HOME`); on a machine without
  it they download it once, asking first, or taking
  `LEANTO_BOOTSTRAP_YES=1`/`CI=true` as consent. A warm cache needs no
  network; if a bootstrap message names a missing tool or a failed
  download, fix that (or set `ELAN_HOME`) and rerun the same command.
- In {{lang_name}}: {{lang_notes}}
