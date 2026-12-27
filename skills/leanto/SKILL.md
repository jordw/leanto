---
name: leanto
description: Use when adding or changing business rules written in Lean for a host application, drafting or proving a spec, regenerating host code from Lean, or testing generated code. Applies in a repository where `leanto init` has set up the Lean project (a `bin/logic` script, or `logic:*` npm scripts, sits beside the host code). Covers the propose-prove-approve workflow, the difference between a proved translation and a proved business property, and getting expected test values from Lean instead of writing them by hand.
---

# Leanto: rules in Lean, contracts you can show

Leanto translates `@[leanto]` Lean functions into the host language and
proves each translation before writing it. A spec is a separate thing: a
`Prop` someone approved as a requirement, with a proof. Generated code
carries the approved specs in its doc comments, so a reviewer sees what is
promised where the app calls the function. This skill is the workflow for
getting a requirement from an idea to an approved, proved, generated
contract without ever editing generated code or an approved spec.

## The layout you are working in

`<dir>/` is the Lean project (default `logic/`). Inside it:

- rules in `<dir>/<Name>.lean` (and modules under `<dir>/<Name>/`),
  marked `@[leanto]`;
- **approved** requirements in `<dir>/Specs/` — human-owned (below);
- **draft** requirements in `<dir>/proposals/` — yours to write;
- proofs of both in `<dir>/Proofs/`;
- generated host code in the directory the scripts name — never edit it.

Commands (from the host root): `bin/logic gen`, `bin/logic gen-dev`,
`bin/logic check`, `bin/logic eval '<expr>' [args...]` — in a TypeScript
host, `npm run logic:gen`, `logic:gen-dev`, `logic:check` and
`npm run -s logic:eval -- '<expr>' [...]` are the same commands.
`<dir>/.leanto-init.json` records what `leanto init` wrote; rerunning init
updates its own files, keeps yours, and never replaces your Lean sources,
specs, proofs or proposals. The host commands provision the pinned Lean
toolchain themselves through `<dir>/bootstrap.sh` (cached in
`$ELAN_HOME`): in a fresh clone, just run them. First use downloads
elan and Lean; a terminal is asked for consent, and
`LEANTO_BOOTSTRAP_YES=1` or `CI=true` counts as yes in agents and CI.
Without consent a noninteractive run exits before downloading and
prints the retry command — rerun exactly that. If it reports a failed
download or checksum, fix the network (or set `ELAN_HOME`/`LEANTO_ELAN_TARBALL`
mirrors) and rerun the same host command; a warm cache runs offline.

## The model convention (new projects)

A project set up by `leanto init` may instead use the model convention
(`<dir>/leanto.toml`): each model is a folder — `<Model>/Api.lean` (its
`@[leanto]` public API, in namespace `<prefix>.<Model>`), `Spec.lean`,
`Proof.lean`, committed `schema.json` — and there are no top-level
`Specs/`/`Proofs/`. Specs may import other models' Specs, proofs other
models' Proofs. `bin/logic gen` is `leanto models update` and
`bin/logic check` is `leanto models check`: build, check proofs,
generate; check also fails if a schema or the generated code is stale.
Every exported function needs a proved spec by default
(`require-spec = "all"`, constants exempt); lowering it in
`leanto.toml` needs a reason. A new model comes from
`leanto model new <Name>` in `<dir>/`. In such a project the rules
above apply per model folder (its `Spec.lean` is the approved specs).

## Ownership: proposals are drafts, Specs are approved

- You may **draft and prove a new requirement immediately**: write the spec
  in `<dir>/proposals/<Thing>.lean` (module `proposals.<Thing>`, in the
  `<Name>.Spec` namespace), prove it in `<dir>/Proofs/<Thing>.lean`, and
  keep `check` green. A proved draft is still only a draft.
- **Changing, weakening, moving or deleting an approved spec in `Specs/`
  requires explicit human approval** in the conversation, not just a green
  build. If the right fix is a different promise, say so and stop at the
  proposal.
- Proofs are yours to write and fix. No `sorry`, no new axioms: a proof
  you cannot finish stays unfinished, and you say so.
- These instructions are written convention, not enforcement. `check`
  catches an unproved or `sorry`-proved spec; it cannot tell a weakened
  approved spec that someone re-proved. A human compares the `Specs/`
  diff. Protect that review; it is the guarantee.
- **Adoption** (a human, or you after explicit approval): move the `def`
  from `<dir>/proposals/<Thing>.lean` into the `<Name>.Spec` namespace in
  `<dir>/Specs/<Name>.lean`, delete the proposal file (never leave the
  same spec defined in both places), point the proof's import at
  `Specs.<Name>`, then regenerate. Until that move, the draft must not
  appear in generated contracts — check the comments (below).

## Which failures mean what

- **Generation failures** (`gen`, exit 1, nothing written): leanto could
  not translate a function faithfully, or could not prove the generated
  code computes what the Lean says. The error names the Lean line and the
  construct. Fix the Lean as the message says; never work around it in
  host code. This is the *translation* proof, and it is unconditional:
  there is no tested-only output.
- **Proof-checking failures** (`check`, and the build inside `gen`):
  a spec with no proof, a proof using `sorry` or non-standard axioms, or
  a proof that no longer typechecks after a rule change. Fix the proof in
  `Proofs/`. A proved spec that says nothing (`True`, `x = x`, `P ->
  P`) warns, and under `--require-spec=all` does not count.
- "only a hypothesis": the spec assumes the function (`step s e = .ok s'
  → P s'`), so it says nothing if `step` always fails, and doesn't count.
  State it as `match step s e with | .ok s' => P s' | .error _ => True`.
  And a spec about a `Leanto.Workflow` counts for its `start` and
  `resume` only if `def workflow` is in `Spec.lean`, not in `Api.lean`.
- While repairing a proof, `gen-dev` regenerates from the rules alone so
  host work can continue. Its output has no spec contract blocks, so
  **never commit `gen-dev` output as the final generated code**: finish
  with plain `gen` and commit that. Plain `gen` and CI regenerate
  identically, and CI diffs the result.

## The workflow, worked through

Take pricing: the app must never charge more after a discount.

1. **Separate the decision from the effects.** The discount rule is pure
   (`discounted cents percent := cents - cents * min percent 100 / 100`
   in Lean). Charging a card, reading the cart and writing logs stay in
   the host; only the decision moves.
2. **Capture existing behaviour first.** Pin the current host behaviour
   with host tests calling today's function. If today's behaviour and the
   requirement you are about to propose disagree (say it rounds the
   discount up), flag that for human review before writing any Lean —
   do not silently pick one.
3. **Extract the rule and propose properties.** Port the decision to
   supported Lean (`@[leanto]`, no `IO`, no `partial`). Draft the spec
   in `proposals/`, and attack it: "a discount never raises the price"
   (`discounted c p <= c`) is satisfied by a function that always returns
   zero, so it cannot be the whole contract. Add the missing half the
   business actually needs, for example `discounted c 0 = c` (no discount,
   no change) and a sanity bound the other way. State assumptions
   (percent is a whole percent, over 100 counts as 100) in the spec, not
   in a comment nobody checks.
4. **Prove, get approval, generate, integrate.** Prove each draft in
   `Proofs/` until `check` passes. Show the human the exact statements,
   get approval, adopt them into `Specs/` as above, then run `gen`:
   the generated function's comment now lists each approved spec as
   proved, and a function with no approved spec says `specs: none` —
   read both. Wire the generated function into the host, keeping host
   tests for input conversion (malformed JSON, out-of-range numbers),
   effects, and paths that bypass the generated code.
5. **Report honestly.** Say what is proved (the approved specs in the
   generated comments, plus the unconditional translation proof), what
   remains proposed (drafts in `proposals/`, checked but not approved and
   absent from generated contracts), and what the host must ensure
   (effects, a limit on the arguments that `gen`'s notes name for recursion
   that isn't a loop, argument validity beyond the generated checks, and
   anything the spec assumed).

## Expected values come from Lean

Never type an expected output into a host test. `eval '<expr>' [file...]`
prints the Lean value of an expression (arguments decoded from JSON
files, the same format the generated decoders read) — that is the
expected value, and generated code must equal it. If Lean and the legacy
host behaviour disagree, that is a finding to raise, not a number to
adjust until tests pass.

## Commands quick reference

Run from the host root (`bin/logic …`), or `npm run logic:…` for
TypeScript hosts:

- `gen` — build rules, specs and proofs; generate with the approved
  specs' contracts in the comments. This is the committed output.
- `gen-dev` — regenerate from the rules only, while a proof is being
  repaired. Do not commit its output as final.
- `check` — build everything; every spec in `Specs/` and `proposals/`
  proved, no `sorry`, standard axioms only.
- `eval '<expr>' [args...]` — Lean's value of `<expr>` as JSON. With
  several models, `LEANTO_MODEL=<Model>` before it names another than the
  first.
- `machines` — with models: run their `Machine.lean`s, which `check`
  doesn't.
