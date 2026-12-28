---
name: leanto
description: Use when adding or changing business rules written in Lean for a host application, drafting or proving a spec, regenerating host code from Lean, or testing generated code. Applies in a repository where `leanto init` has set up a Lean project with models (`leanto.toml`, a folder with `Api.lean`, `Spec.lean` and `Proof.lean` for each model, and a `bin/logic` script or `logic:*` npm scripts beside the host code). Covers the order to work in, who owns a spec, what each failure means, and getting expected test values from Lean instead of writing them by hand.
---

# Leanto: rules in Lean, contracts you can show

Leanto translates `@[leanto]` Lean functions into the host language and
proves each translation before writing it. A spec is a separate thing: a
`Prop` that someone approved as a requirement, with a proof. The generated
code has the specs in its doc comments, so a reader sees what is promised
where the app calls the function.

How to write Lean that translates and that can be proved, the lemmas about
maps and sets, and how to state a spec so that it counts: [lean.md](lean.md).
Read it before you write a rule or a spec. What values look like in this
repository's language is in the leanto section of `AGENTS.md`.

## A model

`<dir>/` is the Lean project (default `logic/`); `<dir>/leanto.toml` says
where the code goes. Each model is a folder in it:

| File | What | Who |
| --- | --- | --- |
| `<Model>/Api.lean` | the rules; `@[leanto]` marks what the app calls | you |
| `<Model>/Spec.lean` | what they promise: `def … : Prop` in `<Model>.Spec` | people: propose, then ask |
| `<Model>/Proof.lean` | a theorem for each promise | you |
| `<Model>/Machine.lean` | optional: state machines to search | you |
| `<Model>/schema.json`, the generated folder | written by `gen`: never edit, always commit | leanto |

## The order to work in

Run these from the host's root. In a TypeScript host `bin/logic x …` is
`npm run -s logic:x -- …`.

1. **Rules.** Write or change `Api.lean`, then `bin/logic lint`: seconds,
   and it needs no spec and no proof. It says whether `gen` can translate
   the rules and, if not, where and why. Get this clean *before* you prove
   anything: a rule that you have to write again has its proofs again too.
2. **Specs.** Write the promises in `Spec.lean`, show the person the exact
   statements, and get their approval (below). Attack each one first: which
   wrong function would satisfy it? "A discount never raises the price" holds
   of a function that always returns zero.
3. **Proofs.** Prove each in `Proof.lean`. `bin/logic check --json` lists
   the problems of the first model that fails, with file and line where
   Lean or `gen` gave one.
4. **Generate.** `bin/logic gen` checks everything and writes the code and
   `schema.json`. Commit them with the Lean.
5. **Host.** `bin/logic api` prints the import, the types and the signatures
   that the host calls, so there is no need to read the generated files. It
   works from step 1 on. Tests get their expected values from Lean (below).

While a proof is broken and the host's work can't wait, `bin/logic gen-dev`
writes the code from the rules alone. Never commit that as final: finish
with `gen`.

## Specs are people's

- **Adding, changing, weakening or deleting a promise in `Spec.lean` needs a
  person's approval** in the conversation, not just a green build. Show the
  statement itself. If the right fix is another promise, say so and stop
  there.
- No `sorry`, no new axiom. A proof that you can't finish stays unfinished,
  and you say so.
- Nothing enforces this. `check` finds a spec without a proof; it can't tell
  a weakened one that was proved again. Keep the `Spec.lean` diff small and
  visible, since a person's review of it is the guarantee.
- By default each exported function needs a proved spec
  (`require-spec = "all"`; constants are exempt). Lowering that in
  `leanto.toml` needs a `reason`, and the same approval.

## What a failure means

- **`lint`, or `gen` before anything is written:** a function can't be
  translated faithfully. The message has the line and the construct. Change
  the Lean as it says; never work around it in the host.
- **"the file isn't what was proved", or a translation that can't be
  proved:** `lint` can't see these. The message says which function; a
  smaller one, or other names, usually gets past it. Report it.
- **A spec that is missing, `sorry` or doesn't typecheck:** fix the proof.
- **`--require-spec=all` names a function:** no spec that counts says
  anything of its result. The message says why a spec that you expected
  doesn't count; [lean.md](lean.md) has the two usual reasons.
- **Generated code that its compiler doesn't take:** a bug of leanto's. The
  proofs say what the code computes, not that it compiles; `gen --compile`
  finds this before anything is written. Report it.
- **Stale schema or generated code:** run `gen`, and commit.
- **An incompatible schema change:** the host's calls break. Check that it
  is meant.

## Expected values come from Lean

Never type an expected output into a host test.

```sh
bin/logic eval 'discounted 849 15'             # the value, as JSON
bin/logic eval --model Rates renew acct.json   # another model; arguments from files
bin/logic eval --batch cases.jsonl > want.jsonl
```

A line of a batch is `{"expr": "discounted", "args": ["849", "15"]}`, and so
is its value's line: one run of Lean for all of them, and nothing is printed
if a line has no value, or is empty. In this JSON a `Nat` or an `Int` is a string, so that
no digit is lost. If Lean and what the host did before disagree, that is a
finding to raise, not a number to adjust.

## Moving a rule out of the host

1. Separate the decision from the effects. The database, the clock and the
   network stay in the host, which passes their results in.
2. Pin what the host does today with tests, before you write any Lean. Where
   that and the requirement disagree, ask.
3. Then the order above. Keep the host's tests of what it still does:
   reading input, effects, and any path that doesn't use the generated code.

## Report honestly

Say what is proved (the specs in the comments, and the translation), what
you proposed and nobody has approved, and what the host must see to: effects,
a limit on the arguments that `lint` and `gen` name for a recursion that
isn't a loop, and whatever a spec assumes.

## Commands

| `bin/logic` | |
| --- | --- |
| `lint [Model…]` | can the rules be translated? In seconds; proves and writes nothing |
| `api [Model…]` | what the host calls: import, types, signatures, specs |
| `gen [Model…]` | check everything, write the code and the schemas; with `--compile`, the language's own compiler reads the code first |
| `gen-dev [Model…]` | write the code from the rules alone: not to commit |
| `check [--json] [Model…]` | the same checks as `gen`, and that what is committed is current; doesn't run machines |
| `machines [--json] [--tier extended] [Machine…]` | search the state machines |
| `eval [--model M] '<expr>' [file.json…]`, `eval --batch [file.jsonl]` | Lean's values, as JSON |
| `models`, `model new <Name>` | list the models; make a new one |

The commands find the Lean toolchain themselves, or install it once
(`<dir>/bootstrap.sh`): a terminal is asked first, and
`LEANTO_BOOTSTRAP_YES=1` or `CI=true` is a yes. If one stops with the command
to run again, run exactly that.
