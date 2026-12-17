# Implementation brief for 0.8 — Leanto in agent-written applications

**Agents own implementation. Humans own guarantees.** Make that the
default experience for a developer adding Leanto to an existing app.
The developer should be able to ask an agent to extract one critical rule,
review the proposed contract, and see the approved guarantees where the
app calls the generated function.

Work in the Leanto repository. Read AGENTS.md and CONTRIBUTING.md first.
This brief covers host projects created or updated by `leanto init`.
Leave Leanto's own human-owned Specs/ alone. Coordinate with concurrent
release work and keep unrelated changes out of your commits.

## 1. Make the instructions match the shipping CLI

Reconcile [docs/agents.md](agents.md), [templates/agents.md](../templates/agents.md),
the starter README and [Scaffold.lean](../Leanto/Scaffold.lean). Treat the
current CLI and a freshly initialized host as the source of truth. Remove
obsolete advice such as `leanto contract`, `gen --validate` and
`--require-proved`. Explain which failures appear during generation,
which appear during proof checking and how to get Lean-derived test values.

Keep the generated AGENTS.md and CLAUDE.md blocks short. Give the actual
paths and commands for that host and point to the installed skill. Exercise
the suggested commands from the working directory the instructions specify.

## 2. Make specification ownership explicit

Follow [the repository's proposal convention](../proposals/README.md).
Use Specs/ for approved requirements, proposals/ for agent drafts and
Proofs/ for proofs of both. Wire the modules, imports, Lake targets and
check scripts into the scaffold. Keep proposals separate from approved
contracts even if the drafts are already proved.

An agent may draft and prove a new requirement immediately. Changing,
weakening, moving or deleting an approved statement requires explicit
human approval. Show how to adopt a proposal without duplicate declarations
or broken imports. Preserve existing host specifications on reinitialization.
Explain that written instructions alone cannot enforce ownership in CI.

## 3. Ship one skill from this repository

Author `skills/leanto/SKILL.md` with name and description front matter,
clear activation criteria and a concise workflow. Add relative references
only where useful. Have init install the version shipped with the compiler
into project-local `.agents/skills/leanto/` and `.claude/skills/leanto/`.
Support packaged binaries and Lake dependencies without fetching from main.
Keep one canonical source. Preserve unrelated files and locally edited
skills on reruns, reporting conflicts with a recovery path.

Teach the agent to do the following in one worked example.

1. Identify a consequential decision and separate it from effects.
2. Capture the existing behavior with host tests. Flag disagreements
   between legacy behavior and the proposed requirement for human review.
3. Extract the rule into supported Lean. Propose readable properties,
   assumptions and a counterexample to an incomplete contract. For example,
   always returning zero satisfies “a discount never raises the price.”
4. Prove the statements, obtain approval before adoption, generate the
   host code and integrate it. Use Lean as the oracle for generated-code
   tests. Keep tests for input conversion, effects and bypass paths.
5. Report what is proved, what remains proposed and what the host must ensure.

## 4. Show approved contracts in generated code by default

Update both TypeScript package scripts and [bin/logic](../templates/bin-logic)
through the scaffold. Build the required modules and pass
`--proofs Specs Proofs` to normal generation. Confirm how imported proposals
are discovered so a proved draft cannot appear as approved. Make missing
specs visible. Keep the distinction between a proved translation and a
proved business property explicit.

Preserve a documented way to regenerate while repairing a proof. Ensure
normal generation and CI produce identical committed output. Update the
current “builds the rules only” advice accordingly. Keep existing language
flags, custom output directories and user-owned scripts working.

## Acceptance checks

- [ ] Extend tests/init with fresh TypeScript and non-TypeScript hosts.
      Exercise the full workflow on both and check scaffold output for all
      six targets. Run init twice and test a locally edited skill.
- [ ] Demonstrate an empty proposal set, a proved draft, human-approved
      adoption and a rule change that breaks the proof. Verify the approved
      spec stays unchanged during repair and the draft never silently
      becomes an approved contract.
- [ ] Inspect generated comments for both specified and unspecified functions.
      Confirm the default check catches a broken proof and the development
      regeneration path works while that proof is broken.
- [ ] Follow the installed skill from a fresh host without access to this
      checkout. Validate its metadata, links and executable examples.
- [ ] Run targeted init checks (`bin/test --no-build-checks --lang init`)
      and record a short findings entry. No changelog fragment (there are
      none now). Report commands, results, remaining gaps and any migration
      steps for 0.7 users.

New init tests go in files of their own under tests/init/ (tests/init/run.sh
is split into parts a and b that run side by side; tests/lanes/init.sh runs
them).

**Out of scope** — new CI policy for detecting weakened or removed specs,
new status or diff commands, automated completeness analysis, a separate
skill package, release tagging and publication. Keep existing checks intact.
