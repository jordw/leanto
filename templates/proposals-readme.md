# proposals/: proposed specs (drafts, not yet approved)

A spec an agent or developer proposes — not yet approved by a person —
goes here, as its own module (`proposals/<Thing>.lean`, module
`proposals.<Thing>`) in the same `<Name>.Spec` namespace a spec in
`Specs/` would use. Its proof goes in `Proofs/<Thing>.lean` like any
other, and `check` (`leanto check Specs proposals Proofs`, via
`bin/logic check` / `npm run logic:check`) holds drafts to the same
bar as approved specs: proved, no `sorry`, standard axioms only.

A proved draft is still a draft: generation passes only
`--proofs Specs Proofs`, so a proposal never appears in generated
code's contract comments. That separation is the point — approval is
the move into `Specs/`, not the proof.

## Adopting a proposal (a human decision)

1. Move the `def ... : Prop` (and any helpers it needs) from
   `proposals/<Thing>.lean` into `Specs/<Name>.lean`, in the same
   `<Name>.Spec` namespace. Do not leave a copy behind: the same spec
   defined in both places is a duplicate declaration waiting to happen.
2. Delete `proposals/<Thing>.lean`.
3. Point the proof at the new home: in `Proofs/<Thing>.lean`, replace
   `import proposals.<Thing>` with `import Specs.<Name>` (the namespace
   does not change, so the theorem statement does not either).
4. Run `check`, then `gen`, and read the regenerated comments: the
   adopted spec should now be listed under its function.

## Reviews

While this directory has no `.lean` module, the proposal set is empty
and `check` passes over it. Changing, weakening, moving or deleting a
spec in `Specs/` needs explicit human approval; drafting and proving
here does not. If this project predates the `Proposals` library in
`lakefile.toml`, rerunning `leanto init` adds it (once, keeping your
specs and the rest of the lakefile); or add it by hand:

```toml
[[lean_lib]]
name = "Proposals"
globs = ["proposals.+"]
```

and `Proposals` to `defaultTargets`.
