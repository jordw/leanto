# templates/

The files `leanto init` writes into a host project (Leanto/Cli/Scaffold.lean;
LeantoFiles/Templates.lean embeds them, so the release binary carries them too).
`{{key}}` is replaced when writing; the keys are listed in
`Leanto.Cli.Scaffold.Config.vars`. `init.sh` at the repository root only
bootstraps (elan, `lean-toolchain`, the `[[require]]` of leanto) and then
runs `lake exe leanto init`, so it uses none of these.

| Template | Written to |
|---|---|
| `lakefile-libs.toml` | appended to `<dir>/lakefile.toml` (the libraries) |
| `gitignore` | `<dir>/.gitignore` |
| `Root.lean` | `<dir>/<Name>.lean` |
| `Specs.lean` | `<dir>/Specs/<Name>.lean` |
| `Proofs.lean` | `<dir>/Proofs/<Name>.lean` |
| `proposals-readme.md` | `<dir>/proposals/README.md` (draft specs live beside it) |
| `../skills/leanto/SKILL.md` (canonical, not a template) | with models: `.agents/skills/leanto/SKILL.md` and `.claude/skills/leanto/SKILL.md`, embedded verbatim |
| `skill-specs.md` | the same files, in a project from before models |
| `../skills/leanto/lean.md` | `lean.md` beside either |
| `logic.yml` | `.github/workflows/logic.yml` |
| `bin-logic` | `bin/logic` (hosts other than TypeScript) |
| `bootstrap.sh` | `<dir>/bootstrap.sh`: finds/installs the pinned elan+Lean (checksummed, consented, locked), then execs the command; called by `bin/logic` and the `logic:*` npm scripts, so a fresh clone needs no setup |
| `agents.md` | between markers in `AGENTS.md` and `CLAUDE.md` |
| `tsconfig.json` | `tsconfig.json`, in a TypeScript project that has none (for the default `.ts` imports) |

Everything but `Root.lean`, `Specs.lean`, `Proofs.lean`, `proposals-readme.md` and `tsconfig.json` is leanto's:
`leanto init` brings it up to date when it still holds what init last wrote
(`<dir>/.leanto-init.json` records that), and `--force` replaces it. Those
four are the user's once written: init never replaces them.
