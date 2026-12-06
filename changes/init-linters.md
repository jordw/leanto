---
section: Added
---
- `leanto init` excludes the generated code in the host's linter
  configuration, when there is one: an eslint flat config gets `{ ignores:
  ["src/logic/"] }` at the head of its array (an `.eslintrc` project a line
  in `.eslintignore`), `.rubocop.yml` an `AllCops: Exclude` entry, a
  `Steepfile`'s first target `signature "lib/logic/sig"` and `ignore
  "lib/logic"`, ruff `extend-exclude` (in `ruff.toml`, or in pyproject.toml's
  `[tool.ruff]` when it names ruff). Where it cannot place the line safely
  it prints it for you to add. Go needs nothing: the generated code passes
  `go vet`, staticcheck and golangci-lint's defaults (tests/init/run.sh).
