# Lane models: schemas, `leanto api`, and the models convention with `leanto
# models check` and `update` (tests/models). Split out of lane checks, with
# lane genout, by measured time.
. tests/lanes/lib.sh
side_by_side <<'STEPS'
models: the convention, leanto.toml and models check/update (tests/models/convention.sh): update, check, list | bash tests/models/convention.sh "$S" update
models: schema model/dependencies/guarantees/targets (tests/models/schema.sh) | bash tests/models/schema.sh "$S"
models: schema diff (tests/models/diff.sh) | bash tests/models/diff.sh "$S"
models: a function without a docstring, used by another model; update --without-proofs (tests/models/two-models.sh) | bash tests/models/two-models.sh "$S"
models: several at once say and write what one by one does (tests/models/jobs.sh) | bash tests/models/jobs.sh "$S"
models: lint, api --lang, eval --batch, --json (rules; tests/models/agent-commands.sh) | bash tests/models/agent-commands.sh "$S" rules
models: eval derives a field's type first (tests/models/eval-order.sh) | bash tests/models/eval-order.sh "$S"
models: lint, api --lang, eval --batch, --json (check; tests/models/agent-commands.sh) | bash tests/models/agent-commands.sh "$S" check
models: crate-name in leanto.toml; api --lang twice (tests/models/crate-name.sh) | bash tests/models/crate-name.sh "$S"
models: leanto api (tests/models/api.sh) | bash tests/models/api.sh "$S"
STEPS
# each case on a copy of what `update` left
side_by_side <<'STEPS'
models: the convention, leanto.toml and models check/update (tests/models/convention.sh): stale-schema | bash tests/models/convention.sh "$S" stale-schema
models: the convention, leanto.toml and models check/update (tests/models/convention.sh): edited-code | bash tests/models/convention.sh "$S" edited-code
models: the convention, leanto.toml and models check/update (tests/models/convention.sh): broken-proof | bash tests/models/convention.sh "$S" broken-proof
models: the convention, leanto.toml and models check/update (tests/models/convention.sh): no-spec | bash tests/models/convention.sh "$S" no-spec
models: the convention, leanto.toml and models check/update (tests/models/convention.sh): outside-namespace | bash tests/models/convention.sh "$S" outside-namespace
models: the convention, leanto.toml and models check/update (tests/models/convention.sh): no-lean-lib | bash tests/models/convention.sh "$S" no-lean-lib
models: the convention, leanto.toml and models check/update (tests/models/convention.sh): no-reason | bash tests/models/convention.sh "$S" no-reason
models: the convention, leanto.toml and models check/update (tests/models/convention.sh): model-new | bash tests/models/convention.sh "$S" model-new
models: the convention, leanto.toml and models check/update (tests/models/convention.sh): no-toml | bash tests/models/convention.sh "$S" no-toml
STEPS
