# Lane models: schemas, `leanto api`, and the models convention with `leanto
# models check` and `update` (tests/models). Split out of lane checks, with
# lane genout, by measured time.
. tests/lanes/lib.sh
step "models: schema model/dependencies/guarantees/targets (tests/models/schema.sh)"
bash tests/models/schema.sh "$S"
step "models: schema diff (tests/models/diff.sh)"
bash tests/models/diff.sh "$S"
step "models: leanto api (tests/models/api.sh)"
bash tests/models/api.sh "$S"
step "models: the convention, leanto.toml and models check/update (tests/models/convention.sh)"
bash tests/models/convention.sh "$S"
