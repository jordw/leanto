# Lane genout: what `leanto gen` writes and refuses to, its constants and
# schema, and its cache (tests/genout). Split out of lane checks, with lane
# models, by measured time.
. tests/lanes/lib.sh
step "gen never overwrites a file it did not write; a refusal changes nothing (tests/genout/run.sh)"
bash tests/genout/run.sh "$S"
step "gen refuses a user's file at a generated subdirectory path (tests/genout/foreign.sh)"
bash tests/genout/foreign.sh "$S"
step "gen --require-spec: constants are exempt (tests/genout/constant.sh)"
bash tests/genout/constant.sh
step "gen --emit-schema: the public interface as JSON, names checked against the generated code (tests/genout/schema.sh)"
bash tests/genout/schema.sh "$S"
step "gen cache: a hit prints the fresh gen's warnings (tests/genout/cache-warnings.sh)"
bash tests/genout/cache-warnings.sh "$S"
step "gen cache: no stale or unchecked entry is served (tests/genout/cache-audit.sh)"
bash tests/genout/cache-audit.sh "$S"
step "schema diff: field order and codecs; gen: the cache key and the schema path; api: Map and Except (tests/genout/audit.sh)"
bash tests/genout/audit.sh "$S"
