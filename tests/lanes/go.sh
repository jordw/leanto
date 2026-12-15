# Lane go: the generated module (leanto.gen) and tests/go are gofmt-clean and
# build; go vet and staticcheck -checks all over both (--full); the Go
# behaviour tests (go test in tests/go); the printed bodies parse back to their
# trees (tests/go-ast) and the vectors run through the trees' semantics.
. tests/lanes/lib.sh
need_dir /work/tests/go/gen "the build lane's gen_core job: gen Fixtures --to go (tests/lanes/gen.sh)"
need_dir /work/tests/go/apigen "the build lane's gen_core job: gen Fixtures.ApiJson --to go --json api --no-go-mod (tests/lanes/gen.sh)"
if $full; then step "gofmt, go vet, staticcheck, go build"; else step "gofmt, go build (go vet and staticcheck: --full)"; fi
for d in /work/tests/go/gen /work/tests/go; do
  (cd "$d"
   out="$(gofmt -l .)"; if [ -n "$out" ]; then echo "not gofmt-clean ($d): $out"; exit 1; fi
   if $full; then go vet ./... && staticcheck -checks all ./...; fi
   go build ./...)
done
step "go test"
(cd tests/go && go test -count=1 ./...)
step "go: the printed function bodies parse back (go/parser) to the trees they were printed from (tests/go-ast, Leanto/Backend/GoAst.lean)"
# generate Fixtures once more with the tree log on (LEANTO_GO_AST_LOG: no effect on the output), then
# parse every printed body and compare its canonical form with the tree's
astd="$S/go-ast"; rm -rf "$astd"; mkdir -p "$astd"
(cd /work/dev && LEANTO_GO_AST_LOG="$astd/ast.log" lake exe leanto gen Fixtures --to go --out "$astd/gen" >/dev/null 2>&1)
(cd tests/go-ast && go run . "$astd/ast.log" "$astd/gen")
step "go: the conformance vectors through the Go trees' semantics (leanto-ir-eval --go-ast; Correctness/Target/Go/Sem.lean)"
# every function whose tree chkFn accepts runs as that tree, the rest as the IR; Lean's own results
# (tests/vectors/replay.json, cases.json) must come out the same. The compiled Go gives the same results
# in this lane's go test, which ties the printed spelling to the trees' meaning.
need_file tests/vectors/replay.json "the build lane's vector runs in gen_run (tests/lanes/gen.sh; bin/gen core)"
need_file tests/vectors/cases.json "the build lane's vector runs in gen_run (tests/lanes/gen.sh; bin/gen core)"
(cd /work/dev && lake exe leanto-ir-eval --arg-limit=1000 --go-ast /work/tests/vectors/replay.json /work/tests/vectors/cases.json)
