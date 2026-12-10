# Lane go: the generated module (leanto.gen) and tests/go are gofmt-clean and
# build; go vet and staticcheck -checks all over both (--full); the Go
# behaviour tests (go test in tests/go).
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
