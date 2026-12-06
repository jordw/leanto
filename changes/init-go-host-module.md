---
section: Breaking
---
- `leanto init` in a Go project (one with a `go.mod`) now generates into
  the host's own module: `bin/logic gen` runs `leanto gen … --module
  <go.mod's module path>/<out> --no-go-mod`, so the code imports
  `example.com/shop/gen/logic/logic` and `…/gen/logic/rt` (not
  `logic/logic` and `logic/rt`), there is no nested `go.mod` and no
  `replace`, `go install …@latest` works, and `go build ./...`/`go vet
  ./...` cover the generated packages. The old layout, a module of its own,
  is `leanto init --go-module logic` (any path). `init` warns when
  go.mod's `go` line is older than the generated code needs (1.23), and
  refuses an `--out` outside the module. Hosts without a `go.mod` keep the
  module `logic`; its hint now gives the `require` that `replace` needs.
  To move an existing project: delete `bin/logic` and run `lake exe leanto
  init --no-build` in `logic/` (it writes the new `bin/logic` and leaves
  your other files alone), run `bin/logic gen` (it deletes
  `gen/logic/go.mod`), drop `require logic …` and `replace logic => …`
  from your go.mod (`go mod edit -droprequire=logic -dropreplace=logic`),
  and change the imports `"logic/…"` to `"<your module>/gen/logic/…"`. To
  keep the old layout instead, nothing changes until you rerun `init`, which
  reports `bin/logic` as kept (differs); `init --go-module logic` writes it
  as before.
