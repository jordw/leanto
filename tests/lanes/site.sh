# Lane site: the demo site (demo/, GitHub Pages). The pages run the TypeScript
# that `leanto gen --to ts` writes from Examples/*.lean and apps/billing, which
# is not committed: this generates it into .lake/pagesgen, builds the site and
# checks that every page's script compiles against it (demo/check, tsc), that
# every built page's scripts parse, and that README.md's Cart example is what
# leanto writes. slow.yml uploads .lake/pagesgen as the `gen` artifact that
# pages.yml builds the site from; per-push test.yml builds nothing.
. tests/lanes/lib.sh
out=/work/.lake/pagesgen

step "Examples/*.lean to TypeScript (leanto gen --to ts), one process per module, as memory allows (bin/slot)"
bash tests/site/parallel-gen.sh "$out"

step "apps/billing (module Billing) to TypeScript"
# the apps lane builds and regenerates in this Lake workspace: take turns
flock /work/.lake/billing.lock sh -c "cd /work/apps/billing && lake build -q Billing && lake exe leanto gen Billing --to ts --out $out/billing/ts"

step "Record the quota and bill counterexamples and the refund runs, and check the feature flag proofs"
flock /work/.lake/dev-build.lock bash demo/record

step "demo/check: the site builds, every page's script type-checks and parses, README's example is leanto's output"
TSC=tsc demo/check "$S/site"
