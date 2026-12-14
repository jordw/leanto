# Lane ts: tsc (strict, and with bare imports) over the generated code and the
# TS tests, the behaviour tests (node --test), each --ts-imports style
# compiled with a matching tsconfig (tests/imports), the runtime as the npm
# package @leanto/runtime (tests/npm), the syntax tree the function bodies are printed
# from (tests/target-ts). (The demo site is lane apps: it
# needs apps/billing's generated code.)
. tests/lanes/lib.sh
need_dir tests/ts/gen "the build lane's gen_core job: gen Fixtures --to ts (tests/lanes/gen.sh)"
need_dir tests/ts/apigen "the build lane's gen_core job: gen Fixtures.ApiJson --to ts --json api (tests/lanes/gen.sh)"
step "tsc"
tsc -p tests/ts/tsconfig.json
tsc -p tests/ts/tsconfig.bare.json
step "node --test"
node --test "tests/ts/*.test.ts"
step "ts import styles (tests/imports/run.sh)"
sh tests/imports/run.sh "$S"
step "ts runtime as an npm package (tests/npm/run.sh)"
sh tests/npm/run.sh "$S"
step "leanto vectors replayed by node (tests/conformance/run.sh)"
sh tests/conformance/run.sh "$S"
step "the TypeScript syntax tree: printing, TypeScript's parser, node (tests/target-ts/run.sh)"
sh tests/target-ts/run.sh "$S"
