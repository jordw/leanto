# Lane ts: tsc (strict, and with bare imports) over the generated code and the
# TS tests, the behaviour tests (node --test), each --ts-imports style
# compiled with a matching tsconfig (tests/imports), the runtime as the npm
# package @leanto/runtime (tests/npm), and the demo site (demo/build).
. tests/lanes/lib.sh
step "tsc"
tsc -p tests/ts/tsconfig.json
tsc -p tests/ts/tsconfig.bare.json
step "node --test"
node --test "tests/ts/*.test.ts"
step "ts import styles (tests/imports/run.sh)"
sh tests/imports/run.sh "$S"
step "ts runtime as an npm package (tests/npm/run.sh)"
sh tests/npm/run.sh "$S"
step "demo site (demo/build: the generated TS compiles into every page)"
# (demo/build runs on the host too, where Python is python3: the image has python)
mkdir -p "$S/bin"; command -v python3 > /dev/null || ln -sf "$(command -v python)" "$S/bin/python3"
PATH="$S/bin:$PATH" TSC=tsc demo/build "$S/site" > /dev/null
if grep -l -e '/\*SRC:' -e '<!--NAV-->' -e '/\*COMMON\*/' -e '/\*BUNDLE' "$S"/site/*.html; then
  echo "demo pages with unreplaced placeholders (above)" >&2; exit 1
fi
