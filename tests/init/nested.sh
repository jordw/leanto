#!/bin/sh
# `leanto init` in a repository whose host project is nested (its
# package.json is in a subfolder): init finds its host only at the current
# directory (or the parent of a Lake-project current directory), never by
# searching subfolders, so without --dir it must refuse -- naming the
# nested candidates and saying to pass --host/--dir -- rather than write
# logic/ at the repository root, beside the nested project. Run inside
# the dev image, from the repo root, through tests/lanes/init.sh:
#   sh tests/init/nested.sh <dir>
# No --build anywhere: init only writes files, which is the behaviour
# under test.
set -eu
root=$(pwd)
leanto="$root/.lake/build/bin/leanto"
t="${1:-${TMPDIR:-/tmp}/leanto-init-nested-test}"
rm -rf "$t" && mkdir -p "$t"
fail() { echo "tests/init/nested: $*" >&2; exit 1; }

echo "== nested: the host project is one subfolder down"
r="$t/repo"; mkdir -p "$r/web/src"
printf '{"name": "web", "private": true}\n' > "$r/web/package.json"
printf '{"compilerOptions": {"target": "es2022"}}\n' > "$r/web/tsconfig.json"
if (cd "$r" && "$leanto" init --lang ts --leanto-path "$root") > "$t/a.out" 2>&1; then
  fail "init with --lang at the repository root exited 0 (logic/ would land beside web/)"
fi
grep -q "web (package.json)" "$t/a.out" || { cat "$t/a.out"; fail "the refusal does not name the nested candidate"; }
grep -q -- "--host" "$t/a.out" && grep -q -- "--dir" "$t/a.out" \
  || { cat "$t/a.out"; fail "the refusal does not say to pass --host/--dir"; }
[ ! -e "$r/logic" ] || fail "logic/ was written at the repository root"
[ ! -e "$r/web/logic" ] || fail "logic/ was written despite the refusal"
if (cd "$r" && "$leanto" init --leanto-path "$root") > "$t/b.out" 2>&1; then
  fail "init without --lang at the repository root exited 0"
fi
grep -q "web (package.json)" "$t/b.out" || { cat "$t/b.out"; fail "the no---lang refusal does not name the candidate"; }
[ ! -e "$r/logic" ] || fail "logic/ was written at the repository root"
echo "ok: refused by name, nothing written, with and without --lang"

echo "== nested: two levels down, two candidates named"
r2="$t/repo2"; mkdir -p "$r2/apps/web" "$r2/apps/api"
printf '{"name": "web"}\n' > "$r2/apps/web/package.json"
printf 'module api\n\ngo 1.24\n' > "$r2/apps/api/go.mod"
if (cd "$r2" && "$leanto" init --lang ts --leanto-path "$root") > "$t/c.out" 2>&1; then
  fail "init at the repository root (apps/ shape) exited 0"
fi
grep -q "apps/web (package.json)" "$t/c.out" && grep -q "apps/api (go.mod)" "$t/c.out" \
  || { cat "$t/c.out"; fail "both nested candidates are not named"; }
[ ! -e "$r2/logic" ] || fail "logic/ was written at the repository root"
echo "ok: apps/web and apps/api both named"

echo "== nested: --host puts logic/ inside the nested host, and a rerun from inside logic/ works"
(cd "$r" && "$leanto" init --host web --leanto-path "$root") > "$t/d.out" 2>&1 \
  || { cat "$t/d.out"; fail "init --host web failed"; }
[ -f "$r/web/logic/lakefile.toml" ] || fail "--host web did not write web/logic"
[ ! -e "$r/logic" ] || fail "--host web also wrote at the repository root"
(cd "$r/web/logic" && "$leanto" init --leanto-path "$root") > "$t/e.out" 2>&1 \
  || { cat "$t/e.out"; fail "rerun from inside web/logic failed"; }
grep -q "no host project" "$t/e.out" && fail "rerun from inside logic/ was refused as nested" || true
echo "ok: --host web writes web/logic; rerunning inside it is not refused"

echo "== nested: a marker at the root is the host, nested examples do not refuse it"
h="$t/host"; mkdir -p "$h/examples/demo"
printf '{"name": "shop", "private": true}\n' > "$h/package.json"
printf '{"compilerOptions": {"target": "es2022"}}\n' > "$h/tsconfig.json"
printf '{"name": "demo"}\n' > "$h/examples/demo/package.json"
(cd "$h" && "$leanto" init --leanto-path "$root") > "$t/f.out" 2>&1 \
  || { cat "$t/f.out"; fail "init in a root-marker host with a nested example failed"; }
[ -f "$h/logic/lakefile.toml" ] || fail "no logic/ in the root-marker host"
echo "ok: root host proceeds, the nested example is ignored"

echo "nested: all cases passed"
