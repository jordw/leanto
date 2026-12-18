#!/usr/bin/env bash
# bin/stamp's hash (bin/stamp tree) leaves out .verified and the prose no lane
# reads (bin/stamp excluded), and nothing else: an edit to a README keeps a
# stamp valid, an edit to anything bin/test reads does not. Builds nothing and
# takes a few seconds, so it runs on every push (test.yml) and in `bin/test`.
# Works on a throwaway worktree of HEAD, with the bin/stamp under test copied in.
set -euo pipefail
root="$(cd "$(dirname "$0")/../.." && pwd)"
tmp="$(mktemp -d)"
cleanup() { git -C "$root" worktree remove --force "$tmp/w" > /dev/null 2>&1 || true; rm -rf "$tmp"; }
trap cleanup EXIT
fail() { echo "tests/stamp: $1" >&2; exit 1; }

git -C "$root" worktree add -q --detach "$tmp/w" HEAD
cd "$tmp/w"
commit() { git add -A && git -c user.name=stamp-test -c user.email=stamp-test@example.com commit -q --allow-empty -m "$1"; }
cp "$root/bin/stamp" bin/stamp; cp "$root/bin/stamp-hash" bin/stamp-hash
commit "the bin/stamp under test"
base="$(bin/stamp tree)"

# prose, the logo and the stamp itself: the hash does not move
{ echo x >> README.md; echo x >> CHANGELOG.md; echo x >> CONTRIBUTING.md; echo x >> docs/guide.md
  echo x >> proposals/README.md; echo '<svg/>' > docs/logo.svg; echo x >> .verified; }
commit "prose only"
[ "$(bin/stamp tree)" = "$base" ] || fail "an edit to prose, the logo or .verified changed the hash"
excl="$(bin/stamp excluded)"
for f in README.md CHANGELOG.md docs/guide.md proposals/README.md docs/logo.svg; do
  printf '%s\n' "$excl" | grep -qx "$f" || fail "$f is not in 'bin/stamp excluded'"
done

# everything a lane reads: the hash moves, each file on its own
for f in templates/agents.md Leanto/Small/Core.lean bin/test lakefile.toml apps/billing/vectors/SHA256SUMS \
         tests/lanes/build.sh runtime/rs/Cargo.toml templates/README.md proposals/Consent.lean; do
  [ -f "$f" ] || fail "$f does not exist (update this list)"
  printf '%s\n' "$excl" | grep -qx "$f" && fail "$f is in 'bin/stamp excluded' but lanes read it"
  echo x >> "$f"; commit "edit $f"
  [ "$(bin/stamp tree)" != "$base" ] || fail "an edit to $f did not change the hash"
  git reset -q --hard HEAD~1
  [ "$(bin/stamp tree)" = "$base" ] || fail "reverting $f did not restore the hash"
done
# comments and blank lines: outside the hash, in every language; strings,
# Lean doc comments and code that looks like a comment marker stay in it
same() { # same <file> <text to append>: the hash does not move
  printf '%s' "$2" >> "$1"; commit "comment in $1"
  [ "$(bin/stamp tree)" = "$base" ] || fail "a comment or blank line in $1 changed the hash: $2"
  git reset -q --hard HEAD~1; }
moves() { # moves <file> <text to append>: the hash moves
  printf '%s' "$2" >> "$1"; commit "code in $1"
  [ "$(bin/stamp tree)" != "$base" ] || fail "an edit to $1 did not change the hash: $2"
  git reset -q --hard HEAD~1; }
same Leanto/Small/Core.lean $'\n-- a note\n\n/-! a module note -/\n/- a block\n /- nested -/ -/\n'
moves Leanto/Small/Core.lean $'\n/-- a doc comment -/\ndef stampProbe : String := "x"\n'
moves Leanto/Small/Core.lean $'\ndef stampProbe : String := "-- not a comment"\n'
same runtime/ts/runtime.ts $'\n// a note\n/* a block */\n'
moves runtime/ts/runtime.ts $'\nconst stampProbe = "// not a comment";\n'
same runtime/rs/rt.rs $'\n// a note\n/// a doc note\n'
moves runtime/rs/rt.rs $'\nconst STAMP_PROBE: &str = r#"// not a comment"#;\n'
same runtime/java/leanto/rt/Rt.java $'\n// a note\n'
same runtime/go/rt/rt.go $'\n// a note\n'
same runtime/py/leanto_rt/__init__.py $'\n# a note\n'
moves runtime/py/leanto_rt/__init__.py $'\nSTAMP_PROBE = "# not a comment"\n'
same runtime/rb/lib/leanto/runtime.rb $'\n# a note\n'
same bin/test $'\n# a note\n'
moves bin/test $'\necho "# not a comment" > /dev/null\n'
moves bin/test $'\ncat <<EOF > /dev/null\n# a heredoc line\nEOF\n'

# clean: an untracked file no lane can read (a top-level name git does not track:
# a personal notes file, a tool's cache dir) keeps the tree clean; one inside a
# tracked directory (a lane could pick it up) and a modified tracked file do not
git reset -q --hard HEAD
bin/stamp clean > /dev/null || fail "a clean worktree is not clean"
mkdir -p .ruff_cache && echo x > .ruff_cache/CACHEDIR.TAG && echo notes > personal-notes.txt
bin/stamp clean > /dev/null || fail "an untracked file at a top-level name git does not track was refused"
echo stray > tests/stray.ts
bin/stamp clean > /dev/null 2>&1 && fail "an untracked file inside the tracked tests/ was allowed"
rm tests/stray.ts
echo x > docs/notes.md
bin/stamp clean > /dev/null 2>&1 && fail "an untracked file inside the tracked docs/ was allowed"
rm docs/notes.md
echo x >> README.md
bin/stamp clean > /dev/null 2>&1 && fail "a modified tracked file was allowed"
git reset -q --hard HEAD
rm -rf .ruff_cache personal-notes.txt
bin/stamp clean > /dev/null || fail "not clean again once the stray files are removed"

# lanekey: a lane's own files move only its key; shared code moves every key;
# every path a lane owns exists (a renamed directory would silently drop out)
for l in $(bin/stamp lanes); do
  for p in $(bin/stamp own "$l"); do [ -e "$p" ] || fail "lane $l owns $p, which does not exist (update own in bin/stamp)"; done
done
keys() { for l in init ts apps; do bin/stamp lanekey "$l" s; done; }
k0="$(keys)"
echo x >> tests/init/run.sh
k1="$(keys)"; git checkout -q tests/init/run.sh
[ "$(echo "$k1" | sed -n 1p)" != "$(echo "$k0" | sed -n 1p)" ] || fail "editing tests/init did not change init's key"
[ "$(echo "$k1" | sed -n '2,3p')" = "$(echo "$k0" | sed -n '2,3p')" ] || fail "editing tests/init changed another lane's key"
echo x >> Leanto/Small/Core.lean
k2="$(keys)"; git checkout -q Leanto/Small/Core.lean
for i in 1 2 3; do
  [ "$(echo "$k2" | sed -n ${i}p)" != "$(echo "$k0" | sed -n ${i}p)" ] || fail "editing the compiler left a lane key unchanged"
done
[ "$(bin/stamp lanekey ts s)" != "$(bin/stamp lanekey ts t)" ] || fail "the salt does not change the key"
[ "$(keys)" = "$k0" ] || fail "reverting did not restore the keys"

echo "bin/stamp: prose and comments are outside the hash, everything a lane reads is in it; clean refuses what a lane can read"
