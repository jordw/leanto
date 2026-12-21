#!/usr/bin/env bash
# bin/keys's lane keys (bin/keys lanekey, which bin/test uses to reuse a pass)
# leave out the prose no lane reads (bin/keys excluded) and, through
# bin/keys-hash, comments and blank lines, and nothing else: an edit to a
# README keeps most lanes' keys, an edit to anything the lane reads does not
# (the prose that the checks and site lanes read, and the skill the compiler
# embeds, are in their keys).
# Builds nothing and takes a few seconds, so it runs on every push (test.yml).
# Works on a throwaway worktree of HEAD, with the bin/keys under test copied in.
set -euo pipefail
root="$(cd "$(dirname "$0")/../.." && pwd)"
tmp="$(mktemp -d)"
cleanup() { git -C "$root" worktree remove --force "$tmp/w" > /dev/null 2>&1 || true; rm -rf "$tmp"; }
trap cleanup EXIT
fail() { echo "tests/keys: $1" >&2; exit 1; }

git -C "$root" worktree add -q --detach "$tmp/w" HEAD
cd "$tmp/w"
commit() { git add -A && git -c user.name=keys-test -c user.email=keys-test@example.com commit -q --allow-empty -m "$1"; }
cp "$root/bin/keys" bin/keys; cp "$root/bin/keys-hash" bin/keys-hash
commit "the bin/keys under test"
h() { bin/keys lanekey build s; }
base="$(h)"

# prose and the logo: the key does not move
{ echo x >> README.md; echo x >> CHANGELOG.md; echo x >> CONTRIBUTING.md; echo x >> docs/guide.md
  echo x >> proposals/README.md; echo '<svg/>' > docs/logo.svg; }
commit "prose only"
[ "$(h)" = "$base" ] || fail "an edit to prose or the logo changed the key"
excl="$(bin/keys excluded)"
for f in README.md CHANGELOG.md docs/guide.md proposals/README.md docs/logo.svg; do
  printf '%s\n' "$excl" | grep -qx "$f" || fail "$f is not in 'bin/keys excluded'"
done

# everything a lane reads: the key moves, each file on its own
for f in skills/leanto/SKILL.md npm/leanto/README.md templates/agents.md Leanto/Core/Core.lean bin/test lakefile.toml apps/billing/vectors/SHA256SUMS \
         tests/lanes/build.sh tests/fixtures/small/rust/Cargo.toml templates/README.md proposals/Consent.lean; do
  [ -f "$f" ] || fail "$f does not exist (update this list)"
  printf '%s\n' "$excl" | grep -qx "$f" && fail "$f is in 'bin/keys excluded' but lanes read it"
  echo x >> "$f"; commit "edit $f"
  [ "$(h)" != "$base" ] || fail "an edit to $f did not change the key"
  git reset -q --hard HEAD~1
  [ "$(h)" = "$base" ] || fail "reverting $f did not restore the key"
done
# comments and blank lines: outside the key, in every language; strings,
# Lean doc comments and code that looks like a comment marker stay in it
same() { # same <file> <text to append>: the key does not move
  printf '%s' "$2" >> "$1"; commit "comment in $1"
  [ "$(h)" = "$base" ] || fail "a comment or blank line in $1 changed the key: $2"
  git reset -q --hard HEAD~1; }
moves() { # moves <file> <text to append>: the key moves
  printf '%s' "$2" >> "$1"; commit "code in $1"
  [ "$(h)" != "$base" ] || fail "an edit to $1 did not change the key: $2"
  git reset -q --hard HEAD~1; }
same Leanto/Core/Core.lean $'\n-- a note\n\n/-! a module note -/\n/- a block\n /- nested -/ -/\n'
moves Leanto/Core/Core.lean $'\n/-- a doc comment -/\ndef keysProbe : String := "x"\n'
moves Leanto/Core/Core.lean $'\ndef keysProbe : String := "-- not a comment"\n'
same Leanto/Backend/TypeScript/rt.ts $'\n// a note\n/* a block */\n'
moves Leanto/Backend/TypeScript/rt.ts $'\nconst keysProbe = "// not a comment";\n'
same Leanto/Backend/Rust/rt.rs $'\n// a note\n/// a doc note\n'
moves Leanto/Backend/Rust/rt.rs $'\nconst KEYS_PROBE: &str = r#"// not a comment"#;\n'
same Leanto/Backend/Java/Rt.java $'\n// a note\n'
same Leanto/Backend/Go/rt/rt.go $'\n// a note\n'
same Leanto/Backend/Python/rt.py $'\n# a note\n'
moves Leanto/Backend/Python/rt.py $'\nKEYS_PROBE = "# not a comment"\n'
same Leanto/Backend/Ruby/rt.rb $'\n# a note\n'
same bin/test $'\n# a note\n'
moves bin/test $'\necho "# not a comment" > /dev/null\n'
moves bin/test $'\ncat <<EOF > /dev/null\n# a heredoc line\nEOF\n'

# lanekey: a lane's own files move only its key; shared code moves every key;
# every path a lane owns exists (a renamed directory would silently drop out)
for l in $(bin/keys lanes); do
  for p in $(bin/keys own "$l"); do [ -e "$p" ] || fail "lane $l owns $p, which does not exist (update own in bin/keys)"; done
done
keys() { for l in init ts apps; do bin/keys lanekey "$l" s; done; }
k0="$(keys)"
echo x >> tests/init/run.sh
k1="$(keys)"; git checkout -q tests/init/run.sh
[ "$(echo "$k1" | sed -n 1p)" != "$(echo "$k0" | sed -n 1p)" ] || fail "editing tests/init did not change init's key"
[ "$(echo "$k1" | sed -n '2,3p')" = "$(echo "$k0" | sed -n '2,3p')" ] || fail "editing tests/init changed another lane's key"
echo x >> Leanto/Core/Core.lean
k2="$(keys)"; git checkout -q Leanto/Core/Core.lean
for i in 1 2 3; do
  [ "$(echo "$k2" | sed -n ${i}p)" != "$(echo "$k0" | sed -n ${i}p)" ] || fail "editing the compiler left a lane key unchanged"
done
[ "$(bin/keys lanekey ts s)" != "$(bin/keys lanekey ts t)" ] || fail "the salt does not change the key"
[ "$(keys)" = "$k0" ] || fail "reverting did not restore the keys"

# the prose a lane reads is in that lane's key, and in no other's (the
# kernel-checked CI keys are keyed per lane too)
pk() { for l in checks site ts; do bin/keys cikey "$l"; done; }
p0="$(pk)"
echo x >> README.md; p1="$(pk)"; git checkout -q README.md
[ "$(echo "$p1" | sed -n 1p)" != "$(echo "$p0" | sed -n 1p)" ] || fail "an edit to README.md did not change the checks key (tests/links reads it)"
[ "$(echo "$p1" | sed -n 2p)" != "$(echo "$p0" | sed -n 2p)" ] || fail "an edit to README.md did not change the site key (demo/check reads it)"
[ "$(echo "$p1" | sed -n 3p)" = "$(echo "$p0" | sed -n 3p)" ] || fail "an edit to README.md changed the ts key"
echo x >> docs/guide.md; p2="$(pk)"; git checkout -q docs/guide.md
[ "$(echo "$p2" | sed -n 1p)" != "$(echo "$p0" | sed -n 1p)" ] || fail "an edit to docs/guide.md did not change the checks key"
[ "$(echo "$p2" | sed -n '2,3p')" = "$(echo "$p0" | sed -n '2,3p')" ] || fail "an edit to docs/guide.md changed the site or ts key"
echo x >> .github/workflows/verify.yml; p3="$(pk)"; git checkout -q .github/workflows/verify.yml
[ "$(echo "$p3" | sed -n 1p)" != "$(echo "$p0" | sed -n 1p)" ] || fail "an edit to a workflow did not change the checks key"
[ "$(echo "$p3" | sed -n '2,3p')" = "$(echo "$p0" | sed -n '2,3p')" ] || fail "an edit to a workflow changed a lane that does not read it"
[ "$(bin/keys cikey ts)" != "$(bin/keys lanekey ts "image=x checks=1 full=0")" ] || fail "the CI key is a plain lane key"
[ "$(pk)" = "$p0" ] || fail "reverting did not restore the CI keys"

echo "tests/keys: prose and comments are outside the lane keys, everything a lane reads is in them"
