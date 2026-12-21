#!/usr/bin/env bash
# Rehearse release.yml's tag-only jobs (assemble, preflight, publish)
# locally, without publishing: build dist/ with bin/release, fake the
# other-platform tarballs by copying the linux one under their names
# (plumbing only -- the bytes are linux binaries, and the checks below
# only name them), then run each job's `run:` steps verbatim (extracted
# from release.yml, so the rehearsal cannot drift from the workflow),
# with GITHUB_REF_NAME=v<version>. The `gh release create` step is
# printed, not run. The "full suite passed on the tagged commit" step is
# reported and skipped: it asks GitHub for the pushed commit's verify.yml run,
# which a local tree does not have.
# Run in the dev container (verify.yml's release job does):
#   bin/dev bash tests/release/rehearse.sh [<scratch>]
set -euo pipefail
cd "$(dirname "$0")/../.."
scratch="${1:-${TMPDIR:-/tmp}/leanto-release-rehearse}"
rm -rf "$scratch"; mkdir -p "$scratch/runner_temp"
export GITHUB_REF_NAME="v$(sed -n 's/^version = "\(.*\)"/\1/p' lakefile.toml)"
export GITHUB_ENV="$scratch/github_env"; : > "$GITHUB_ENV"
export RUNNER_TEMP="$scratch/runner_temp"
fail() { echo "rehearse: $*" >&2; exit 1; }

if [ "${REHEARSE_SKIP_RELEASE:-}" = 1 ]; then
  echo "== rehearse: REHEARSE_SKIP_RELEASE=1: using the existing dist/"
else
  echo "== rehearse: bin/release (linux-x64 tarball; needs docker on the host, so run this on the host, not in bin/dev)"
  bin/release > "$scratch/bin-release.log" 2>&1 || { tail -n 30 "$scratch/bin-release.log"; fail "bin/release failed"; }
fi
version="${GITHUB_REF_NAME#v}"
src_tarball=$(ls dist/leanto-$version-*.tar.gz | head -n 1)
[ -n "$src_tarball" ] || fail "no dist/leanto-$version-*.tar.gz from bin/release"
for p in linux-x64 linux-arm64 darwin-arm64; do
  [ "dist/leanto-$version-$p.tar.gz" = "$src_tarball" ] || cp "$src_tarball" "dist/leanto-$version-$p.tar.gz"
done
# Lake's build archive (no version in its name), likewise faked for the
# platforms this machine is not
src_archive=$(ls dist/leanto-[!0-9]*.tar.gz | head -n 1)
[ -n "$src_archive" ] || fail "no dist/leanto-<platform>.tar.gz (Lake's build archive) from bin/release"
for t in x86_64-unknown-linux-gnu aarch64-unknown-linux-gnu arm64-apple-darwin; do
  [ "dist/leanto-$t.tar.gz" = "$src_archive" ] || cp "$src_archive" "dist/leanto-$t.tar.gz"
done
ls dist

PYBIN=$(command -v python3 || command -v python)
extract() { # extract <job> <step-names joined by |>: write one .sh per step, print filenames
  "$PYBIN" - "$1" "$2" "$scratch" <<'PYEOF'
import re, sys, pathlib
job, want, scratch = sys.argv[1], sys.argv[2].split("|"), pathlib.Path(sys.argv[3])
lines = pathlib.Path(".github/workflows/release.yml").read_text().splitlines()
start = next(i for i, l in enumerate(lines) if l == f"  {job}:")
end = next((i for i in range(start + 1, len(lines)) if re.match(r"^  [a-z-]+:\s*$", lines[i])), len(lines))
steps, cur, buf = {}, None, None
def flush():
    global cur, buf
    if cur is not None and buf is not None: steps[cur] = buf
    buf = None
for l in lines[start:end]:
    m = re.match(r"^      - name: (.*)$", l)
    if m:
        flush()
        cur = m.group(1).strip()
        continue
    m = re.match(r"^        run: (.*)$", l)
    if m and cur is not None:
        if m.group(1).strip() == "|":
            buf = []
        else:
            steps[cur] = [m.group(1).strip()]
            buf = None
        continue
    if buf is not None:
        if l.strip() == "":
            buf.append("")
        elif l.startswith("          "):
            buf.append(l[10:])
        else:
            flush()
            cur = None
flush()
scratch.mkdir(parents=True, exist_ok=True)
for name in want:
    if name not in steps: sys.exit(f"step not found in {job}: {name} (have: {sorted(steps)})")
    n = re.sub(r"[^A-Za-z0-9]+", "-", name).strip("-")
    (scratch / f"{job}-{n}.sh").write_text("\n".join(steps[name]) + "\n")
    print(f"{job}-{n}.sh")
PYEOF
}

run_steps() { # run_steps <job> <step names...>: run each extracted block, honouring GITHUB_ENV
  job=$1; shift
  names=$(printf '%s|' "$@")
  extract "$job" "${names%|*}" > "$scratch/$job-steps.txt"
  while IFS= read -r f; do
    stepfile="$scratch/$f"
    case "$f" in
      *Publish-the-GitHub-release*)
        echo "== rehearse: publish step NOT run; it would run:"
        pre=""; case "$version" in *-*) pre=" --prerelease" ;; esac
        echo "   gh release create \"$GITHUB_REF_NAME\" dist/*.tar.gz dist/SHA256SUMS --title \"leanto $version\" --notes-file notes.md --verify-tag$pre"
        continue ;;
    esac
    case "$f" in
      *The-full-suite-passed-on-the-tagged-commit*)
        echo "== rehearse: SKIP ($f: needs the pushed commit's verify.yml run)"
        continue ;;
    esac
    echo "== rehearse: $f"
    set +e
    ( set -a; [ -s "$GITHUB_ENV" ] && . "$GITHUB_ENV"; set +a; VERSION="$version"; bash -e "$stepfile" )
    rc=$?
    set -e
    [ $rc -eq 0 ] || fail "step $f failed (exit $rc)"
  done < "$scratch/$job-steps.txt"
}

# pull the step lists straight from the workflow by name
run_steps assemble \
  "The full suite passed on the tagged commit (verify.yml)" \
  "The tag names lakefile.toml's version, and CHANGELOG.md has its section" \
  "Checksums (SHA256SUMS of the release's files)"
run_steps preflight \
  "The release's files are the ones SHA256SUMS names" \
  "The tag names lakefile.toml's version; every tarball is there"
run_steps publish \
  "The full suite passed on the tagged commit (verify.yml)" \
  "The files are the ones preflight checked (SHA256SUMS)" \
  "The tag names lakefile.toml's version" \
  "Release notes from CHANGELOG.md" \
  "Publish - the GitHub release (the files and SHA256SUMS of dist/)"
[ -s notes.md ] && { echo "== rehearse: release notes (first lines):"; head -n 5 notes.md; rm -f notes.md; }
echo "rehearse: assemble + preflight passed; publish dry-run printed; nothing was published"
