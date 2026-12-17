#!/usr/bin/env bash
# Rehearse release.yml's tag-only jobs (assemble, preflight, publish)
# locally, without publishing: build dist/ with bin/release, fake the
# other-platform tarballs by copying the linux one under their names
# (plumbing only -- the bytes are linux binaries, and the checks below
# only name them), then run each job's `run:` steps verbatim (extracted
# from release.yml, so the rehearsal cannot drift from the workflow),
# with GITHUB_REF_NAME=v<version>. The `gh release create` step is
# printed, not run. The bin/stamp check step is reported and skipped:
# it verifies the pushed tag's stamp, which a local tree may not have.
# Run in the dev container (slow.yml's release job does):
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
for p in linux-arm64 darwin-arm64; do
  cp "dist/leanto-$version-linux-x64.tar.gz" "dist/leanto-$version-$p.tar.gz"
done
ls dist

extract() { # extract <job> <step-name...> : print the run blocks, one file per step
  python3 - "$1" "$2" "$scratch" <<'PY'
import re, sys, pathlib
job, want, scratch = sys.argv[1], sys.argv[2].split("|"), pathlib.Path(sys.argv[3])
lines = pathlib.Path(".github/workflows/release.yml").read_text().splitlines()
# job span: from "  <job>:" to the next job at the same indent
start = next(i for i, l in enumerate(lines) if l == f"  {job}:")
end = next((i for i in range(start + 1, len(lines)) if re.match(r"^  [a-z-]+:\s*$", lines[i]) or lines[i].startswith("jobs:")), len(lines))
steps, cur, block = {}, None, None
for l in lines[start:end]:
    m = re.match(r"^      - name: (.*)$", l)
    if m:
        if cur and block is not None: steps[cur] = block
        cur, block = m.group(1).strip(), None
        continue
    m = re.match(r"^        run: \|$", l)
    if m and cur: block = []
    elif block is not None:
        if l.strip() == "" : block.append("")
        elif l.startswith("          "): block.append(l[10:])
        else:
            steps[cur] = block; cur, block = None, None
if cur and block is not None: steps[cur] = block
scratch.mkdir(parents=True, exist_ok=True)
for name in want:
    if name not in steps: sys.exit(f"step not found in {job}: {name} (have: {sorted(steps)})")
    n = re.sub(r"[^A-Za-z0-9]+", "-", name).strip("-")
    (scratch / f"{job}-{n}.sh").write_text("\n".join(steps[name]) + "\n")
    print(f"{job}-{n}.sh")
PY
}

run_steps() { # run_steps <job> <step names...>: run each extracted block, honouring GITHUB_ENV
  job=$1; shift
  names=$(printf '%s|' "$@")
  for f in $(extract "$job" "${names%|*}" 2>/dev/null || extract "$job" "$names"); do :; done
  # extract prints one filename per line; iterate properly:
  extract "$job" "${names%|*}" > "$scratch/$job-steps.txt"
  while IFS= read -r f; do
    stepfile="$scratch/$f"
    case "$f" in
      *Publish-GitHub-release*|*Publish-the-GitHub-release*)
        echo "== rehearse: publish step NOT run; it would run:"
        echo "   gh release create \"$GITHUB_REF_NAME\" dist/*.tar.gz dist/SHA256SUMS --title \"leanto $version\" --notes-file notes.md --verify-tag"
        continue ;;
    esac
    if grep -q "bin/stamp check" "$stepfile"; then
      echo "== rehearse: SKIP ($f: bin/stamp check verifies the pushed tag's stamp)"
      continue
    fi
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
  "The tagged tree was verified (bin/stamp check)" \
  "The tag names lakefile.toml's version, and CHANGELOG.md has its section" \
  "Checksums (SHA256SUMS of the release's files)"
run_steps preflight \
  "The release's files are the ones SHA256SUMS names" \
  "The tag names lakefile.toml's version; every tarball is there"
run_steps publish \
  "The tagged tree was verified (bin/stamp check)" \
  "The files are the ones preflight checked (SHA256SUMS)" \
  "The tag names lakefile.toml's version" \
  "Release notes from CHANGELOG.md" \
  "Publish - the GitHub release (the files and SHA256SUMS of dist/)"
[ -s notes.md ] && { echo "== rehearse: release notes (first lines):"; head -n 5 notes.md; rm -f notes.md; }
echo "rehearse: assemble + preflight passed; publish dry-run printed; nothing was published"
