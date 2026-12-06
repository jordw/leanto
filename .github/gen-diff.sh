#!/usr/bin/env bash
# CI (.github/workflows/test.yml), after bin/test: how this commit's generated
# code (the working tree, bin/gen --list) differs from its parent's, as
# Markdown for the job summary. The parent's tree is the `gen` artifact of
# its successful test run; a parent from before bin/gen has it committed.
# Informational: never fails the job.
set -uo pipefail
parent="$(git rev-parse --verify --quiet HEAD^1)" || { echo "gen diff: no parent commit in this checkout"; exit 0; }
short="$(git rev-parse --short "$parent")"
echo "### Generated code: $short (parent) → this commit"
if git cat-file -e "$parent:bin/gen" 2>/dev/null; then
  dl="${RUNNER_TEMP:-/tmp}/gen-parent"
  rm -rf "$dl"; mkdir -p "$dl/tree"
  run="$(gh run list --workflow test.yml --commit "$parent" --status success --limit 1 \
    --json databaseId -q '.[0].databaseId' 2>/dev/null)"
  if [ -z "$run" ]; then echo "No successful test run of $short, so no generated tree to compare with."; exit 0; fi
  if ! gh run download "$run" -n gen -D "$dl" > /dev/null 2>&1 || ! tar -xzf "$dl/gen.tar.gz" -C "$dl/tree"; then
    echo "Could not download the generated tree of $short (test run $run)."; exit 0
  fi
  base="$dl/tree"
else
  base="$parent"
fi
echo '```'
bin/gen-diff --no-gen "$base" 2>&1
echo '```'
exit 0
