#!/usr/bin/env bash
# CI (.github/workflows/slow.yml, job gen): how this run's generated code (the
# working tree, bin/gen --list) differs from the previous successful run's
# `gen` artifact, as Markdown for the job summary. Locally, bin/gen-diff <rev>
# does the same against any revision. Informational: never fails the job.
set -uo pipefail
dl="${RUNNER_TEMP:-/tmp}/gen-previous"
rm -rf "$dl"; mkdir -p "$dl/tree"
# the newest successful run of this workflow on this branch, before this one,
# that kept a generated tree
prev="$(gh api "repos/{owner}/{repo}/actions/workflows/slow.yml/runs?branch=${GITHUB_REF_NAME:-main}&status=success&per_page=20" \
  -q ".workflow_runs[] | select(.id != ${GITHUB_RUN_ID:-0}) | \"\(.id) \(.head_sha)\"" 2>/dev/null |
  while read -r id sha; do
    if gh api "repos/{owner}/{repo}/actions/runs/$id/artifacts?name=gen" -q '.artifacts[0].id' 2>/dev/null | grep -q .; then
      echo "$id $sha"; break
    fi
  done)"
if [ -z "$prev" ]; then echo "No earlier successful run with a generated tree to compare with."; exit 0; fi
read -r run sha <<< "$prev"
echo "### Generated code: ${sha:0:9} (run $run) → $(git rev-parse --short HEAD)"
if ! gh run download "$run" -n gen -D "$dl" > /dev/null 2>&1 || ! tar -xzf "$dl/gen.tar.gz" -C "$dl/tree"; then
  echo "Could not download the generated tree of run $run."; exit 0
fi
echo '```'
bin/gen-diff --no-gen "$dl/tree" 2>&1
echo '```'
exit 0
