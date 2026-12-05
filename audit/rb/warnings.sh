#!/bin/sh
# Load every generated Ruby file (committed snapshots, the billing app and
# these probes) with every warning category on, YJIT on, and string literals
# frozen; print any warning. Run: bin/dev sh audit/rb/warnings.sh
cd "$(dirname "$0")/../.."
for f in $(find tests/rb/gen apps/billing/gen/rb tests/host/gen/rb audit/rb/gen -name '*.rb' | sort); do
  case "$f" in audit/rb/gen/probe/names.rb) continue;; esac  # does not load (REPORT.md)
  out="$(ruby --yjit -w -W:deprecated -W:performance -W:experimental --enable-frozen-string-literal \
    -e 'require File.expand_path(ARGV[0])' "$f" 2>&1)"
  [ -n "$out" ] && printf '%s\n%s\n' "== $f" "$out"
  out="$(ruby --parser=parse.y -wc "$f" 2>&1 >/dev/null)"
  [ -n "$out" ] && printf '%s\n%s\n' "== parse.y $f" "$out"
done
echo "warnings sweep done"
