#!/bin/bash
# per-module Examples coverage with COV names; output to $1
cd /work/leanto
bin/dev sh -c 'cd /work/dev && for m in Cart Consent FeatureFlags Money ORSet Paxos Raft RaftKit Semver Validators; do echo "== $m"; lake exe leanto-target-ts coverage Examples.$m 2>&1 | grep -v "^ \|warning\|Replayed\|⚠"; done' > "$1" 2>&1
grep "covered" "$1" | awk '{s+=$1; t+=$3} END {print s" of "t}'
