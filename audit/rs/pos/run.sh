#!/bin/sh
# bin/dev sh audit/rs/pos/run.sh : Lean's String.Pos.Raw functions and
# searches against runtime/rs/rt.rs at every byte offset (the `next` lines are
# Lean only: leanto writes `next` in Lean, Leanto.Impl).
set -eu
cd "$(dirname "$0")"
(cd .. && lake env lean --run pos/PosLean.lean) | grep -v '^next' > lean.out
CARGO_TARGET_DIR=/work/.lake/rs-target cargo run -q --offline --release --bin audit_pos > rs.out
diff lean.out rs.out && echo "pos: all $(wc -l < lean.out) lines agree"
