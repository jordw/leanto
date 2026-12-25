#!/bin/bash
# Rust: a constructor with the name of another model's type, in a type made of itself and in one that isn't. The file is accepted,
# compiles, and frees and answers as it should (tests/fixtures/small/Fixtures/Models/FreeChain, FreeParts).
#   bash tests/genout/free-across.sh <scratch>   (lane genout)
set -euo pipefail
. tests/lanes/lib.sh
d="$1/free-across"; rm -rf "$d"; mkdir -p "$d"
P=tests.fixtures.small.Fixtures.Models
dev_build $P.FreeChain.Api
for m in FreeParts FreeChain; do
  leanto gen $P.$m.Api --to rs --out "$d/rs" --crate-name across > "$d/log" 2>&1 || { cat "$d/log"; exit 1; }
done
# (the expected answers are Lean's)
cat > "$d/Answers.lean" <<L
import $P.FreeChain.Api
open Small.Fixtures.Models.FreeChain
#eval IO.println s!"{sum (chain 5 .empty)} {sum (.two (chain 3 .empty) (chain 4 .empty))} {slot (.item ⟨7⟩ 5)} {slot .none}"
L
(cd dev && lake env lean "$d/Answers.lean") > "$d/lean.txt"
mkdir -p "$d/rs/examples"
cat > "$d/rs/examples/across.rs" <<'R'
use across::rt::Nat;
use across::tests::fixtures::small::fixtures::models::{free_chain::api::*, free_parts::api::Item};
use std::sync::Arc;
fn main() {
    let n = |n: u64| Nat::from(n);
    let two = Node::Two { l: Arc::new(chain(n(3), Node::Empty)), r: Arc::new(chain(n(4), Node::Empty)) };
    println!("{} {} {} {}", sum(&chain(n(5), Node::Empty)), sum(&two), slot(&Slot::Item { x: Item { id: n(7) }, n: n(5) }), slot(&Slot::None));
    // (freed on a small stack)
    std::thread::Builder::new().stack_size(64 << 10).spawn(move || drop(chain(n(300_000), Node::Empty))).unwrap().join().unwrap();
}
R
(cd "$d/rs" && cargo clippy -q --color never -- -D warnings && cargo run -q --color never --release --example across) > "$d/rust.txt"
diff "$d/lean.txt" "$d/rust.txt"
echo "genout free across: passed"
