cd /work/dev
lake build -q leanto Small.Fixtures.Callbacks 2>&1 | grep -v "^warning\|Hint\|Note\|apply\|^$\|Replayed" | head -30
rm -rf /tmp/sc; mkdir -p /tmp/sc
args=""; for l in ts py rb go java rs; do args="$args --to $l --out /tmp/sc/$l"; done
lake exe leanto --root .. gen Small.Fixtures.Callbacks $args --no-codecs > /tmp/sc/gen.out 2>&1; echo exit $?
grep -v "^leanto: \(transl\|proved\|proving\|typescript\)" /tmp/sc/gen.out | grep -B1 -A6 "error" | head -30
grep -n "function shift" -A4 /tmp/sc/ts/Small/Fixtures/Callbacks.ts; grep -n "def shift" -A10 /tmp/sc/py/small/fixtures/callbacks.py | tail -4; grep -n "label" -A6 /tmp/sc/java/small/fixtures/Callbacks.java | head -12
