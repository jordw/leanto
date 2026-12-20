cd /work/dev
lake build -q Small.Fixtures.Callbacks 2>&1 | grep -v warning | head -3
rm -rf /tmp/sc; mkdir -p /tmp/sc
lake exe leanto --root .. gen Small.Fixtures.Callbacks --to ts --out /tmp/sc/ts --emit-schema /tmp/sc/schema.json 2>&1 | grep -v "^leanto: \(translat\|proved\|proving\|typescript\)" | head -20
ls /tmp/sc /tmp/sc/ts; grep -c twice /tmp/sc/schema.json; grep -n "twice\|json\|Json" -i /tmp/sc/ts/Small/Fixtures/Callbacks.ts | head
