#!/bin/bash
# What `gen` may do to files already in --out (Leanto/Cli/Main.lean, writeOut):
#   bash tests/genout/run.sh <scratch>      (from tests/lanes/build.sh, in /work)
# A file leanto did not write (not in .leanto-files) at a path it now
# generates stops the run, naming it, unless it is byte-identical; the
# refusal, like a target that is a directory, comes before any stale file is
# removed or any file written. Files the manifest lists are leanto's own and
# are rewritten or removed; files at other paths are left alone.
set -euo pipefail
base="${1:?usage: bash tests/genout/run.sh <scratch>}"
. tests/lanes/lib.sh
d="$base/genout"; rm -rf "$d"; mkdir -p "$d"
A=tests.fixtures.machine.ContractPositions      # writes tests/fixtures/machine/contract_positions.py, and rt.py
B=tests.fixtures.machine.ContractPositionsLib   # writes tests/fixtures/machine/contract_positions_lib.py, and rt.py
P=tests/fixtures/machine/contract_positions.py; K=rt.py
# a file B wrote in an earlier run and no longer writes: in the manifest as B's
O=tests/fixtures/machine/old.py
fail=0
bad() { echo "FAIL: $*"; fail=1; }
ok() { echo "ok: $*"; }
gen() { leanto gen "$1" --to py --out "$2" > "$d/log" 2>&1; }
tree() { (cd "$1" && find . -type f | sort | xargs cksum); }
stale() { echo "# old" > "$1/$O"; printf '%s\t%s\n' "$O" "$B" >> "$1/.leanto-files"; }

# 1. a file of the user's at a generated path, no manifest: refused, nothing written
o="$d/user"; mkdir -p "$o"; echo "# mine" > "$o/$K"
if gen $B "$o"; then bad "user file: gen exited 0"
elif ! grep -q "$o/$K" "$d/log"; then bad "user file: the error does not name $K"; cat "$d/log"
elif [ "$(cat "$o/$K")" != "# mine" ]; then bad "user file: $K was overwritten"
elif [ "$(find "$o" -type f | wc -l)" -ne 1 ]; then bad "user file: other files were written"
else ok "a file leanto did not write is refused by name, and nothing is written"; fi

# 2. the same file, byte-identical to what gen writes: accepted
o2="$d/same"; gen $B "$o2"; rm "$o2/.leanto-files"
if gen $B "$o2" && [ -f "$o2/.leanto-files" ]; then ok "an identical file not in the manifest is accepted"
else bad "identical file: refused"; cat "$d/log"; fi

# 3. a file the manifest lists is leanto's: an edit is overwritten, a file the
# module no longer writes removed; another module's files and the user's stay
o3="$d/own"; gen $A "$o3"; gen $B "$o3"; stale "$o3"; echo "# edit" >> "$o3/$K"; echo "notes" > "$o3/notes.txt"
if gen $B "$o3" && ! grep -q '# edit' "$o3/$K" && [ ! -e "$o3/$O" ] && [ -f "$o3/$P" ] && [ -f "$o3/notes.txt" ]; then
  ok "listed files are rewritten, stale ones removed, another module's and others left alone"
else bad "own files: $(ls -R "$o3" | tr '\n' ' ')"; cat "$d/log"; fi

# 4. a refusal removes no stale file: $K dropped from the manifest and changed
o4="$d/stale"; gen $B "$o4"; stale "$o4"; grep -vF "$K	" "$o4/.leanto-files" > "$d/m" && mv "$d/m" "$o4/.leanto-files"
echo "# mine" > "$o4/$K"; before="$(tree "$o4")"
if gen $B "$o4"; then bad "stale + user file: gen exited 0"
elif [ "$(tree "$o4")" != "$before" ]; then bad "stale + user file: the tree changed"
else ok "a refused run leaves the stale files and the manifest as they were"; fi

# 5. a target that is a directory: refused before the stale file is removed
o5="$d/dir"; gen $B "$o5"; stale "$o5"; rm "$o5/$K"; mkdir "$o5/$K"; before="$(tree "$o5")"
if gen $B "$o5"; then bad "directory target: gen exited 0"
elif [ "$(tree "$o5")" != "$before" ]; then bad "directory target: the tree changed ($O removed?)"
else ok "a directory at a target path is refused before anything changes"; fi

# 6. a write fails partway (the target directory is read-only): the stale file
# and the manifest stay as they were, and no staging directory is left behind
o6="$d/fail"; gen $B "$o6"; stale "$o6"; chmod 555 "$o6/tests/fixtures/machine"; before="$(tree "$o6")"
if gen $B "$o6"; then
  chmod 755 "$o6/tests/fixtures/machine"; bad "write failure: gen exited 0"
else
  chmod 755 "$o6/tests/fixtures/machine"
  if [ "$(tree "$o6")" != "$before" ]; then bad "write failure: the tree changed ($O removed?)"
  elif [ -n "$(find "$o6" -maxdepth 1 -name '.leanto-stage-*' -print -quit)" ]; then
    bad "write failure: staging directory left behind"
  else ok "a write failure leaves the stale file, the manifest and no staging directory"; fi
fi

# 7. several targets sharing one --out: written merged, neither target's
# files are stale-deleted by the other's write (and a rerun keeps both)
o7="$d/shared"
if leanto gen $B --to py --out "$o7" --to ts --out "$o7" > "$d/log" 2>&1 \
   && [ -f "$o7/$K" ] && [ -f "$o7/rt.ts" ] && [ -f "$o7/tests/fixtures/machine/contract_positions_lib.py" ]; then
  if leanto gen $B --to py --out "$o7" --to ts --out "$o7" > "$d/log" 2>&1 \
     && [ -f "$o7/$K" ] && [ -f "$o7/rt.ts" ]; then
    ok "targets sharing an --out coexist, on first write and on rerun"
  else bad "shared --out: a rerun deleted a target's files"; cat "$d/log"; fi
else bad "shared --out: a target's files are missing after gen"; cat "$d/log"; ls -R "$o7" 2>/dev/null; fi

[ $fail -eq 0 ] && echo "genout: all cases passed" || { echo "genout: FAILED"; exit 1; }
