#!/usr/bin/env bash
# The machines convention (`leanto machines check`, Leanto/Cli/MachinesCmd.lean):
#   bash tests/machine/machines-cmd.sh
# A small host project (tests/machine/project, a file of its own) with a
# model folder (`Counter/`, its `Machine.lean` beside `Api.lean`), a
# `Machines/Combined/` folder, both tiers, a mutant that fails right
# (`deployWaitBroken`), a mutant that fails wrong (`wrongMutant`), and a
# vacuous trigger (`vacuousMachine`). The fixture is copied to scratch and
# its leanto requirement pointed at this checkout. Every expected line,
# verdict and exit code derives from Lean's own run of the same checks
# (tests/machine/MachinesCmdAnswers.lean); nothing is typed here beyond
# picking which of Lean's lines to look for.
set -uo pipefail
. tests/lanes/lib.sh
root="$PWD"
d="$(mktemp -d -t leanto-machines-cmd.XXXXXX)"; trap 'rm -rf "$d"' EXIT
fail=0
bad() { echo "FAIL: $*"; fail=1; }
ok() { echo "ok: $*"; }
proj="$d/project"; mkdir -p "$proj"
cp -R "$root/tests/machine/project/." "$proj/"
sed -i "s|path = \"../../..\"|path = \"$root\"|" "$proj/lakefile.toml"
grep -q "path = \"$root\"" "$proj/lakefile.toml" || { echo "FAIL: lakefile path rewrite"; exit 1; }
cp "$root/lean-toolchain" "$proj/lean-toolchain"

(cd "$proj" && lake build Counter MachinesCombined VacuousCase WrongCase) > "$d/build.log" 2>&1 \
  || { bad "fixture build failed"; cat "$d/build.log"; exit 1; }
(cd "$proj" && lake env lean "$root/tests/machine/MachinesCmdAnswers.lean") > "$d/lean.txt" 2> "$d/lean.err" \
  || { bad "Lean evaluation of the fixtures failed"; cat "$d/lean.err"; exit 1; }

section() { # section marker file: lines after the marker, up to the next marker/verdict
  awk -v m="$1" 'found && /^== .* ==$/ {exit} found && /^verdict / {exit} found {print} $0 == m {found=1}' "$2"
}
contains_section() { # cli-file key: Lean's text, line for line, in the CLI file
  local want="$d/$2.want"
  # (of a mutant that fails as it should, the CLI says so where Lean's text has FAIL)
  section "== $2 ==" "$d/lean.txt" | sed -E 's/(Counter\.deployWaitBroken): FAIL /\1: failed, as expected: /' > "$want"
  [ -s "$want" ] || { bad "$1: Lean printed no answer for $2"; return; }
  if awk '
       NR == FNR { pat[++n] = $0; next }
       {
         if ($0 == pat[i + 1]) i++; else if ($0 == pat[1]) i = 1; else i = 0
         if (i == n) { found = 1; exit }
       }
       END { exit(found ? 0 : 1) }' "$want" "$1"
  then ok "$1 contains Lean's $2 text"; else bad "$1: output differs from Lean's $2 text"; fi
}
verdict_code() { # from a Lean verdict line: 0 ok, 3 inconclusive, 1 otherwise
  local v
  v="$(awk -v k="$1" '$1 == "verdict" && $2 == k {print; exit}' "$d/lean.txt")"
  [ -n "$v" ] || { echo 99; return; }
  if printf '%s' "$v" | grep -q 'inconclusive=true'; then echo 3
  elif printf '%s' "$v" | grep -q 'ok=true'; then echo 0
  else echo 1; fi
}

# 1. Default run: routine tier (from leanto.toml), jobs from leanto.toml.
if leanto --root "$proj" machines check > "$d/main.txt" 2> "$d/main.err"; then code=0; else code=$?; fi
[ "$code" -eq 0 ] || { bad "main run: exit $code, want 0"; cat "$d/main.txt" "$d/main.err"; }
for k in counter deployWait deployWaitBroken sweep toggleSym; do contains_section "$d/main.txt" "$k"; done
grep -q 'Counter.counterExtended: OK' "$d/main.txt" && bad "main run: extended machine ran at the routine tier" || true
grep -q 'results hold only within each machine.s stated bounds' "$d/main.txt" \
  || bad "main run: bounds summary missing"
grep -q 'symmetry: Machines.Combined.toggleSym: audited' "$d/main.txt" \
  || bad "main run: symmetry summary for toggleSym missing"
grep -q 'leanto machines check: 5 machine(s) (5 routine, 0 extended; tier routine), 1 mutant(s), 2 job(s)' "$d/main.txt" \
  || { bad "main run: summary counts differ from Lean's verdicts"; cat "$d/main.txt"; }
# The mutant's expected failure, as Lean names it (kind/prop on its verdict line).
v="$(awk '$1 == "verdict" && $2 == "deployWaitBroken" {print; exit}' "$d/lean.txt")"
printf '%s' "$v" | grep -q 'kind=liveness' || bad "deployWaitBroken: Lean's verdict is not a liveness failure: $v"
[ "$(verdict_code deployWait)" -eq 0 ] && [ "$(verdict_code counter)" -eq 0 ] \
  || bad "Lean verdicts for the passing machines are not passes"
ok "main run: routine machines, mutant fails as expected, extended skipped"

# 2. Extended tier includes routine.
if leanto --root "$proj" machines check --tier extended > "$d/ext.txt" 2> "$d/ext.err"; then code=0; else code=$?; fi
[ "$code" -eq 0 ] || { bad "extended run: exit $code, want 0"; cat "$d/ext.txt" "$d/ext.err"; }
contains_section "$d/ext.txt" counterExtended
grep -q 'Counter.counterExtended: OK (extended)' "$d/ext.txt" || bad "extended run: counterExtended line missing"
ok "extended run: routine + extended"

# 3. Positional selection by module, with --jobs 1.
if leanto --root "$proj" machines check --jobs 1 Counter.Machine > "$d/one.txt" 2> "$d/one.err"; then code=0; else code=$?; fi
[ "$code" -eq 0 ] || { bad "positional run: exit $code, want 0"; cat "$d/one.txt" "$d/one.err"; }
grep -q 'Counter.counter: OK (routine)' "$d/one.txt" || bad "positional run: counter missing"
grep -q 'Machines.Combined.sweep' "$d/one.txt" && bad "positional run: sweep ran unselected" || true
ok "positional run: only Counter.Machine's routine machines"

# 4. `leanto check <Module>` honours @[leanto_mutant] too.
if leanto --root "$proj" check Counter.Machine > "$d/check.txt" 2> "$d/check.err"; then code=0; else code=$?; fi
[ "$code" -eq 0 ] || { bad "leanto check: exit $code, want 0 (mutant fails as expected)"; cat "$d/check.txt" "$d/check.err"; }
grep -q 'Counter.deployWaitBroken: mutant of Counter.deployWait: fails as expected' "$d/check.txt" \
  || bad "leanto check: mutant verdict missing"
ok "leanto check honours the mutant"

# 5. The vacuous trigger fails, with Lean's kind/prop.
wantcode="$(verdict_code vacuous)"
if leanto --root "$proj" machines check VacuousCase.Machine > "$d/vac.txt" 2> "$d/vac.err"; then code=0; else code=$?; fi
[ "$code" -eq 1 ] && [ "$wantcode" -eq 1 ] || { bad "vacuous: exit $code (Lean verdict code $wantcode), want 1"; cat "$d/vac.txt" "$d/vac.err"; }
grep -q 'trigger never reached: vacuous' "$d/vac.txt" || bad "vacuous: no vacuous-trigger failure printed"
contains_section "$d/vac.txt" vacuous
ok "vacuous trigger: FAIL (trigger never reached: vacuous), exit 1"

# 6. The wrong mutant fails the run.
wantcode="$(verdict_code wrongMutant)"
if leanto --root "$proj" machines check WrongCase.Machine > "$d/wrong.txt" 2> "$d/wrong.err"; then code=0; else code=$?; fi
[ "$code" -eq 1 ] && [ "$wantcode" -eq 1 ] || { bad "wrong mutant: exit $code (Lean verdict code $wantcode), want 1"; cat "$d/wrong.txt" "$d/wrong.err"; }
grep -q 'FAIL mutant failed differently' "$d/wrong.txt" || bad "wrong mutant: no failed-differently verdict"
contains_section "$d/wrong.txt" wrongMutant
ok "wrong mutant: FAIL (failed differently), exit 1"

# 7. Elaborate-time refusals: unknown machine, unknown property.
if (cd "$proj" && lake build BadCase) > "$d/bad.log" 2>&1; then bad "Bad mutant (unknown of) built"
elif grep -q 'no such machine' "$d/bad.log"; then ok "mutant naming an unknown machine refused at elaboration"
else bad "Bad mutant: refusal does not name the unknown machine"; cat "$d/bad.log"; fi
if (cd "$proj" && lake build BadPropCase) > "$d/badprop.log" 2>&1; then bad "BadProp mutant (unknown fails) built"
elif grep -q 'names no property' "$d/badprop.log"; then ok "mutant naming an unknown property refused at elaboration"
else bad "BadProp mutant: refusal does not name the unknown property"; cat "$d/badprop.log"; fi

[ $fail = 0 ] || exit 1
echo "machines check: discovery, tiers, jobs, mutants (right and wrong), vacuous trigger, elaborate-time refusals"
