#!/usr/bin/env bash
# The commands that an agent goes round with: `leanto lint`, `api --lang`, `eval --batch`, `models check --json` and `machines check
# --json`, and what a refused spec says, on a project with a callback run twice, a workflow in Api.lean and a failing machine.
#   bash tests/models/agent-commands.sh <scratch> rules|check   (lane models)
set -euo pipefail
. tests/lanes/lib.sh
part="$2"; d="$1/agent-commands-$2"; rm -rf "$d"; mkdir -p "$d/Tally" "$d/Escrow"
export LEANTO_GEN_CACHE_DIR="$d/cache"
fail() { echo "FAIL: $1"; cat "$d/log" "$d/err"; exit 1; }
cp lean-toolchain "$d/"
{ printf 'name = "agent"\n[[require]]\nname = "leanto"\npath = "/work"\n'; for m in Tally Escrow; do printf '[[lean_lib]]\nname = "%s"\nglobs = ["%s.+"]\n' $m $m; done; } > "$d/lakefile.toml"
{ echo "[out]"; for l in ts py rb go java rs; do echo "$l = \"gen/$l\""; done; echo "[defaults]"; echo 'targets = ["ts", "py", "rb", "go", "java", "rs"]'; } > "$d/leanto.toml"
cat > "$d/Tally/Api.lean" <<'L'
import Leanto
namespace Tally
structure Vote where
  who : String
  weight : Nat
inductive Outcome where
  | won (vote : Vote)
  | tied (votes : List Vote)
@[leanto] def total (vs : List Vote) : Nat := vs.foldl (fun t v => t + v.weight) 0
@[leanto] def outcome (vs : List Vote) : Outcome := match vs with | [v] => .won v | vs => .tied vs
@[leanto] def counts (vs : List Vote) : Leanto.Map String Nat := vs.foldl (fun m v => m.insert v.who (m.getD v.who 0 + v.weight)) {}
end Tally
L
cat > "$d/Tally/Spec.lean" <<'L'
import Tally.Api
namespace Tally.Spec
/-- No votes, no weight. -/
def totalNil : Prop := total [] = 0
def one : Prop := ∀ v, outcome [v] = .won v
def countsSorted : Prop := ∀ vs, (counts vs).Sorted
end Tally.Spec
L
cat > "$d/Tally/Proof.lean" <<'L'
import Tally.Spec
theorem Tally.totalNil : Tally.Spec.totalNil := rfl
theorem Tally.one : Tally.Spec.one := fun _ => rfl
theorem Tally.countsSorted : Tally.Spec.countsSorted := fun vs => by
  have h : ∀ (vs : List Tally.Vote) (m : Leanto.Map String Nat), m.Sorted → (vs.foldl (fun m (v : Tally.Vote) => m.insert v.who (m.getD v.who 0 + v.weight)) m).Sorted := by
    intro vs; induction vs with
    | nil => exact fun _ h => h
    | cons v vs ih => exact fun m h => ih _ (Leanto.Map.sorted_insert h _ _)
  exact h vs {} Leanto.Map.empty_sorted
L
cat > "$d/Tally/Machine.lean" <<'L'
import Leanto
namespace Tally
@[leanto_machine] def counter : Leanto.Machine Nat Bool where
  init := 0
  step s i := if s < 4 then some (if i then s + 2 else s + 1) else none
  inputs := [true, false]
  invariants := [⟨"atMostFour", fun s => s ≤ 4⟩]
@[leanto_machine] def fine : Leanto.Machine Nat Bool where
  init := 0
  step s _ := if s < 4 then some (s + 1) else none
  inputs := [true]
  invariants := [⟨"atMostFour", fun s => s ≤ 4⟩]
end Tally
L
cat > "$d/Escrow/Api.lean" <<'L'
import Leanto
namespace Escrow
@[leanto] def start (n : Nat) : Leanto.Step Nat Nat Nat := .await n n
@[leanto] def resume (s : Nat) (r : Nat) : Leanto.Step Nat Nat Nat := .done (s + r)
def workflow : Leanto.Workflow Nat Nat Nat Nat Nat := ⟨start, resume⟩
end Escrow
L
cat > "$d/Escrow/Spec.lean" <<'L'
import Escrow.Api
namespace Escrow.Spec
def oneRequest : Prop := ∀ n, (workflow.requests n []).length = 1
end Escrow.Spec
L
printf 'import Escrow.Spec\ntheorem Escrow.oneRequest : Escrow.Spec.oneRequest := fun _ => rfl\n' > "$d/Escrow/Proof.lean"
: > "$d/log"; : > "$d/err"
(cd "$d" && lake build -q leanto Leanto) > "$d/log" 2>&1 || fail "the build"
l() { (cd "$d" && lake exe leanto "$@") > "$d/log" 2> "$d/err"; }
says() { grep -qF -- "$1" "$d/log" "$d/err" || fail "no \"$1\""; }
j() { python - "$d/log" "$1" <<'P' || fail "json: $1"
import json,sys
o=json.load(open(sys.argv[1])); assert eval(sys.argv[2]),json.dumps(o,indent=1)[:3000]
P
}

if [ "$part" = rules ]; then

# lint: without a gen before it, and without a proof that is right
echo 'theorem Tally.wrong : (1 : Nat) = 2 := rfl' >> "$d/Tally/Proof.lean"
l lint || fail "lint"
says "Tally: 3 function(s) translate ("
[ ! -e "$d/gen" ] && [ ! -e "$d/Tally/schema.json" ] || fail "lint wrote something"
cp "$d/Tally/Api.lean" "$d/api"
sed -i 's/^end Tally/@[leanto] def twice (f : Nat → Nat) (n : Nat) : Nat := f n + f n\n@[leanto] def ok (n : Nat) : Nat := n\nend Tally/' "$d/Tally/Api.lean"
if l lint; then fail "lint took a callback that runs twice"; fi
says "Tally/Api.lean:12:1: error: Tally.twice: "
! grep -q "functions proved" "$d/err" || fail "lint speaks of proofs"
says "Escrow: 2 function(s) translate"
if l lint Nothing; then fail "lint took a model that isn't there"; fi
says "unknown model Nothing (want one of Escrow, Tally)"
cp "$d/api" "$d/Tally/Api.lean"

# many values from one run, and none if one is wrong
cat > "$d/calls" <<'J'
{"expr": "total", "args": [[{"who": "a\tb", "weight": "3"}, {"who": "é", "weight": "123456789012345678901234567890"}]]}
{"expr": "total", "args": [[]]}
"counts [⟨\"b\", 1⟩, ⟨\"a\", 2⟩, ⟨\"b\", 3⟩]"
{"expr": "fun (a b : Nat) => a + b", "args": ["1", "2"]}
J
l eval Tally.Api --batch calls || fail "eval --batch"
cp "$d/log" "$d/batch"
{ printf '[{"who": "a\\tb", "weight": "3"}, {"who": "é", "weight": "123456789012345678901234567890"}]' > "$d/a1"; printf '[]' > "$d/a2"
  for e in "total a1" "total a2"; do l eval Tally.Api $e || fail "eval $e"; cat "$d/log"; done
  l eval Tally.Api 'counts [⟨"b", 1⟩, ⟨"a", 2⟩, ⟨"b", 3⟩]' || fail "eval"; cat "$d/log"
  l eval Tally.Api '(1 + 2 : Nat)' || fail "eval"; cat "$d/log"; } > "$d/each"
cmp "$d/batch" "$d/each" || fail "--batch gives other values than eval"
printf '"total []"\n{"expr": "total", "args": ["x"]}\n' > "$d/calls"
if l eval Tally.Api --batch calls; then fail "a wrong argument was taken"; fi
[ ! -s "$d/log" ] || fail "values on stdout beside an error"; says "line 2: argument 1: "
printf '"total []"\n"totl []"\n"total [] + 1"\n' > "$d/calls"
if l eval Tally.Api --batch calls; then fail "an unknown name was taken"; fi
[ ! -s "$d/log" ] || fail "values on stdout beside an error"; says "line 2: totl []: error"; ! grep -q "line [13]:" "$d/err" || fail "a right line is blamed"
printf '{"expr": "total", "arg": []}\n' > "$d/calls"
if l eval Tally.Api --batch calls; then fail "an unknown key was taken"; fi
says "line 1: unknown key arg"
printf '"total []"\n\n"total []"\n' > "$d/calls"
if l eval Tally.Api --batch calls; then fail "an empty line was taken"; fi
says "line 2 is empty"
# what Lean says of an expression isn't a value, and what follows a panic isn't one either
printf '"let unread := 1; total []"\n' > "$d/calls"
l eval Tally.Api --batch calls && [ "$(cat "$d/log")" = '"0"' ] || fail "a warning among the values"
says "unread"
l eval Tally.Api 'let unread := 1; total []' && [ "$(cat "$d/log")" = '"0"' ] || fail "eval: a warning beside the value"
printf '"(#[1, 2, 3] : Array Nat)[7]!"\n' > "$d/calls"
if l eval Tally.Api --batch calls; then fail "a panic was taken for a value"; fi
[ ! -s "$d/log" ] || fail "a value after a panic"; says "index out of bounds"; says "panicked"
if l eval Tally.Api '(#[1, 2, 3] : Array Nat)[7]!'; then fail "eval: a panic was taken for a value"; fi
if l eval Tally.Api '(panic! "no" : Nat)'; then fail "eval: panic! was taken for a value"; fi
says "panicked"; ! grep -q 'backtrace\|(+0x' "$d/err" || fail "a panic's addresses are shown"

# what only the proof of a translation shows, lint sees too
cat >> "$d/Tally/Api.lean" <<'L'
@[leanto] def Tally.inFold : Nat → Nat
  | 0 => 1
  | n + 1 => [1, 2, 3].foldl (fun t x => t + x * inFold n) 0
L
if l lint Tally; then fail "lint took a function that calls itself from inside of a loop"; fi
says "calls itself from inside a loop"
cp "$d/api" "$d/Tally/Api.lean"

# machines, for a program
if l machines check --json; then fail "a failing machine passed"; fi
j 'o["exit"]==1 and {m["machine"]:m["verdict"] for m in o["machines"]}=={"Tally.counter":"fail","Tally.fine":"pass"}'
j '[(m["failure"]["kind"],m["failure"]["property"],"trace" in m) for m in o["machines"] if not m["ok"]]==[("invariant","atMostFour",True)]'
l machines check --json fine || fail "machines check --json fine"
j 'o["ok"] and len(o["machines"])==1'

else

# a broken build: Lean's message, and not Lake's command
echo 'theorem Tally.wrong : (1 : Nat) = 2 := rfl' >> "$d/Tally/Proof.lean"
if l models check Tally; then fail "check took a wrong proof"; fi
says "Tally/Proof.lean:10:"; ! grep -q "LEAN_PATH=" "$d/log" "$d/err" || fail "Lake's command is shown"
if l models check --json Tally; then fail "check --json took a wrong proof"; fi
j 'o["ok"] is False and o["exit"]==1 and o["models"][0]["step"]=="build" and any(p.get("file")=="Tally/Proof.lean" and p["line"]==10 for p in o["problems"])'
sed -i '$d' "$d/Tally/Proof.lean"

# a workflow that isn't beside its spec: why the spec doesn't count
if l models update Escrow; then fail "a spec counted through Api.lean"; fi
says "Escrow.Spec.oneRequest doesn't count: it reaches Escrow.start through Escrow.workflow"
says "define Escrow.workflow in Escrow/Spec.lean"
if l models check --json Escrow; then fail "check --json took it"; fi
j '[p["notCounted"][0]["through"] for p in o["problems"] if p["kind"]=="missing-spec" and p["function"]=="Escrow.start"]==["Escrow.workflow"]'
sed -i '/^def workflow/d' "$d/Escrow/Api.lean"
sed -i 's/^def oneRequest/def workflow : Leanto.Workflow Nat Nat Nat Nat Nat := ⟨start, resume⟩\n&/' "$d/Escrow/Spec.lean"
l models update || fail "models update"
l models check --json || fail "models check --json"
j 'o["ok"] and [m["model"] for m in o["models"]]==["Escrow","Tally"] and o["problems"]==[] and "output" not in o'

# the signatures are the generated files' own lines
for t in ts:Tally/Api.ts py:tally/api.py go:tally/api/api.go java:tally/Api.java rs:src/tally/api.rs rb:sig/tally/api.rbs; do
  lang=${t%%:*}; f="$d/gen/$lang/${t#*:}"
  l api --lang $lang Tally || fail "api --lang $lang"
  says "Tally.Spec.totalNil (proved): No votes, no weight."
  python - "$d/log" "$f" $lang <<'P' || fail "api --lang $lang: not what the file says"
import sys
log,f,lang=open(sys.argv[1]).read().split('\n'),open(sys.argv[2]).read(),sys.argv[3]
c='#' if lang in('py','rb') else '//'
code=[l for l in log if l.strip() and not l.startswith((c,'import','from','use ','require_relative'))]
flat=''.join((f.replace('::Tally::Api::','') if lang=='rb' else f).split())
assert len(code)>6
for l in code: assert ''.join(l.rstrip('}').split()) in flat, l
assert 'Core' not in '\n'.join(code) and 'nchecked' not in '\n'.join(code)
# each type that a line names is there
for n in ('Vote','Outcome'): assert any(n in l and l.split(n)[0].split()[-1:] in (['interface'],['type'],['class'],['module'],['record'],['struct'],['enum']) for l in code), n
P
done
# a function that takes one has no specs in schema.json, and api says where they are
sed -i 's/^end Tally/@[leanto] def weigh (f : String → Nat) (v : Vote) : Nat := f v.who\nend Tally/' "$d/Tally/Api.lean"
l api --lang ts Tally || fail "api with a callback"
says "(it takes a function, so schema.json leaves it and its specs out: they are in Tally/Spec.lean)"
[ "$(grep -c 'it takes a function' "$d/log")" = 1 ] || fail "api says it of other functions too"
if l api --lang cobol; then fail "api took a language that there isn't"; fi


fi
echo "models: agent commands, $part: passed"
