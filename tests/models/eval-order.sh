#!/usr/bin/env bash
# `leanto eval` derives the JSON of a module's types itself, a field's type before the type that has it: chains whose names sort one way
# and the other, tagged types and others in turns, through a list, an option and a name for a type, and a type of another module.
#   bash tests/models/eval-order.sh <scratch>   (lane models)
set -euo pipefail
. tests/lanes/lib.sh
d="$1/eval-order"; rm -rf "$d"; mkdir -p "$d/Chain"
fail() { echo "FAIL: $1"; cat "$d/log" "$d/err"; exit 1; }
cp lean-toolchain "$d/"
printf 'name = "chain"\n[[require]]\nname = "leanto"\npath = "/work"\n[[lean_lib]]\nname = "Chain"\nglobs = ["Chain.+"]\n' > "$d/lakefile.toml"
printf 'import Leanto\nnamespace Chain\nstructure Base where\n  n : Nat\n@[leanto] structure Zone where\n  base : Base\nend Chain\n' > "$d/Chain/Other.lean"
python - "$d/Chain/Api.lean" <<'P'
import sys
o=['import Chain.Other','namespace Chain']
# T<c>0 has a number, and each one after it the one before: tagged always, never, or every other one
for c,tag in (('A',lambda i:True),('B',lambda i:False),('C',lambda i:i%2==0),('D',lambda i:i%2==1)):
    for names in (range(8),range(7,-1,-1)):
        up=names[0]==0; p=c+('u' if up else 'd'); last=None
        for i in names:
            f='n : Nat' if last is None else ('x : %s','x : List %s','x : Option %s')[i%3]%last
            if last and i==5: o.append(f'abbrev {p}Name := {last}'); f=f'x : {p}Name'
            o.append(('@[leanto] ' if tag(i) else '')+f'structure {p}{i} where\n  {f}'); last=f'{p}{i}'
        o.append(f'@[leanto] def same{p} (v : {last}) : {last} := v')
o+=['inductive Why where\n  | low (n : Nat)\n  | none','@[leanto] inductive Answer where\n  | ok (z : Zone)\n  | no (why : Why)',
    '@[leanto] def answer (n : Nat) : Answer := if n < 3 then .no (.low n) else .ok ⟨⟨n⟩⟩','end Chain']
open(sys.argv[1],'w').write('\n'.join(o)+'\n')
P
: > "$d/log"; : > "$d/err"
(cd "$d" && lake build -q leanto Leanto Chain) > "$d/log" 2>&1 || fail "the build"
{ for c in A B C D; do for u in u d; do echo "same$c$u"; done; done; } > "$d/names"
python - "$d" <<'P'
import json,sys
d=sys.argv[1]; out=open(d+'/calls','w'); want=open(d+'/want','w')
for p in open(d+'/names').read().split():
    names=list(range(8)) if p.endswith('u') else list(range(7,-1,-1)); v={"n":"7"}
    for i in names[1:]: v={"x":[v] if i!=5 and i%3==1 else v}
    out.write(json.dumps({"expr":p,"args":[v]})+'\n'); want.write(json.dumps(v,separators=(',',':'))+'\n')
for v in ({"tag":"no","why":{"tag":"low","n":"2"}},{"tag":"ok","z":{"base":{"n":"5"}}}):
    out.write(json.dumps({"expr":"fun (a : Answer) => a","args":[v]})+'\n'); want.write(json.dumps(v,separators=(',',':'))+'\n')
P
(cd "$d" && lake exe leanto eval Chain.Api --batch calls) > "$d/log" 2> "$d/err" || fail "eval"
cmp "$d/log" "$d/want" || { cat "$d/want"; fail "other values than what went in"; }
echo "models: eval's types in order: passed"
