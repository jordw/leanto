# leandecls.py <name-regex> <exclude-regex> files... : Lean declarations whose
# name matches, with their line counts (to the next declaration or blank-line-
# separated doc comment), per file and in total
import re, sys
pat, excl = re.compile(sys.argv[1]), re.compile(sys.argv[2])
start = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable |partial )*(theorem|lemma|def|abbrev|instance|structure|inductive)\s+(\S+)')
tot = 0
for path in sys.argv[3:]:
    L = open(path).read().split('\n')
    starts = [i for i, l in enumerate(L) if start.match(l) or l.startswith(('/--', '/-!', 'section', 'namespace', 'end ', '/- source', '#guard_msgs', '#print', 'set_option', 'open ', 'variable'))]
    starts.append(len(L))
    ftot = 0; names = []
    for k, i in enumerate(starts[:-1]):
        m = start.match(L[i])
        if not m: continue
        nm = m.group(2)
        if pat.search(nm) and not excl.search(nm):
            j = starts[k+1]
            # include a doc comment / source quote right above
            s = i
            if k > 0 and L[starts[k-1]].startswith(('/--', '/- source')) and starts[k-1] >= i - 40:
                s = starts[k-1]
            n = j - s
            while n > 0 and L[s + n - 1].strip() == '': n -= 1
            ftot += n; names.append(nm)
    if ftot:
        print(f"{ftot:5d}  {path}  ({len(names)}: {', '.join(names[:8])}{'…' if len(names) > 8 else ''})")
    tot += ftot
print(f"{tot:5d}  total")
