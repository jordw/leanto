# fnlines.py <file> <regex> : print the line count of each function whose
# first line matches <regex> (its doc comment included), and the total
import re, sys
path, pat = sys.argv[1], re.compile(sys.argv[2])
L = open(path).read().split('\n')
ext = path.rsplit('.', 1)[-1]
total = 0
i = 0
while i < len(L):
    if pat.search(L[i]):
        s = i
        while s > 0 and re.match(r'\s*(//|#|/\*\*|\*|///|@overload)', L[s-1]) and L[s-1].strip():
            s -= 1
        if ext == 'py':
            j = i + 1
            while j < len(L) and (L[j].strip() == '' or L[j].startswith((' ', '\t'))):
                j += 1
            while L[j-1].strip() == '':
                j -= 1
        elif ext == 'rb':
            ind = len(L[i]) - len(L[i].lstrip())
            if re.search(r'\)\s*=\s*\S', L[i]) or L[i].rstrip().endswith('end'):
                j = i + 1
            else:
                j = i + 1
                while j < len(L) and not (L[j].strip() == 'end' and len(L[j]) - len(L[j].lstrip()) == ind):
                    j += 1
                j += 1
        else:
            depth = 0; j = i; seen = False
            while j < len(L):
                depth += L[j].count('{') - L[j].count('}')
                if '{' in L[j]: seen = True
                j += 1
                if seen and depth <= 0: break
                if not seen and L[j-1].rstrip().endswith(';'): break
        n = j - s
        print(f"{n:4d}  {path}:{s+1}  {L[i].strip()[:90]}")
        total += n
        i = j
    else:
        i += 1
print(f"{total:4d}  total")
