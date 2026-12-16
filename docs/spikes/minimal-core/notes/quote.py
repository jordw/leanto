# quote.py <file> <regex>: the block starting at the first line matching
# <regex> (with the comment line just above), up to the next blank line
import re, sys
L = open(sys.argv[1]).read().split('\n')
p = re.compile(sys.argv[2])
for i, l in enumerate(L):
    if p.search(l):
        s = i - 1 if i > 0 and re.match(r'\s*(//|#|/\*\*|///|""")', L[i-1]) else i
        j = i
        while j < len(L) and L[j].strip() != '':
            j += 1
        print('\n'.join(L[s:j]))
        break
