# apply COV/WHY printing to tests/target-ts/Main.lean (scratch; never commit)
p='/work/leanto/tests/target-ts/Main.lean'
s=open(p).read()
a='''    IO.println s!"{cov.size} of {log.size} functions covered by ts_call_rep (a checked tree, calling only covered functions)"
'''
s=s.replace(a,a+'''    for (n, _, _, _) in log do
      if cov.contains n then IO.println s!"COV {n}"
''')
a='''      reasons := bump why reasons
'''
s=s.replace(a,a+'''      IO.println s!"WHY {n} :: {why}"
''')
open(p,'w').write(s)
