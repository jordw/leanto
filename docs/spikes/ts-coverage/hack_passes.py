p='/work/leanto/tests/target-ts/Main.lean'
s=open(p).read()
a='''  return some out

/-- The first byte'''
assert s.count(a)==1
s=s.replace(a,'''  -- (scratch) the passes `gen --to ts` runs after lowering (Leanto/Cli.lean, `gen`)
  let out := Leanto.IR.dropUnusedTypeParams out
  let out := Leanto.Backend.TyVars.renameTyVars out
  let out := Leanto.IR.eraseOptionBoxes out
  let out := Leanto.IR.ListCursors.run out
  let out := Leanto.IR.Own.run out (sharedConsts := false) (hostConsume := true)
  return some out

/-- The first byte''')
open(p,'w').write(s)
