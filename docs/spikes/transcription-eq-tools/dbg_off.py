p='/work/leanto/Leanto/Validate.lean'
s=open(p).read()
i=s.index('    let dbgTac ← IO.getEnv "LEANTO_DEBUG_TAC" -- TEMP')
j=s.index('      tactics f.name g f.params.length lemmas (inlinedLib env f.name g) normal')
s=s[:i]+'    for tac in tactics f.name g f.params.length lemmas (inlinedLib env f.name g) normal'+s[j+len('      tactics f.name g f.params.length lemmas (inlinedLib env f.name g) normal'):]
s=s.replace(' provedInst.toList) do -- TEMP paren',' provedInst.toList do')
s='\n'.join(l for l in s.split('\n') if not l.rstrip().endswith('-- TEMP'))
open(p,'w').write(s)
