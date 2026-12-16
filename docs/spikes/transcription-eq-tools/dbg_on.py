p='/work/leanto/Leanto/Validate.lean'
s=open(p).read()
old="""      let (env', r) ← elabChunk (theoremText k f.name g f.params.length tac bs) env
      let v ← verdictOf f.name r
"""
assert s.count(old)==1
if "TEMP" not in s:
  s=s.replace(old,old+"""      if (← IO.getEnv "LEANTO_DEBUG_FN") == some (toString f.name) then -- TEMP
        IO.eprintln s!"RUNG {f.name} {v.proved}\\n{theoremText k f.name g f.params.length tac bs}" -- TEMP
        if let .ok ms := r then -- TEMP
          for m in ms.toList do IO.eprintln (← m.toString) -- TEMP
""")
open(p,'w').write(s)
