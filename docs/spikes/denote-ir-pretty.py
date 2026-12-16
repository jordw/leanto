import json,sys
def ty(t):
    if isinstance(t,str): return t
    k=t.get('k')
    if k in('nat','int','bool','string','unit','float','char','bytearray'): return k
    if k in('uint','sint'): return f"{k}{t.get('bits')}"
    if k in('list','option','array'): return f"{k}({ty(t['of'])})"
    if k=='named' or k=='user': return t.get('name','?')
    if k=='var': return "'"+t['name']
    if k=='prod': return f"({ty(t['a'])}×{ty(t['b'])})" if 'a' in t else json.dumps(t)
    return json.dumps(t)[:60]
def ex(e):
    k=e.get('k')
    if k=='var': return e['name']
    if k=='lit': return 'lit'+json.dumps({x:y for x,y in e.items() if x!='k'})
    if k=='prim': return f"{e['op']}({', '.join(ex(a) for a in e['args'])})"
    if k=='call': return f"{e['fn']}!({', '.join(ex(a) for a in e['args'])})"
    if k=='lambda': return f"λ{e.get('params')}. {blk(e['body'])}"
    return json.dumps(e)[:300]
def blk(b): return '; '.join(st(s) for s in b)
def st(s):
    t=s.get('t') or s.get('k')
    if t=='return': return 'return '+ex(s['value'])
    if t=='let' or t=='declare': return f"{t} {s.get('name')} := "+(ex(s['value']) if 'value' in s else '')
    return json.dumps(s)[:400]
d=json.load(open(sys.argv[1]))
want=sys.argv[2:]
for m in d:
    for f in m['fns']:
        if any(f['name'].endswith(w) for w in want):
            print(f['name'], [(p['name'],ty(p['ty'])) for p in f['params']], '->', ty(f['ret']))
            for s in f['body']: print('   ', st(s))
