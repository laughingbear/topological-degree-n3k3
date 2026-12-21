import sys,json,glob; sys.path.insert(0,'/home/claude/review88/p605')
import importlib.util as iu; sp=iu.spec_from_file_location('p605z','/home/claude/review88/p605/zlib.py'); Z=iu.module_from_spec(sp); sp.loader.exec_module(Z)
R={r['name']:r for r in json.load(open('/home/claude/review88/rev/data_results.json'))}
bad=0
for f in sorted(glob.glob('/home/claude/review88/data/*.json')):
    n=f.split('/')[-1][:-5]; G=[tuple(p) for p in json.load(open(f))['G']]
    q=Z.quantities(G); r=R[n]
    ok=(q['x']==abs(r['x']) and q['x2']==r['x2'] and q['twob']/2==r['b'])
    S=[tuple(-c for c in p) if k%2==0 else tuple(p) for k,p in enumerate(G)]
    qs=Z.quantities(S)
    ok2=(qs['x']==abs(r['x_s']) and (qs['x2']==r['x2_s'] if r['x_s']>=0 else True))
    if not (ok and ok2): bad+=1; print('MISMATCH',n,q['x'],q['x2'],q['twob'],'|',qs['x'],qs['x2'],r)
print('zlib cross-check mismatches:',bad)
