from my import *
import re,os
tab={};nf=0;bad=[]
for f in sorted(glob.glob('material/res/*.json')):
    d=json.load(open(f))
    if 'family' not in d: continue
    V=vecs(d['P'],d['W'],d['T'],d['Q']);F=[tuple(m) for m in d['family']]
    ok=disjoint(F) and len(F)==d['size'] and all(member(V,*m) for m in F); nf+=1
    if not ok: bad.append(f)
    n=len(d['P']); mode=os.path.basename(f).split('_')[0]
    eq=len(set(d['T']))==1
    if (mode.startswith('eq') or '_eq_' in f) and not eq: bad.append(('T',f))
    tab.setdefault((n,mode),[]).append((len(F),ok,eq,min(d['T'])>0))
print(nf,'files; bad',bad)
for k in sorted(tab): print(k,max(tab[k])[0],sorted(x[0] for x in tab[k]),'allpos',all(x[3] for x in tab[k]))
for f in sorted(glob.glob('material/res/*_n[789]_*.json')):
    d=json.load(open(f));V=vecs(d['P'],d['W'],d['T'],d['Q']); print(f[13:],d['size'],'T',sorted(set(d['T'])),'changes',len(changes(V)))
