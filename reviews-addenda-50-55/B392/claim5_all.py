# B392: all model files of the explorer: packing? size? members + R5 (my statement, exact) ; and the 53 classes at m = 9
import json,glob,re
from fractions import Fraction as F
from itertools import combinations, permutations
import rules5
S='/home/claude/blitz-D-2026-12-26/step5/r5-class/'
def load(f):
    d=json.load(open(f)); m=d['m']; fam=[tuple(sorted(t)) for t in d['family']]; times=[F(t) for t in d['times']]
    Q={tuple(int(x) for x in k.split('_')):(F(v[0]),v[1]==1) for k,v in d['quads'].items()}
    return m,fam,times,Q
def packing(fam):
    e=[p for t in fam for p in combinations(t,2)]; return len(e)==len(set(e))
tot={}
sts=[]
for f in sorted(glob.glob(S+'max_m*.json')+glob.glob(S+'fam_m*.json')):
    if 'REAL' in f: continue
    d=json.load(open(f))
    if 'quads' not in d or 'times' not in d: print('no model in',f.split('/')[-1],list(d.keys())); continue
    m,fam,times,Q=load(f)
    full=len(Q)==len(list(combinations(range(m),4)))
    mem,bad,tests=rules5.check_rules(m,Q,fam,times)
    ok=mem and bad==0 and packing(fam) and full and len(set(fam))==len(fam)
    key=(m,len(fam)); tot.setdefault(key,[0,0]); tot[key][0]+=1; tot[key][1]+=ok
    if not ok: print('FAIL',f.split('/')[-1],mem,bad,packing(fam),full)
    if re.search(r'max_m9_k12_sts\d+\.json',f): sts.append(frozenset(fam))
for k in sorted(tot): print('m=%d members=%d: files %d, all checks passed %d'%(k[0],k[1],tot[k][0],tot[k][1]))
# classes at m=9
base=[(0,1,2),(3,4,5),(6,7,8),(0,3,6),(1,4,7),(2,5,8),(0,4,8),(1,5,6),(2,3,7),(0,5,7),(1,3,8),(2,4,6)]
allsts=set()
for p in permutations(range(9)):
    if p[0]!=0: 
        pass
    allsts.add(frozenset(tuple(sorted((p[a],p[b],p[c]))) for a,b,c in base))
print('systems of 12 triples covering every pair of 9 points:',len(allsts))
def dih(n):
    for r in range(n):
        yield lambda x,r=r:(x+r)%n
        yield lambda x,r=r:(r-x)%n
def canon(s):
    return min(tuple(sorted(tuple(sorted(g(x) for x in t)) for t in s)) for g in dih(9))
classes=set(canon(s) for s in allsts)
print('classes under rotation and reflection:',len(classes))
mine=set(canon(s) for s in sts)
print('sts files:',len(sts),'distinct classes among them:',len(mine),'all are systems covering every pair:',all(s in allsts for s in sts),'cover all classes:',mine==classes)
