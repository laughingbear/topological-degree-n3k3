"""C2: rebuild cables, x by own lk, explicit pages, and own per-tip minimum of P over all page cells."""
import sys, json, random, time; sys.path.insert(0,'/home/claude/review83/rev')
from mylib import *
base='/home/claude/review83/'
d=json.load(open(base+'p602/cable14.json')); H=[tuple(p) for p in d['H14']]; u=[tuple(p) for p in d['u']]
H0=[tuple(p) for p in json.load(open(base+'a47/data/climb_n14_x18_W.json'))['H']]
print('H14 == climb_n14_x18_W:', H==H0)
def cable(H,u,L,m,seed=7):
    r=random.Random(seed); out=[]
    for j in range(m):
        for v,w in zip(H,u):
            out.append(tuple(L*c+j*dd*1000+r.randint(-999,999) for c,dd in zip(v,w)))
    return out
def minP(H):
    tot=0; per=[]
    for k in range(len(H)):
        ws=tip_pages(H,k); best=min(Pk(H,k,w) for w in ws); per.append(best); tot+=best
    return tot,per
t=time.time()
x0=xH(H); print('H14: x =',x0, [xH(H,s,ps) for s,ps in ((3,4),(99,7))], 'sum min P =',minP(H)[0], 'cells/tip', len(tip_pages(H,0)))
ms=[int(a) for a in sys.argv[1:]] or [2,3,4,6]
for m in ms:
    Hm=cable(H,u,d['L'],m)
    if m in (2,3):
        f=json.load(open(base+f'p602/cable14_m{m}_n{14*m}.json'))
        Hf=[tuple(p) for p in f['H']]; Q=[tuple(q) for q in f['pages_q']]
        same=(Hf==Hm)
        xs=xH(Hf); SP=sum(Pk(Hf,k,Q[k]) for k in range(len(Hf)))
        print(f'file m={m}: H equals rebuilt cable: {same}; x={xs} (file {f["x"]}); sum P on file pages={SP} (file {f["sumP"]})')
    x=xH(Hm); x2=xH(Hm,5,77); tot,per=minP(Hm)
    print(f'm={m} n={len(Hm)} x={x} (2nd perturbation {x2}) m^2*x0={m*m*x0} sum_k min P_k={tot} nonzero tips={[(k,p) for k,p in enumerate(per) if p]} x-sumP={x-tot} t={time.time()-t:.0f}s',flush=True)
