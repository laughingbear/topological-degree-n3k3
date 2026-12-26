import pickle, itertools
from model import *
S8 = [Struct(sp) for sp in pickle.load(open('/tmp/r2_all8.pkl','rb'))]
E=list(range(8))
v,u,w,x,y,z,zp,n = range(8)
K=[x,y,z,zp,n]
cnt=0; fa=fb=fc=fmeet=fdeg=0; thA=0; hept_bad=0
for S in S8:
    if not (S.shadow(v,u,{x,y,z},E) and S.shadow(v,w,{x,y,zp},E)): continue
    cnt+=1
    Pv,Pu,Pw=S.P(v,K),S.P(u,K),S.P(w,K)
    if Pv not in ({x,n},{y,n},{z,zp}): fa+=1
    if Pv=={z,zp}:
        if not (n in Pu and n in Pw): fb+=1
    else:
        if not (zp in Pu and z in Pw and (Pu&Pw)): fc+=1
    if not (Pu&Pw): fmeet+=1
    E7=[u,w,x,y,z,zp,n]
    if S.deg3_links(u,w,E7): fdeg+=1
    # Theorem A directly: uw|t in the 8-set, t with at most one corner outside {x,y,z,zp}
    for t in S.deg3_links(u,w,E):
        if len(set(t)-{x,y,z,zp})<=1: thA+=1
    # heptagon u x v y w z' z (up to reflection, x<->y)
    E7h=[v,u,w,x,y,z,zp]
    # adjacency: different parts in all splits where both present
    def adj(p,q):
        return all(not S.same(frozenset(E7h)-{r},p,q) for r in E7h if r not in (p,q))
    nb={p:[q for q in E7h if q!=p and adj(p,q)] for p in E7h}
    want={frozenset(s) for s in [(u,x),(x,v),(v,y),(y,w),(w,zp),(zp,z),(z,u)]}
    want2={frozenset(s) for s in [(u,y),(y,v),(v,x),(x,w),(w,zp),(zp,z),(z,u)]}
    got={frozenset((p,q)) for p in E7h for q in nb[p]}
    if got!=want and got!=want2: hept_bad+=1
print("8-structures with vu|xyz, vw|xyz':",cnt)
print("Lemma 6 failures (a),(b),(c),meet,uw deg3 on 7:",fa,fb,fc,fmeet,fdeg)
print("Theorem A violations (uw|t, t <=1 new) in 8-corner model:",thA)
print("heptagon order failures:",hept_bad)
