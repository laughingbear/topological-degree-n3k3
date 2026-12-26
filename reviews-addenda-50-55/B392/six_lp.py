# B392 claim 3: real heights for the six-triangle list in a given order of times.
# FLOAT search (LP, scipy highs) then EXACT verification with check.py (fractions).
import sys, json, math, random
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction as F
from itertools import permutations, combinations
import check
M=11
SIX=[(1,6,7),(2,5,7),(0,6,8),(1,4,9),(2,3,9),(0,4,10)]   # members 1..6 as in the statement
def orient(a,b,c): return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
def positions(rng, kind):
    while True:
        ang=sorted(rng.uniform(0,2*math.pi) for _ in range(M))
        if min((ang[(i+1)%M]-ang[i])%(2*math.pi) for i in range(M))<0.05: continue
        if kind==0: rad=[1.0]*M
        else: rad=[rng.uniform(0.75,1.25) for _ in range(M)]
        z=[(round(1000000*r*math.cos(a)),round(1000000*r*math.sin(a))) for r,a in zip(rad,ang)]
        if all(orient(z[i],z[j],z[k])>0 for i,j,k in combinations(range(M),3)): return z
def lp(z, fam, times):
    # variables s_0..s_10, d_0..d_10, eps ; maximise eps ; rows: -(A + th B) + eps <= 0
    rows=[]
    for (a,b,c),th in zip(fam,times):
        den=orient(z[a],z[b],z[c])
        for p in range(M):
            if p in (a,b,c): continue
            la=orient(z[p],z[b],z[c])/den; lb=orient(z[a],z[p],z[c])/den; lc=orient(z[a],z[b],z[p])/den
            r=np.zeros(2*M+1)
            for i,co in ((p,1.0),(a,-la),(b,-lb),(c,-lc)):
                r[i]-=co; r[M+i]-=co*th
            r[2*M]=1.0
            rows.append(r)
    c=np.zeros(2*M+1); c[2*M]=-1
    res=linprog(c,A_ub=np.array(rows),b_ub=np.zeros(len(rows)),bounds=[(-1,1)]*(2*M)+[(0,1)],method='highs')
    if res.status!=0: return 0.0,None
    return res.x[2*M], res.x
def try_order(order, tries, seed, outname=None):
    """order: tuple of member indices 0..5 in order of time. returns (found, tries used, eps)."""
    rng=random.Random(seed)
    fam=[SIX[i] for i in order]
    for t in range(tries):
        z=positions(rng, t%2)
        if t%3==0: times=[0,1,2,3,4,5]
        else: times=sorted(rng.uniform(0,5) for _ in range(6))
        times=[round(x,3) for x in times]
        if len(set(times))<6: continue
        eps,x=lp(z,fam,times)
        if eps>1e-5:
            S=10**9
            d=dict(m=M,z=[list(p) for p in z],s=[int(round(S*v)) for v in x[:M]],d=[int(round(S*v)) for v in x[M:2*M]],
                   family=[list(f) for f in fam],times=[str(F(str(tt))) for tt in times],
                   note='B392: member k is a lower face of s + times[k]*d; times increasing in the listed order; eps_float=%g'%eps)
            name=outname or ('six_order_'+''.join(str(i+1) for i in order)+'.json')
            json.dump(d,open(name,'w'))
            r,ivs,_=check.check(name,verbose=False)
            if r['VALID'] and r['listed_times_ok']:
                return True,t+1,eps
    return False,tries,0.0
if __name__=='__main__':
    mode=sys.argv[1]
    if mode=='one':
        target=[(0,6,8),(0,4,10),(1,4,9),(1,6,7),(2,5,7),(2,3,9)]
        order=tuple(SIX.index(t) for t in target)
        print('order as member numbers:',''.join(str(i+1) for i in order))
        print(try_order(order,400,1,'six_claim5_order.json'))
    else:
        tries=int(sys.argv[2]); out=open('six_all_orders.txt','w'); n=0
        for order in permutations(range(6)):
            ok,t,eps=try_order(order,tries,7,'tmp_six.json')
            n+=ok
            out.write(''.join(str(i+1) for i in order)+('  REALISED (EXACT) after %d position sets'%t if ok else '  not found in %d position sets'%tries)+'\n'); out.flush()
        out.write('realised %d of 720\n'%n); print('realised',n,'of 720')
