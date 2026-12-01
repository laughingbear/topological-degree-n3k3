# Block / staircase test of the sum statement in the one-view chirotope relaxation.
#   python3 qb.py stair V K [thru] [glucose]     : is  M_4(0)+M_0(0) >= K  possible on C(V,4)?           (statement (Q))
#   python3 qb.py block k l K [thru] [glucose]   : k x l block of cells: rows = k consecutive edges on points 1..k+1,
#                                                  columns = l consecutive edges on points k+2..k+l+2, view = point 0.
#                                                  Is (signed sum of the k*l cells) >= K possible?
#   python3 qb.py blockmax k l [thru]            : largest K (climbs from ceil(kl/2)).
# Signed cell value: +1 if s_G=+ and (+C_0 or -C_0 in cone(G)), -1 if s_G=- and so, 0 otherwise.  UNSAT = proof.
import itertools, sys, time
from pysat.solvers import Cadical153, Glucose4
from pysat.card import CardEnc, EncType
FAST=True
def perm_sign(t):
    s=1
    for i in range(len(t)):
        for j in range(i):
            if t[j]>t[i]: s=-s
    return s
class Enc:
    def __init__(s,n,cells,thru):
        s.var={S:i+1 for i,S in enumerate(itertools.combinations(range(n),4))}; s.top=len(s.var); s.cl=[]
        for S in itertools.combinations(range(n),6):
            if thru and 0 not in S: continue
            for lam in itertools.combinations(S,2):
                a,b,c,d=[x for x in S if x not in lam]
                t=[s.chi(lam+(a,b)),s.chi(lam+(c,d)),s.chi(lam+(a,c)),s.chi(lam+(b,d)),s.chi(lam+(a,d)),s.chi(lam+(b,c))]
                for e in (1,-1):
                    for x0 in (1,-1):
                        for x2 in (1,-1):
                            for x4 in (1,-1):
                                vals=[x0,e*x0,x2,-e*x2,x4,e*x4]
                                s.cl.append([-l if val>0 else l for l,val in zip(t,vals)])
        s.plus=[]; s.minus=[]; s.info=[]
        for G in cells:
            sG=s.chi(G); y=[]
            for t in range(4):
                H=list(G); H[t]=0; y.append(s.chi(tuple(H)))
            # coordinate t of C_0 in basis G has sign y_t*sG.  an: all negative; ap: all positive.
            e=s.AND(y); f=s.AND([-l for l in y])            # e: all y true, f: all y false
            if FAST:
                p1=s.AND([sG,e]); p2=s.AND([sG,f]); m1=s.AND([-sG,e]); m2=s.AND([-sG,f])
                s.plus+= [p1,p2]; s.minus+=[m1,m2]          # p1,p2 exclusive; m1,m2 exclusive: sums unchanged
                s.info.append((G,sG,None,None,e,f))
            else:
                cov=s.OR([e,f]); s.plus.append(s.AND([sG,cov])); s.minus.append(s.AND([-sG,cov])); s.info.append((G,sG,None,None,e,f))
    def chi(s,t): return s.var[tuple(sorted(t))]*perm_sign(t)
    def new(s): s.top+=1; return s.top
    def AND(s,L):
        y=s.new(); s.cl.extend([[-y,l] for l in L]); s.cl.append([y]+[-l for l in L]); return y
    def OR(s,L): return -s.AND([-l for l in L])
    def xnor(s,a,b):
        y=s.new(); s.cl.extend([[-y,a,-b],[-y,-a,b],[y,a,b],[y,-a,-b]]); return y
    def solve(s,K,solver='cadical',show=None):
        lits=s.plus+[-m for m in s.minus]; b=K+len(s.minus)
        if b>len(lits): return False
        cl=[] if b<=0 else CardEnc.atleast(lits=lits,bound=b,top_id=s.top,encoding=EncType.totalizer).clauses
        S=(Cadical153 if solver=='cadical' else Glucose4)(bootstrap_with=s.cl)
        S.append_formula(cl); r=S.solve()
        if r and show:
            m=set(S.get_model()); show({G:(("P" if sG in m else "p") if (f if sG in m else e) in m else (("Q" if sG in m else "q") if (e if sG in m else f) in m else ".")) for G,sG,_,_,e,f in s.info})
        S.delete(); return r
def stair(V): return [(i,i+1,j,j+1) for i in range(1,V-3) for j in range(i+2,V-1)]
def block(k,l): return [(r,r+1,c,c+1) for r in range(1,k+1) for c in range(k+2,k+l+2)]
if __name__=="__main__":
    a=sys.argv; mode=a[1]; thru='thru' in a; solver='glucose' if 'glucose' in a else 'cadical'; t=time.time()
    tag=f"gp={'through 0' if thru else 'all'} {solver}"
    if mode=='stair':
        V=int(a[2]); K=int(a[3]); E=Enc(V,stair(V),thru); r=E.solve(K,solver)
        print(f"STAIR V={V} sum>={K} (bound {(V-3)**2//4}) {tag}: {'SAT' if r else 'UNSAT'} ({time.time()-t:.0f}s, {len(E.cl)} clauses)",flush=True)
    elif mode=='block':
        k,l,K=int(a[2]),int(a[3]),int(a[4]); E=Enc(k+l+3,block(k,l),thru); r=E.solve(K,solver)
        print(f"BLOCK {k}x{l} sum>={K} {tag}: {'SAT' if r else 'UNSAT'} ({time.time()-t:.0f}s, {len(E.cl)} clauses)",flush=True)
    elif mode=='blockmax':
        k,l=int(a[2]),int(a[3]); E=Enc(k+l+3,block(k,l),thru); K=(k*l+1)//2-1; pat={}
        def show(p): pat.clear(); pat.update(p)
        while True:
            t1=time.time(); r=E.solve(K+1,solver,show); print(f"  block {k}x{l} sum>={K+1}: {'SAT' if r else 'UNSAT'} ({time.time()-t1:.0f}s)",flush=True)
            if not r: break
            K+=1
        print(f"BLOCKMAX {k}x{l}: m = {K} of {k*l} cells (ratio {K/(k*l):.4f}; constant <= m/(4kl) = {K/(4*k*l):.5f}) {tag} ({time.time()-t:.0f}s)",flush=True)
        for r_ in range(1,k+1): print("     "+" ".join(pat.get((r_,r_+1,c,c+1),'?') for c in range(k+2,k+l+2)),flush=True)
