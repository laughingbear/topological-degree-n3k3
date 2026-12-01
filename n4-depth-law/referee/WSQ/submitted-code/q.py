# One-vertex chirotope relaxation on C(V,4): max of M4, M4+M0, M4-M0 at vertex v=0.
import itertools, sys, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
def perm_sign(t):
    s=1
    for i in range(len(t)):
        for j in range(i):
            if t[j]>t[i]: s=-s
    return s
class Enc:
    def __init__(s,V,gp_through=None):
        s.V=V; s.var={S:i+1 for i,S in enumerate(itertools.combinations(range(V),4))}; s.top=len(s.var); s.cl=[]
        for S in itertools.combinations(range(V),6):
            if gp_through is not None and gp_through not in S: continue
            for lam in itertools.combinations(S,2):
                a,b,c,d=[x for x in S if x not in lam]
                t=[s.chi(lam+(a,b)),s.chi(lam+(c,d)),s.chi(lam+(a,c)),s.chi(lam+(b,d)),s.chi(lam+(a,d)),s.chi(lam+(b,c))]
                # s1=t0*t1, s2=-(t2*t3), s3=t4*t5 not all equal
                for e in (1,-1):           # forbid s1=s2=s3=e
                    for x0 in (1,-1):
                        for x2 in (1,-1):
                            for x4 in (1,-1):
                                x1=e*x0; x3=-e*x2; x5=e*x4
                                vals=[x0,x1,x2,x3,x4,x5]
                                s.cl.append([-l if val>0 else l for l,val in zip(t,vals)])
        s.cells=[]; v=0
        for i in range(1,V-3):
            for j in range(i+2,V-1):
                G=(i,i+1,j,j+1); sG=s.chi(G); neg=[]
                for t in range(4):
                    H=list(G); H[t]=v; neg.append(-s.xnor(s.chi(tuple(H)),sG))
                an=s.AND(neg); ap=s.AND([-l for l in neg])
                s.cells.append((G,sG,an,ap,s.AND([sG,an]),s.AND([-sG,an]),s.AND([sG,ap]),s.AND([-sG,ap])))
    def chi(s,t): return s.var[tuple(sorted(t))]*perm_sign(t)
    def new(s): s.top+=1; return s.top
    def AND(s,L):
        y=s.new(); s.cl.extend([[-y,l] for l in L]); s.cl.append([y]+[-l for l in L]); return y
    def xnor(s,a,b):
        y=s.new(); s.cl.extend([[-y,a,-b],[-y,-a,b],[y,a,b],[y,-a,-b]]); return y
    def atleast(s,plus,minus,K):
        lits=plus+[-m for m in minus]; b=K+len(minus); extra=[]
        if b>len(lits): return [[]],s.top
        if b<=0: return [],s.top
        c=CardEnc.atleast(lits=lits,bound=b,top_id=s.top,encoding=EncType.totalizer)
        return c.clauses,max(s.top,c.nv)
    def solve(s,kind,K):
        P4=[c[4] for c in s.cells]; N4=[c[5] for c in s.cells]; P0=[c[6] for c in s.cells]; N0=[c[7] for c in s.cells]
        if kind=='m4': cl,_=s.atleast(P4,N4,K)
        elif kind=='sum': cl,_=s.atleast(P4+P0,N4+N0,K)
        elif kind=='diff': cl,_=s.atleast(P4+N0,N4+P0,K)
        if any(len(c)==0 for c in cl): return False
        with Cadical153(bootstrap_with=s.cl) as S:
            S.append_formula(cl); return S.solve()
if __name__=="__main__":
    V=int(sys.argv[1]); kind=sys.argv[2]; K=int(sys.argv[3]); thr=(sys.argv[4]=='thru') if len(sys.argv)>4 else False
    t=time.time(); E=Enc(V,0 if thr else None); r=E.solve(kind,K)
    print(f"V={V} {kind}>={K} gp={'through v' if thr else 'all'}: {'SAT' if r else 'UNSAT'} ({time.time()-t:.0f}s, {len(E.cl)} clauses)",flush=True)
