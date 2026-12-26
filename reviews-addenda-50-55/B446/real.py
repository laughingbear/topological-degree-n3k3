import random, itertools as I, numpy as np, sys
from collections import Counter
from fractions import Fraction as F
from scipy.optimize import linprog
from evalm import check
from rules import Enc
from pysat.solvers import Solver
def heights(rays,mem):  # common heights of the members: y_s(v)>=y_t(v)+1 (v in s not t), equal on shared
    n=len(mem);A=[];b=[];Ae=[]
    for s in range(n):
        for t in range(n):
            if s==t: continue
            for v in mem[s]:
                r=np.zeros(4*n); r[4*t:4*t+4]=rays[v]; r[4*s:4*s+4]=-np.array(rays[v],float)
                if v in mem[t]: Ae.append(r)
                else: A.append(r); b.append(-1)
    r=linprog(np.zeros(4*n),A_ub=np.array(A),b_ub=b,A_eq=np.array(Ae) if Ae else None,b_eq=np.zeros(len(Ae)) if Ae else None,bounds=[(None,None)]*(4*n),method='highs')
    return r.status==0
def data(b,c,t):  # b[j]=(X0,X1,x,w) ; heights exact
    pts={('b',j):v for j,v in b.items()}; pts.update({('c',k):v for k,v in c.items()})
    pl={p:F(v[2],v[3]) for p,v in pts.items()}
    sg={}
    for h,tt in t.items():
        ht={p:F(v[1]-tt*v[0])/v[3] for p,v in pts.items()}; sg[h]={}
        for T in I.combinations(pts,3):
            p,q,r=sorted(T,key=pl.get); d=(ht[r]-ht[q])*(pl[q]-pl[p])-(ht[q]-ht[p])*(pl[r]-pl[q])
            if d==0: return None
            sg[h][frozenset(T)]=d>0
    if len(set(pl.values()))<len(pl) or len(set(t.values()))<len(t): return None
    o=sorted(pl,key=pl.get); return {p:o.index(p) for p in o},t,sg
def rays(b,c,t):
    r={('a',h):(1,x,0,0) for h,x in t.items()}; r.update({('b',j):v for j,v in b.items()}); r.update({('c',j):v for j,v in c.items()}); return r
def tri(T): return (('b',T[0]),('c',T[1]),('a',T[2]))
if __name__=='__main__':
    random.seed(446); cnt=Counter(); viol=Counter(); N=int(sys.argv[1]); R=random.randint; enc_cmp=Counter()
    for it in range(N):
        b={j:(R(-9,9),R(-30,30),-R(1,20),R(1,4)) for j in (1,2,3)}; c={k:(R(-9,9),R(-30,30),R(1,20),R(1,4)) for k in (1,2,3)}
        t={h:R(-12,12) for h in (0,1,2)}
        # member patterns: K type, J type, mirrors, general
        ty=it%5
        M=[[(1,1,0),(2,2,0),(3,1,1)],[(1,1,0),(2,2,0),(1,3,1)],[(1,1,0),(2,2,0),(2,1,1)],[(1,1,0),(2,2,1),(R(1,3),3,2)],[(1,1,0),(2,2,0),(3,3,1)]][ty]
        d=data(b,c,t)
        if d is None: continue
        ok=heights(rays(b,c,t),[tri(T) for T in M]); bad=check(M,*d); rs={x[0] for x in bad}
        cnt[(ty,ok)]+=1
        for r in rs: viol[(r,ok)]+=1
        if rs and rs<={'K','J'}: viol[('only J/K',ok)]+=1
        if ok and bad: print('CONTRADICTION',b,c,t,M,bad)
        if it%10==0:   # the clause generator must agree with the direct evaluator
            e=Enc([1,2,3],[1,2,3],[0,1,2],M); pl,ti,sg=d; un=[]
            for p,q in I.combinations(e.P,2):
                l=e.lt(p,q)
                if not isinstance(l,bool): un.append(l if pl[p]<pl[q] else -l)
            for h,g in I.combinations(e.H,2): un.append(e.tl(h,g) if ti[h]<ti[g] else -e.tl(h,g))
            for h in e.H:
                for T in I.combinations(e.P,3): l=e.cv(h,*T); un.append(l if sg[h][frozenset(T)] else -l)
            with Solver(name='cadical153',bootstrap_with=e.cl) as S: enc_cmp[(S.solve(assumptions=un),not bad)]+=1
    print('sets (type, has common heights):',dict(cnt)); print('rule violated, by common heights:',dict(viol)); print('(clauses satisfied, evaluator clean):',dict(enc_cmp))
    # Pak: B_j=(1,-(M0+j),0,q^(2j-1)), C_k=(1,M0+k,q^(2k),0), A_i=(0,0,1,q^(2i)), j-k even
    for q in (3,10,1000):
      for M0 in (0,20,1000):
        for sgn in (1,-1):
          for p,m in ((4,4),(4,5)):
            # rename j->2j,k->2k, hub A_(sgn*(j-k)) of Pak's index
            b={j:(0,q**(4*j-1),-(M0+2*j),1) for j in range(1,p+1)}; c={k:(q**(4*k),0,M0+2*k,1) for k in range(1,m+1)}
            t={i:F(q)**(2*sgn*i) for i in range(1-m,p)}
            Mm=[(j,k,j-k) for j in b for k in c]; d=data(b,c,t)
            if d is None: print('degenerate',q,M0); continue
            print('Pak q',q,'M0',M0,'sgn',sgn,p,m,dict(Counter(x[0] for x in check(Mm,*d))))
