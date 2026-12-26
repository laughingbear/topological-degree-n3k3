# for a prescribed word of W/V crossings (points and t fixed at random) solve an LP for f,g,hubs; verify exactly with trace.py
import random, sys, time
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction as Fr
from trace import analyse, Degenerate
def attempt(rng,low,high):
    # W: v1 = m1*v2, V: v1=m2*v2 meet at 0;  V east above iff m2>m1
    word=low+high; n=len(word)
    m1=rng.uniform(-3,3); m2=m1+10**rng.uniform(-1.5,1)
    ys=sorted(-10**rng.uniform(-2,2) for _ in low)+sorted(10**rng.uniform(-2,2) for _ in high)
    pts=[((m1 if c=='a' else m2)*y,y) for c,y in zip(word,ys)]
    ts=sorted([10**rng.uniform(-2,2) for _ in word])   # pi slopes -1/t get steeper to the right: t decreasing in u
    ts=ts[::-1]
    # unknowns: p(3) p*(via lam: p*=p+lamf*(1,-m1,0)), q(3), lamq, pieces f_j (3) at b points, g_i (3) at a points, margin e
    nb=word.count('b'); na=n-nb; N=3+1+3+1+3*nb+3*na+1
    fi={};gi={};kb=8;
    for i,c in enumerate(word):
        if c=='b': fi[i]=kb;kb+=3
    for i,c in enumerate(word):
        if c=='a': gi[i]=kb;kb+=3
    e=N-1
    def lin(kind,z):
        r=np.zeros(N)
        if kind=='p': r[0:3]=[z[0],z[1],1]
        elif kind=='p*': r[0:3]=[z[0],z[1],1]; r[3]=z[0]-m1*z[1]
        elif kind=='q': r[4:7]=[z[0],z[1],1]
        elif kind=='q*': r[4:7]=[z[0],z[1],1]; r[7]=z[0]-m2*z[1]
        else: r[kind:kind+3]=[z[0],z[1],1]
        return r
    fp=['p','p*']+list(fi.values()); gp=['q','q*']+list(gi.values())
    A=[]
    def ge(row,scale=1.0):   # row.x >= e*scale
        r=-row.copy(); r[e]+=scale; A.append(r)
    fv=[];gv=[]
    for i,(c,z) in enumerate(zip(word,pts)):
        af='p' if c=='a' else fi[i]; ag='q' if c=='b' else gi[i]
        fv.append(lin(af,z)); gv.append(lin(ag,z))
        for s in fp:
            if s==af or (c=='a' and s=='p*'): continue
            ge(lin(s,z)-fv[i])
        for s in gp:
            if s==ag or (c=='b' and s=='q*'): continue
            ge(lin(s,z)-gv[i])
    for i in range(n):
        for j in range(n):
            if i!=j: ge(fv[i]+ts[i]*gv[i]-fv[j]-ts[i]*gv[j])
    def g(kind,zs): # gradient comps
        return lin(kind,(zs[0],zs[1]))-lin(kind,(0,0))
    for s in fp: ge(g(s,(1,0)),.1);ge(g(s,(0,1)),.1)
    for s in gp: ge(g(s,(1,0)),.1);ge(-g(s,(0,1)),.1)
    for k in (3,7):   # both wall coefficients strictly positive (naming), so the walls exist
        r=np.zeros(N); r[k]=1; ge(r,.1)
    c=np.zeros(N); c[e]=-1
    b=np.zeros(len(A)); bd=[(-1000,1000)]*(N-1)+[(None,1)]
    A=np.array(A); 
    s=linprog(c,A_ub=A,b_ub=b,bounds=bd,method='highs')
    if s.status!=0 or s.x[e]<1e-6: return None
    x=s.x; F=lambda t: Fr(float(t)).limit_denominator(10**12)
    M1,M2=F(m1),F(m2)
    p=tuple(map(F,x[0:3])); l=F(x[3]); q=tuple(map(F,x[4:7])); lq=F(x[7])
    if l==0 or lq==0: return None
    P=[p,(p[0]+l,p[1]-l*M1,p[2])]+[tuple(map(F,x[k:k+3])) for k in fi.values()]
    Q=[q,(q[0]+lq,q[1]-lq*M2,q[2])]+[tuple(map(F,x[k:k+3])) for k in gi.values()]
    X=[(F(t),F(t*0)+F((fv[i]+t*gv[i])@x)) for i,t in enumerate(ts)]
    return P,Q,X,x[e]
if __name__=='__main__':
    T=float(sys.argv[1]); 
    for low,high in [tuple(w.split('.')) for w in sys.argv[2:]]:
        rng=random.Random(low+high); t0=time.time(); n=ok=0; best=0; ex=None; bad=0
        while time.time()-t0<T:
            n+=1; r=attempt(rng,low,high)
            if r is None: continue
            ok+=1
            try: z=analyse(*r[:3])
            except Degenerate: bad+=1; continue
            if z['best']>best: best=z['best']; ex=(z['arg'],z['chk'],r[:3])
        print(f"{low}.{high}: tries {n} LP feasible {ok} degenerate {bad} exact max runs {best}",ex[0][2] if ex else '',flush=True)
        if ex: open(f'ex_{low}_{high}.txt','w').write(repr(ex))
