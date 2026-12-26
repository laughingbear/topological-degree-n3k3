# own encoding of the finite step of P765 Thm 2. Uniform rank-5 chirotopes.
import itertools as I, sys, subprocess, os
from pysat.solvers import Solver
def perm_sign(t):
    s=1
    for i in range(len(t)):
        for j in range(i): 
            if t[j]>t[i]: s=-s
    return s
class M:
    def __init__(m,names):
        m.nm=names; m.n=len(names); m.ix={a:i for i,a in enumerate(names)}
        assert len(m.ix)==m.n
        m.v={c:k+1 for k,c in enumerate(I.combinations(range(m.n),5))}; m.top=len(m.v); m.cl=[]
        for S in I.combinations(range(m.n),6):       # Radon 3|3
            L=[(-1)**i*m.v[S[:i]+S[i+1:]] for i in range(6)]
            for Q in I.combinations(L,4): m.cl+= [list(Q),[-l for l in Q]]
        for A in I.combinations(range(m.n),3):       # 3-term GP
            R=[i for i in range(m.n) if i not in A]
            for a,b,c,d in I.combinations(R,4):
                P=[(m.x(A+(a,b)),m.x(A+(c,d))),(-m.x(A+(a,c)),m.x(A+(b,d))),(m.x(A+(a,d)),m.x(A+(b,c)))]
                for sg in (1,-1):                      # forbid all three products = sg
                    for e in I.product((1,-1),repeat=3):
                        cl=[]
                        for (p,q),s in zip(P,e): cl+=[-s*p,-s*sg*q]
                        m.cl.append(cl)
    def x(m,t): return perm_sign(t)*m.v[tuple(sorted(t))]
    def face(m,T,alone=None):   # T supports; 'alone' is the only corner on other side
        T=tuple(m.ix[t] for t in T); al=m.ix[alone] if alone else None
        L=[(m.x(T+(y,)) if y!=al else -m.x(T+(y,))) for y in range(m.n) if y not in T]
        for l in L[1:]: m.cl+=[[L[0],-l],[-L[0],l]]
    def solve(m,tag):
        with Solver('cadical153',bootstrap_with=m.cl) as s: r=s.solve()
        open(f'cnf/{tag}.cnf','w').write(f'p cnf {m.top} {len(m.cl)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in m.cl))
        return r
def group(m,a,u,v,a2,ring,extra=True):
    c,d=ring; cyc=['x','p',c,d,'q']
    for i in range(5): m.face(('u' and u,v,cyc[i],cyc[(i+1)%5]))
    if extra:
        for t in ((u,a),(v,a2)):
            for w in 'pq': m.face(('x',)+t+(w,))
    m.face(('p','q',u,v),'x'); m.face(('p','q',u,a),'x'); m.face(('p','q',v,a2),'x')
os.makedirs('cnf',exist_ok=True); res={}
B=['x','p','q','u','v','a','b']  # b = a'
for ex in (True,False):
    for ring in [('a','w'),('w','a'),('b','w'),('w','b'),('w','z'),('a','b'),('b','a')]:
        m=M(B+[r for r in ring if r in 'wz']); group(m,'a','u','v','b',ring,ex)
        t=f"one_{'full' if ex else 'noextra'}_{ring[0]}{ring[1]}"; print(t,m.n,'SAT' if m.solve(t) else 'UNSAT',flush=True)
for ov in (3,2,1,0):
    path=[f'w{i}' for i in range(8-ov)]
    g1=path[:4]; g2=path[4-ov:8-ov]
    for f1 in (0,1):
        for f2 in (0,1):
          for ex in (True,False):
            m=M(['x','p','q']+path)
            for g,f in((g1,f1),(g2,f2)):
                r=(g[0],g[3]); group(m,*g,r[::-1] if f else r,ex)
            t=f"two_{'full' if ex else 'noextra'}_ov{ov}_{f1}{f2}"; print(t,m.n,'SAT' if m.solve(t) else 'UNSAT',flush=True)
