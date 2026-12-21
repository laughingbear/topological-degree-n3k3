"""(2): which non-degeneracy conditions hold on the EXACT record screw R_V and on its twist (= +-M_V vertexwise).
Exact zero tests: exact_zero_quads.json (cyclotomic).  Signs of nonzero real algebraic quantities: integer coordinates
round(10^40 * cos/sin) with exact integer arithmetic; any quantity whose exact value is 0 is detected through the exact
quadruple list, and a magnitude threshold is cross-checked against that list."""
import sys,json,math,itertools; sys.path.insert(0,'/home/claude/review89/rev')
from decimal import Decimal as Dm, getcontext
from core89 import det4, neg, twist, halves, anti, lk, x_, x2_, Deg
getcontext().prec=90
def _pi():
    # Machin: pi = 16 atan(1/5) - 4 atan(1/239)
    def at(x):
        x=Dm(1)/x; s=x; t=x; n=1; x2=x*x
        while True:
            t*=-x2; n+=2; d=t/n
            if abs(d)<Dm(10)**-88: break
            s+=d
        return s
    return 16*at(5)-4*at(239)
pi=_pi()
def _cs(x,sinflag):
    x=x%(2*pi); s=Dm(0); t=Dm(1) if not sinflag else x; n=0 if not sinflag else 1; s=t
    while True:
        t*=-x*x/((n+1)*(n+2)); n+=2
        if abs(t)<Dm(10)**-88: break
        s+=t
    return s
cos=lambda x:_cs(x,False); sin=lambda x:_cs(x,True)
Z=json.load(open('exact_zero_quads.json'))
S=10**40
def R(V):
    r,s=V//2-1,V//2-2
    return [tuple(int((S*f(2*pi*e*j/V)).to_integral_value()) for e,f in ((r,cos),(r,sin),(s,cos),(s,sin))) for j in range(1,V+1)]
TH=10**(4*40-25)
def cofactor_kernel(vs):
    # left kernel of 4x4 (rank 3): lambda_i = (-1)^i det of 3x3 minor of rows != i, choosing a column set with max magnitude
    best=None
    for drop in range(4):
        cols=[c for c in range(4) if c!=drop]
        lam=[]
        for i in range(4):
            rows=[vs[k] for k in range(4) if k!=i]
            m=[[r[c] for c in cols] for r in rows]
            d=(m[0][0]*(m[1][1]*m[2][2]-m[1][2]*m[2][1])-m[0][1]*(m[1][0]*m[2][2]-m[1][2]*m[2][0])+m[0][2]*(m[1][0]*m[2][1]-m[1][1]*m[2][0]))
            lam.append((-1)**i*d)
        mag=max(abs(t) for t in lam)
        if best is None or mag>best[0]: best=(mag,lam)
    return best[1]
def arcs_meet(a,b,c,d,exact_zero):
    """do short arcs [a,b] and [c,d] meet?  (endpoint index sets disjoint)"""
    if not exact_zero: return False
    lam=cofactor_kernel([a,b,c,d])      # lam0 a + lam1 b + lam2 c + lam3 d = 0
    thr=10**(3*40-25)
    sg=[0 if abs(t)<thr else (1 if t>0 else -1) for t in lam]
    # meet iff s a + t b = u c + v d with s,t,u,v>=0, (s,t)!=0: i.e. (lam0,lam1) and -(lam2,lam3) same sign pattern, up to overall sign
    for e in (1,-1):
        s,t,u,v=e*sg[0],e*sg[1],-e*sg[2],-e*sg[3]
        if min(s,t,u,v)>=0 and (s or t) and (u or v): return True
    return False
def check(V):
    G=R(V); Zs=set(tuple(q) for q in Z[str(V)])
    # cross-check threshold vs exact list
    small=set(q for q in itertools.combinations(range(V),4) if abs(det4(*[G[i] for i in q]))<TH)
    assert small==Zs, ('threshold mismatch',V,len(small),len(Zs))
    res={}
    # F1: vertices on P_j other than p_{j-1},p_j,p_{j+1}  (0-based positions)
    onP=[]
    for j in range(V):
        for i in range(V):
            if i in ((j-1)%V,j,(j+1)%V): continue
            if tuple(sorted(((j-1)%V,j,(j+1)%V,i))) in Zs: onP.append((j+1,i+1))
    res['extra_vertex_on_P_j']=onP[:6]; res['n_extra_vertex_on_P_j']=len(onP)
    # disjointness of X from -Y, X,Y polygons given as lists of (index,sign); vertex = sign*G[index]
    def poly(idx,sgn): return [(i,sgn(i)) for i in idx]
    one=lambda i:1; tw=lambda i:(-1 if (i+1)%2==1 else 1)
    allidx=list(range(V)); ev=[i for i in range(V) if (i+1)%2==0]; od=[i for i in range(V) if (i+1)%2==1]
    def vec(p): i,s=p; return G[i] if s==1 else neg(G[i])
    def meets(X,Y):  # X and -Y
        hits=[]
        for a in range(len(X)):
            e=(X[a],X[(a+1)%len(X)])
            for b in range(len(Y)):
                f=(Y[b],Y[(b+1)%len(Y)])
                ids=[e[0][0],e[1][0],f[0][0],f[1][0]]
                if len(set(ids))<4:
                    # shared index: arcs [x,y] and -[x',w]; -p_i != p_i, so a common point needs 3 dependent vectors; check rank via 3x3 minors
                    continue
                q=tuple(sorted(ids))
                A,B=vec(e[0]),vec(e[1]); C,D=neg(vec(f[0])),neg(vec(f[1]))
                if arcs_meet(A,B,C,D,q in Zs): hits.append((ids))
        return hits
    tests={'G,-G':(poly(allidx,one),poly(allidx,one)),'G,-H':(poly(allidx,one),poly(ev,one)),'G,-Q':(poly(allidx,one),poly(od,one)),
           'G*,-G*':(poly(allidx,tw),poly(allidx,tw)),'G*,-H*':(poly(allidx,tw),poly(ev,tw)),'G*,-Q*':(poly(allidx,tw),poly(od,tw)),
           'H,-H':(poly(ev,one),poly(ev,one)),'Q,-Q':(poly(od,one),poly(od,one)),'H,-Q':(poly(ev,one),poly(od,one)),'H*,-Q*':(poly(ev,tw),poly(od,tw))}
    for k,(X,Y) in tests.items():
        h=meets(X,Y); res['meet '+k]=len(h)
    # dependent triples (would make shared-index arcs possibly meet): count zero 3x3 rank
    trip=0
    for q in itertools.combinations(range(V),3):
        vs=[G[i] for i in q]
        mx=0
        for cols in itertools.combinations(range(4),3):
            m=[[v[c] for c in cols] for v in vs]
            d=(m[0][0]*(m[1][1]*m[2][2]-m[1][2]*m[2][1])-m[0][1]*(m[1][0]*m[2][2]-m[1][2]*m[2][0])+m[0][2]*(m[1][0]*m[2][1]-m[1][1]*m[2][0]))
            mx=max(mx,abs(d))
        if mx<10**(3*40-25): trip+=1
    res['dependent_triples']=trip
    # half degeneracy: zero quadruples inside one half
    res['zero_quads_inside_H']=sum(1 for q in Zs if all((i+1)%2==0 for i in q))
    res['zero_quads_inside_Q']=sum(1 for q in Zs if all((i+1)%2==1 for i in q))
    # where curves are disjoint, compute exact-screw lk values (cone point generic)
    try:
        Gs=twist(G); H,Q=halves(G); Hs,Qs=halves(Gs)
        res['x']=x_(G); res['x2']=x2_(G); res['x*']=x_(Gs); res['x2*']=x2_(Gs)
    except Deg as e: res['lk_error']=str(e)
    try: res['sigma']=x_(H)+x_(Q)
    except Deg as e: res['sigma']='undefined ('+str(e)+')'
    return res
for V in range(8,41,2):
    print(V,json.dumps(check(V)),flush=True)
