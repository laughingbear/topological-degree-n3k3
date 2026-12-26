# B391: exact test of Rules 1-3 on random data (fractions / integers only).
import random, itertools, sys
from fractions import Fraction as F
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)

def convex_polygon(m):
    # whole-number points on a strictly convex curve, in counter-clockwise order
    while True:
        kind=random.choice(['circ','para'])
        if kind=='para':
            xs=sorted(random.sample(range(-60,60),m))
            pts=[(x,x*x+random.choice([0,0,1])*0) for x in xs]
        else:
            # points with x^2+y^2 near R^2: use rational param -> integer points on circle scaled
            ts=sorted(random.sample(range(-40,41),m))
            pts=[]
            for t in ts:  # stereographic, common denominator cleared by scaling per point is not allowed; use convex curve (t, t^2) rotated instead
                pts.append((7*t-3*t*t, 3*t+7*t*t))
        ok=all(orient(pts[i],pts[j],pts[k])>0 for i,j,k in itertools.combinations(range(m),3))
        if ok: return pts
        pts=pts[::-1]
        ok=all(orient(pts[i],pts[j],pts[k])>0 for i,j,k in itertools.combinations(range(m),3))
        if ok: return pts

def orient(a,b,c): return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])

def above(P,h,a,b,c,k):
    # sign of: height of k minus plane through a,b,c at k, times orient(a,b,c) (>0)
    o=orient(P[a],P[b],P[c])
    # det of 4x4 [x y h 1] rows a,b,c,k
    def row(i): return (P[i][0],P[i][1],h[i])
    A=row(a);B=row(b);C=row(c);K=row(k)
    u=[B[i]-A[i] for i in range(3)];v=[C[i]-A[i] for i in range(3)];w=[K[i]-A[i] for i in range(3)]
    det=(u[0]*(v[1]*w[2]-v[2]*w[1])-u[1]*(v[0]*w[2]-v[2]*w[0])+u[2]*(v[0]*w[1]-v[1]*w[0]))
    return det*(1 if o>0 else -1)   # >0: k strictly above plane abc

def lower_faces(P,h,S):
    out=[]
    for a,b,c in itertools.combinations(S,3):
        if all(above(P,h,a,b,c,k)>0 for k in S if k not in (a,b,c)): out.append((a,b,c))
    return out

def diag(P,h,Q):
    # Q sorted cyclic. returns 0 if diagonal Q0-Q2 is lower, 1 if Q1-Q3, None if coplanar
    a,b,c,d=Q
    f=lower_faces(P,h,Q)
    if not f: return None
    if set(f)=={(a,b,c),(a,c,d)}: return 0
    if set(f)=={(a,b,d),(b,c,d)}: return 1
    raise Exception('bad quad faces %r'%(f,))

viol=[0,0,0,0]; cnt=[0,0,0,0]; skipped=0
ntrial=int(sys.argv[2]) if len(sys.argv)>2 else 40
for trial in range(ntrial):
    m=random.randint(6,9)
    P=convex_polygon(m)
    s=[random.randint(-50,50) for _ in range(m)]
    d=[random.randint(-50,50) for _ in range(m)]
    times=sorted(set(F(random.randint(-200,200),random.randint(1,7)) for _ in range(6)))
    hs=[[s[i]+t*t*d[i] for i in range(m)] for t in times]
    # Rule 1
    for Q in itertools.combinations(range(m),4):
        seq=[diag(P,h,Q) for h in hs]
        seq2=[x for x in seq if x is not None]
        ch=sum(1 for i in range(len(seq2)-1) if seq2[i]!=seq2[i+1])
        cnt[1]+=1
        if ch>1: viol[1]+=1
    for h in hs:
        full=lower_faces(P,h,range(m))
        # Rule 2
        for (a,b,c) in full:
            for k in range(m):
                if k in (a,b,c): continue
                Q=tuple(sorted((a,b,c,k)))
                dg=diag(P,h,Q); cnt[2]+=1
                pair=(Q[0],Q[2]) if dg==0 else (Q[1],Q[3]) if dg==1 else None
                if pair is None or k in pair: viol[2]+=1
        # Rule 3
        for S in itertools.combinations(range(m),5):
            quads=[tuple(x for x in S if x!=w) for w in S]
            dgs=[diag(P,h,Q) for Q in quads]
            if any(x is None for x in dgs): skipped+=1; continue
            cnt[3]+=1
            f=lower_faces(P,h,S)
            ok=len(f)==3
            if ok:
                common=set(f[0])&set(f[1])&set(f[2])
                ok=len(common)==1
            if ok:
                v=next(iter(common))
                for Q,dg in zip(quads,dgs):
                    if v in Q:
                        pair=(Q[0],Q[2]) if dg==0 else (Q[1],Q[3])
                        if v not in pair: ok=False
                # subset claim / special case
                for T in full:
                    if set(T)<=set(S) and T not in f: ok=False
            if not ok: viol[3]+=1
print('seed',sys.argv[1:], 'quad-sequences',cnt[1],'viol',viol[1],'| rule2 cases',cnt[2],'viol',viol[2],'| pentagon-times',cnt[3],'viol',viol[3],'| pentagon-times skipped (4 coplanar)',skipped)
