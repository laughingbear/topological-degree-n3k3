#!/usr/bin/env python3
"""Referee's exact check of section A.  usage: python3 -I exactA.py maps.json
Integer arithmetic only.  Degree from the CLAIMS.md formula (cyclic rows, closing edge (V-1,0)),
cross-checked against a geometric orientation (exact convex hull of rational moment-curve points)."""
import json, sys, itertools, random
from fractions import Fraction

def det4(a, b, c, d):
    a0,a1,a2,a3=a; b0,b1,b2,b3=b; c0,c1,c2,c3=c; d0,d1,d2,d3=d
    m01=c0*d1-c1*d0; m02=c0*d2-c2*d0; m03=c0*d3-c3*d0
    m12=c1*d2-c2*d1; m13=c1*d3-c3*d1; m23=c2*d3-c3*d2
    return (a0*(b1*m23-b2*m13+b3*m12) - a1*(b0*m23-b2*m03+b3*m02)
            + a2*(b0*m13-b1*m03+b3*m01) - a3*(b0*m12-b1*m02+b2*m01))
sgn=lambda x:(x>0)-(x<0)

def facets(n):
    """ordered tuples (i,i+1,j,j+1) positions mod n, i<j, disjoint edges"""
    out=[]
    for i in range(n):
        for j in range(i+2,n):
            if (j+1)%n==i: continue
            out.append((i,(i+1)%n,j,(j+1)%n))
    return out

def degree(vecs, u):
    """vecs in cyclic order.  CLAIMS formula."""
    n=len(vecs); tot=0
    for (i,i1,j,j1) in facets(n):
        R=[vecs[i],vecs[i1],vecs[j],vecs[j1]]
        D=det4(*R); assert D!=0
        s=sgn(D); inside=True
        for r in range(4):
            Q=list(R); Q[r]=u; x=det4(*Q)
            assert x!=0, "u not generic"
            if sgn(x)!=s: inside=False; break
        if inside: tot+=s
    return tot

def degree_geom(vecs, u):
    """independent orientation: outward orientation of facets of conv of moment-curve points,
    normalised to +1 on facet (0,1,2,3) sorted. Facet rows SORTED by position."""
    n=len(vecs)
    P=[[Fraction(k+1)**e for e in range(1,5)] for k in range(n)]
    cen=[sum(p[e] for p in P)/n for e in range(4)]
    def ori(G):
        return sgn(det4(*[[P[g][e]-cen[e] for e in range(4)] for g in G]))
    o0=ori((0,1,2,3)); tot=0
    for f in facets(n):
        G=tuple(sorted(f))
        # check it IS a facet of the hull: all other points on one side
        base=P[G[0]]; rows=[[P[g][e]-base[e] for e in range(4)] for g in G[1:]]
        side={sgn(det4(*(rows+[[P[k][e]-base[e] for e in range(4)]]))) for k in range(n) if k not in G}
        assert len(side)==1 and 0 not in side
        R=[vecs[g] for g in G]; D=det4(*R); s=sgn(D)
        if all(sgn(det4(*[u if r==q else R[q] for q in range(4)]))==s for r in range(4)):
            tot+=s*ori(G)*o0
    return tot

def all_minors_nonzero(C):
    mn=None
    for S in itertools.combinations(range(len(C)),4):
        d=abs(det4(*[C[s] for s in S]))
        if d==0: return 0
        mn=d if mn is None else min(mn,d)
    return mn

def cuts_exact(C):
    """max # cyclic sign changes over all cells of the arrangement {h: h.C_i=0}.
    Every cell is a pointed cone with an extreme ray lying on exactly 3 of the hyperplanes."""
    V=len(C); best=0; arg=None
    for a,b,c in itertools.combinations(range(V),3):
        base=[0]*V
        for x in range(V):
            if x not in (a,b,c):
                base[x]=sgn(det4(C[a],C[b],C[c],C[x])); assert base[x]
        for sa in (1,-1):
            for sb in (1,-1):
                for sc in (1,-1):
                    s=list(base); s[a]=sa; s[b]=sb; s[c]=sc
                    ch=sum(1 for i in range(V) if s[i]!=s[(i+1)%V])
                    if ch>best: best=ch; arg=(a,b,c,sa,sb,sc)
    return best,arg

def cuts_sampled(C, N, rng):
    V=len(C); best=0
    for _ in range(N):
        h=[rng.randint(-10**6,10**6) for _ in range(4)]
        s=[sgn(sum(h[k]*C[i][k] for k in range(4))) for i in range(V)]
        if 0 in s: continue
        best=max(best,sum(1 for i in range(V) if s[i]!=s[(i+1)%V]))
    return best

def analyse(name, C, rng, nu=6):
    V=len(C); b=(V-3)//2
    mn=all_minors_nonzero(C)
    us=[[3,-7,11,5],[-13,2,9,-4]]+[[rng.randint(-999,999) for _ in range(4)] for _ in range(nu)]
    # also u near -C_v (the M_4(v) viewpoint): u = -K*C_v + small generic
    us+=[[-10**6*C[v][k]+rng.randint(-3,3) for k in range(4)] for v in (0,V//2)]
    def deg_checked(vecs):
        ds={degree(vecs,u) for u in us}
        assert len(ds)==1, ("degree depends on u!",ds)
        g={degree_geom(vecs,u) for u in us[:2]}
        assert g==ds, ("geometric orientation disagrees",g,ds)
        return ds.pop()
    D=deg_checked(C); s=1 if D>=0 else -1
    a=[]
    for j in range(V):
        rest=[C[x] for x in range(V) if x not in (j,(j+1)%V)]
        a.append(s*(D-deg_checked(rest)))
    c=[]
    for j in range(V):
        rest=[C[x] for x in range(V) if x!=j]
        c.append(s*(D-deg_checked(rest)))
    cut,arg=cuts_exact(C); cs=cuts_sampled(C,20000,rng)
    assert cs<=cut
    print(f"{name}: V={V} minors_nonzero={mn>0} (min|minor|={mn}) deg={D} (|u|s tried={len(us)}, u-independent) b={b}")
    print(f"   pair costs a={a} sum={sum(a)} cheap={sum(1 for x in a if x<=b)} min={min(a)}")
    print(f"   single costs c={c} max|c|={max(abs(x) for x in c)} (Lemma A bound {b})")
    print(f"   cuts exact={cut} at {arg}; sampled lower bound={cs}")
    return dict(V=V,deg=D,a=a,sum=sum(a),cheap=sum(1 for x in a if x<=b),cuts=cut)

if __name__=="__main__":
    rng=random.Random(20261128)
    M=json.load(open(sys.argv[1]))
    for k,C in M.items(): analyse(k,C,rng)
