# own encoding, written from the text of PROOFS-ladder.md
import itertools as I
from pysat.solvers import Solver
# points: ('b',j), ('c',k). members: (j,k,i) with hub i.
class Enc:
    def __init__(s,B,C,H,members,use=('S1','S2','S3','S4','S5','J','K'),forms=(0,1,2,3)):
        s.B,s.C,s.H=B,C,H; s.M=members; s.P=[('b',j) for j in B]+[('c',k) for k in C]
        s.n=1; s.v={}; s.cl=[]; s.tag=[]
        s.orders()
        if 'S1' in use: s.S1()
        if 'S2' in use: s.S2()
        s.pairs(use)
        for f in forms:
            if 'K' in use: s.K(f&1,f&2)
            if 'J' in use: s.J(f&1,f&2)
    def var(s,*k):
        if k not in s.v: s.n+=1; s.v[k]=s.n
        return s.v[k]
    def add(s,tag,c):
        c=[x for x in c if x is not False]
        if any(x is True for x in c): return
        s.cl.append(c); s.tag.append(tag)
    def lt(s,p,q):  # place(p)<place(q); returns literal/True/False
        if p[0]!=q[0]: return p[0]=='b'
        return s.var('pl',p,q) if p<q else -s.var('pl',q,p)
    def tl(s,h,g):  # time h < time g
        return s.var('t',h,g) if h<g else -s.var('t',g,h)
    @staticmethod
    def neg(x): return (not x) if isinstance(x,bool) else -x
    def orders(s):
        for G,f in ((s.P,s.lt),(s.H,s.tl)):
            for a,b,c in I.permutations(G,3):
                s.add('ord',[s.neg(f(a,b)),s.neg(f(b,c)),f(a,c)])
    def cv(s,h,p,q,r): return s.var('s',h,*sorted((p,q,r)))   # convex: middle below the segment
    def S1(s):
        for q in I.permutations(s.P,4):
            o=[s.neg(s.lt(q[i],q[i+1])) for i in range(3)]
            if True in o: continue
            for h in s.H:
                x=[s.cv(h,q[0],q[1],q[2]),s.cv(h,q[0],q[1],q[3]),s.cv(h,q[0],q[2],q[3]),s.cv(h,q[1],q[2],q[3])]
                for a,b,c in I.combinations(x,3):
                    s.add('S1',o+[-a,b,-c]); s.add('S1',o+[a,-b,c])
    def S2(s):
        for t in I.permutations(s.H,3):
            o=[-s.tl(t[0],t[1]),-s.tl(t[1],t[2])]
            for tr in I.combinations(s.P,3):
                a,b,c=[s.cv(h,*tr) for h in t]
                s.add('S2',o+[-a,b,-c]); s.add('S2',o+[a,-b,c])
    # below(p;q,r;h): p below the line through q and r, as auxiliary variable; equals cv iff p is the middle one
    def below(s,p,q,r,h):
        q,r=sorted((q,r)); k=('bel',p,q,r,h)
        if k in s.v: return s.v[k]
        x=s.var(*k); c=s.cv(h,p,q,r)
        for l,m,n in I.permutations((p,q,r)):
            o=[s.neg(s.lt(l,m)),s.neg(s.lt(m,n))]
            if m==p: s.add('def',o+[-x,c]); s.add('def',o+[x,-c])
            else:    s.add('def',o+[-x,-c]); s.add('def',o+[x,c])
        return x
    def inner(s,p,q): return s.lt(q,p) if p[0]=='b' else s.lt(p,q)   # p nearer the centre than q
    # under(side,T,U,h): on that side segment T is below segment U at time h, measured at the inner corner
    def under(s,side,T,U,h):
        k=('un',side,T[:2],U[:2],h)
        if k in s.v: return s.v[k]
        x=s.var(*k)
        t,u=(('b',T[0]),('b',U[0])) if side=='b' else (('c',T[1]),('c',U[1]))
        to,uo=(('c',T[1]),('c',U[1])) if side=='b' else (('b',T[0]),('b',U[0]))
        o=-s.inner(u,t); y=s.below(u,t,to,h)       # u inner: u above line t,to
        s.add('def',[o,-x,-y]); s.add('def',[o,x,y])
        o=-s.inner(t,u); y=s.below(t,u,uo,h)       # t inner: t below line u,uo
        s.add('def',[o,-x,y]); s.add('def',[o,x,-y])
        return x
    def pairs(s,use):
        for T,U in I.permutations(s.M,2):
            h,g=T[2],U[2]
            if h==g:
                if 'S3' in use:
                    a,b=s.under('b',T,U,h),s.under('c',T,U,h); s.add('S3',[-a,b]); s.add('S3',[a,-b])
                continue
            o=-s.tl(h,g)
            b,c,b2,c2=('b',T[0]),('c',T[1]),('b',U[0]),('c',U[1])
            if T[0]==U[0]:
                if 'S4' in use: s.add('S4',[o,s.below(c,b,c2,h),s.below(c,b,c2,g)])
            elif T[1]==U[1]:
                if 'S4' in use: s.add('S4',[o,s.below(b,b2,c,h),s.below(b,b2,c,g)])
            elif 'S5' in use:
                for sd in 'bc': s.add('S5',[o,s.under(sd,T,U,h),s.under(sd,T,U,g)])
    # near/far corner of member: mirror=0: far role b, else swapped
    def cor(s,T,m): 
        a=(('b',T[0]),('c',T[1])); return (a[1],a[0]) if m else a
    def low(s,p,q,r,h,flip): x=s.below(p,q,r,h); return -x if flip else x
    def triples(s,m,flip):
        for T1,T2 in I.permutations(s.M,2):
            if T1[2]!=T2[2]: continue
            for T3 in s.M:
                if T3[2]==T1[2]: continue
                t,t3=T1[2],T3[2]
                pre=[s.tl(t,t3) if flip else s.tl(t3,t)]
                pre.append(s.under('b',T1,T2,t) if flip else s.under('b',T2,T1,t))
                yield T1,T2,T3,t,t3,pre
    def K(s,m,flip):
        for T1,T2,T3,t,t3,pre in s.triples(m,flip):
            (b,c),(b2,c2),(b3,c3)=[s.cor(T,m) for T in (T1,T2,T3)]
            if c3!=c: continue
            p=pre+[s.inner(c,c2),s.low(b,b2,c,t,flip),s.low(c2,b,c,t3,flip),s.low(c2,b,c,t,flip)]
            s.add('K',[-x for x in p])
    def J(s,m,flip):
        for T1,T2,T3,t,t3,pre in s.triples(m,flip):
            (b,c),(b2,c2),(b3,c3)=[s.cor(T,m) for T in (T1,T2,T3)]
            if b3!=b or c3==c2: continue
            p=pre+[s.inner(b,b2),s.low(b,b2,c3,t,flip),s.low(c2,b,c3,t3,flip),s.low(c2,b,c3,t,flip)]
            s.add('J',[-x for x in p])
def grid(p,m): return list(range(1,p+1)),list(range(1,m+1)),list(range(1-m,p)),[(j,k,j-k) for j in range(1,p+1) for k in range(1,m+1)]
ALL=('S1','S2','S3','S4','S5','J','K')
