# Own decision program for V, W, V', W' (and N1,N2). Everything unknown.
# A linear function d on R^4 = 4 unknown reals. Hub at t = (0,0,1,t). Corner = 4 unknown reals.
import sys,time
from z3 import *
def corner(n,norm):
    if norm and n=='p': return [RealVal(1),RealVal(0),RealVal(0),RealVal(0)]
    if norm and n=='q': return [RealVal(0),RealVal(1),RealVal(0),RealVal(0)]
    return [Real(f'{n}{k}') for k in range(4)]
def ev(d,c): return Sum([d[k]*c[k] for k in range(4)])
def build(order, members, pairs, circle, norm=True, forbid=True):
    """order: hub names in time order; members: hub->(corner,corner);
    pairs: list of (earlier,later) that do not cross; circle: 3 hub names, no circle demanded if forbid"""
    s=[]; C={}
    for h,mm in members.items():
        for x in mm: C.setdefault(x,corner(x,norm))
    T={h:Real('t_'+h) for h in order}
    for x,y in zip(order,order[1:]): s.append(T[x]<T[y])
    # directions in the order p,p',q',q, inside an open half plane: all 2x2 determinants > 0
    # (orientation p=(1,0), q=(0,1))
    base=[c for c in ('p','P','Q','q') if c in C]
    for i in range(len(base)):
        for j in range(i+1,len(base)):
            a,b=C[base[i]],C[base[j]]; s.append(a[0]*b[1]-a[1]*b[0]>0)
    hub=lambda h:[RealVal(0),RealVal(0),RealVal(1),T[h]]
    def sep(d,h1,h2):
        r=[ev(d,hub(h1))<0, ev(d,hub(h2))>0]
        m1,m2=members[h1],members[h2]
        for c in m1: r.append(ev(d,C[c])==0 if c in m2 else ev(d,C[c])<0)
        for c in m2:
            if c not in m1: r.append(ev(d,C[c])>0)
        return r
    D={}
    for (a,b) in pairs:
        D[a,b]=[Real(f'd_{a}_{b}_{k}') for k in range(4)]; s+=sep(D[a,b],a,b)
    if circle and forbid:
        a,b,c=circle
        x=[Real(f'x{k}') for k in range(4)]; y=[Real(f'y{k}') for k in range(4)]
        s+=sep(x,a,b)+sep(y,b,c)+sep([x[k]+y[k] for k in range(4)],a,c)
    return s,C,T,D
# P=p', Q=q'; A=(p',q), B=(p,q'), O=(p',q'), e=(p,q)
base={'A':('P','q'),'B':('p','Q'),'O':('P','Q'),'e':('p','q')}
L={
 'V' :(['A','O','e','a','B'],dict(base,a=('P','qs')),('O','e','a')),
 'W' :(['B','a','e','O','A'],dict(base,a=('P','qs')),('a','e','O')),
 "V'":(['A','h','e','O','B'],dict(base,h=('ps','Q')),('h','e','O')),
 "W'":(['B','O','e','h','A'],dict(base,h=('ps','Q')),('O','e','h')),
}
def allpairs(o): return [(o[i],o[j]) for i in range(5) for j in range(i+1,5)]
def run(cons,sec):
    t=time.time(); S=SolverFor('QF_NRA'); S.set('timeout',sec*1000); S.add(cons); r=S.check()
    return r,time.time()-t,(S.model() if r==sat else None)
if __name__=='__main__':
    mode=sys.argv[1]; sec=int(sys.argv[2])
    names=sys.argv[3:] or list(L)
    for n in names:
        o,m,c=L[n]
        if mode in('min','naive'):  # neighbours at both ends of the order only, plus no circle
            pr=[(o[0],o[1]),(o[3],o[4])]
            r=run(build(o,m,pr,c,norm=(mode=='min'))[0],sec)
        elif mode=='all': r=run(build(o,m,allpairs(o),c)[0],sec)
        elif mode=='circleok': r=run(build(o,m,allpairs(o),c,forbid=False)[0],sec)
        elif mode=='drop1': r=run(build(o,m,[(o[3],o[4])],c)[0],sec)
        elif mode=='drop2': r=run(build(o,m,[(o[0],o[1])],c)[0],sec)
        print(mode,n,r[0],round(r[1],2),flush=True)
        if r[2] is not None: print('   ',r[2],flush=True)
