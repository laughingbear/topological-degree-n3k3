# LP test: whenever the sign hypothesis of a lemma holds (and T1,T2 are ordered as stated) the three members must have no common heights
import numpy as np, opt
rng=np.random.default_rng(5)
def H(b,c,tau):
    a,h=b[2]/b[3],(b[1]-tau*b[0])/b[3];x,g=c[2]/c[3],(c[1]-tau*c[0])/c[3]
    return (h*x-g*a)/(x-a)
def pt(side): 
    s=np.exp(rng.normal(size=2)*1.5);return np.array([rng.normal()*s[0],rng.normal()*s[1],side*np.exp(rng.normal()),1.])
def pos(p): return abs(p[2]/p[3])
def below(b,c,b2,c2,t):   # segment bc below b2c2 at time t
    def h(p): return (p[1]-t*p[0])/p[3]
    def at(b,c,x):
        a,z=b[2]/b[3],c[2]/c[3];return h(b)+(h(c)-h(b))*(x-a)/(z-a)
    l=h(b2)>at(b,c,b2[2]) if pos(b2)<pos(b) else h(b)<at(b2,c2,b[2])
    r=h(c2)>at(b,c,c2[2]) if pos(c2)<pos(c) else h(c)<at(b2,c2,c[2])
    return l and r
cnt={};fail={};lpfree={}
import itertools
for it in range(400000):
    t=0.;t3=rng.normal()*np.exp(rng.normal())
    b,b2,b3=pt(-1),pt(-1),pt(-1);c,c2,c3=pt(1),pt(1),pt(1)
    up=t3>t;lt=(lambda x,y:x>y) if up else (lambda x,y:x<y)
    if not (below(b,c,b2,c2,t) if up else below(b2,c2,b,c,t)): continue
    hyp=[]
    if pos(b)<pos(b2) and lt(H(b,c3,t),H(b2,c3,t)) and lt(H(b,c2,t3),H(b,c3,t3)) and lt(H(b,c2,t),H(b,c3,t)): hyp.append(('J',(b,c3)))
    if pos(b)<pos(b2) and lt(H(b,c2,t),H(b2,c2,t)): hyp.append(('J=',(b,c2)))
    if pos(c)<pos(c2) and lt(H(b3,c,t),H(b3,c2,t)) and lt(H(b2,c,t3),H(b3,c,t3)) and lt(H(b2,c,t),H(b3,c,t)): hyp.append(('Jm',(b3,c)))
    if pos(c)<pos(c2) and lt(H(b2,c,t),H(b2,c2,t)): hyp.append(('Jm=',(b2,c)))
    if pos(c)<pos(c2) and lt(H(b,c,t),H(b2,c,t)) and lt(H(b,c2,t3),H(b,c,t3)) and lt(H(b,c2,t),H(b,c,t)): hyp.append(('K',(b3,c)))
    if pos(b)<pos(b2) and lt(H(b,c,t),H(b,c2,t)) and lt(H(b2,c,t3),H(b,c,t3)) and lt(H(b2,c,t),H(b,c,t)): hyp.append(('Km',(b,c3)))
    for nm,T3 in hyp:
        nm+='^' if up else ''
        if cnt.get(nm,0)>=150: continue
        X=[np.array([1,t,0,0]),np.array([1,t3,0,0]),b,c,b2,c2];idx=[]
        for p in T3:
            q=[i for i,x in enumerate(X) if x is p]
            if q: idx.append(q[0])
            else: X.append(p);idx.append(len(X)-1)
        X=np.array([x/np.linalg.norm(x) for x in X])
        bad,mn=opt.lpcheck(X,[(0,2,3),(0,4,5),(1,*idx)])
        cnt[nm]=cnt.get(nm,0)+1
        # is the pair T3 with T1 and T2 crossing? count free triples separately
        if mn>1e-6: fail[nm]=fail.get(nm,0)+1
print('cases',cnt);print('lemma fails (common heights exist):',fail)
