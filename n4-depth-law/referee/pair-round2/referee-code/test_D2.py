# D2 step by step.  y=0, x=1.
import numpy as np, collections
from lib import *
from test_inputs_section1 import fan_pattern, kpattern      # my own functions (prints that module's report once)
rng=np.random.default_rng(99); R=collections.Counter()
def planepts(C,x,y):
    """images p_k of C_k in R^4/span(C_x,C_y)"""
    Qm,_=np.linalg.qr(np.array([C[x],C[y]]).T,mode='complete'); return C@Qm[:,2:]
def incone(v,a,b):
    try: s,t=np.linalg.solve(np.array([a,b]).T,v)
    except np.linalg.LinAlgError: return False
    return s>0 and t>0
print('\n==== D2 ====')
# (i) every map: patterns of C (direction -C_x) and C^(x) (direction +C_x) have disjoint supports; no fan facet contains x
for V in range(5,13):
    for rep in range(300):
        C=rng.standard_normal((V,4)); y=0; x=1; g=rng.standard_normal(4)
        p=fan_pattern(C,V,y,g=g); pp=fan_pattern(C,V,y,dirsign=-1,g=g); R['random maps']+=1
        R['supports of p and p\' not disjoint']+= any(a and c for a,c in zip(p,pp))
        R['a fan facet {y-1,y,j,j+1} contains x']+= any(x in ((y-1)%V,y,j,(j+1)%V) for j in slots(y,V))
        R['a mirrored fan facet {x,x+1,j,j+1} contains y']+= any(y in (x,(x+1)%V,j,(j+1)%V) for j in slots(x,V))
        R['neighbouring covering slots with EQUAL sign']+= any(p[i]*p[i+1]>0 for i in range(len(p)-1))+any(pp[i]*pp[i+1]>0 for i in range(len(pp)-1))
# (ii) even V, one-sided extremal maps at y (w_y(C)=w_y(C^(x))=b) and at x (w_x(C)=w_x(C^(y))=b)
for fn,side in (('out/hits_G_d1.txt','y'),('out/hits_H_d1.txt','x')):
    hs=read_hits(fn); byV=collections.defaultdict(list)
    for h in hs: byV[int(h['head']['V'])].append(h)
    for V,L in byV.items():
        b=(V-4)//2; F=facets(V); y,x=0,1
        for h in L[:400]:
            C=h['C']; u=rng.standard_normal(4); p=planepts(C,x,y); tag='one-sided at %s: '%side; R[tag+'maps']+=1
            if side=='y':
                assert wT(C,F,u,[y])==b and wT(neg(C,[x]),F,u,[y])==b
                g=rng.standard_normal(4); pa=fan_pattern(C,V,y,g=g); pb=fan_pattern(C,V,y,dirsign=-1,g=g)
                R[tag+'patterns are not {k=0, k=b}']+= sorted([pa,pb])!=sorted([kpattern(V,0),kpattern(V,b)])
                R[tag+'-p_{y-1} not in cone(p_j,p_{j+1}) for some slot']+= not all(incone(-p[(y-1)%V],p[j],p[(j+1)%V]) for j in slots(y,V))
                side_=[np.sign(np.linalg.det(np.array([p[(y-1)%V],p[(y+2+m)%V]]))) for m in range(2*b+1)]
                R[tag+'sides of p_{y+2..y-2} w.r.t. R p_{y-1} do not alternate']+= any(side_[m]==side_[m+1] for m in range(2*b))
                R[tag+'p_{y+2}, p_{y-2} not on the same side']+= side_[0]!=side_[-1]
                R[tag+'-p_{y-1} IN cone(p_{y+2},p_{y-2})  (D2 says never)']+= incone(-p[(y-1)%V],p[(y+2)%V],p[(y-2)%V])
            else:
                assert wT(C,F,u,[x])==b and wT(neg(C,[y]),F,u,[x])==b
                g=rng.standard_normal(4); pa=fan_pattern(C,V,x,apex=+1,g=g); pb=fan_pattern(C,V,x,apex=+1,dirsign=-1,g=g)
                R[tag+'mirrored patterns do not cover every slot exactly once with +']+= [a+c for a,c in zip(pa,pb)]!=[1]*(2*b)
                R[tag+'-p_{x+1} not in cone(p_j,p_{j+1}) for some slot j=x+2..x-3']+= not all(incone(-p[(x+1)%V],p[j],p[(j+1)%V]) for j in slots(x,V))
                R[tag+'last slot: -p_{x+1} not in cone(p_{y-2},p_{y-1})']+= not incone(-p[(x+1)%V],p[(y-2)%V],p[(y-1)%V])
                R[tag+'-p_{y-1} NOT in cone(p_{y+2},p_{y-2})  (D2 says always in)']+= not incone(-p[(y-1)%V],p[(y+2)%V],p[(y-2)%V])
for k,v in sorted(R.items()): print('%7d  %s'%(v,k))
