import sys, json, random
sys.path.insert(0,'/home/claude/review78/rev')
from mylib import *
from c1_tests import tipdata
d=json.load(open('/home/claude/review78/L1_counterexample_n7.json'))
H=[tuple(p) for p in d['H']]; Q=[tuple(q) for q in d['apexes']]; G=[tuple(p) for p in d['gamma']]
n=len(H); m=len(G)
rng=random.Random(11)
# genericity of H
import itertools
z=[c for c in itertools.combinations(range(n),4) if det4(*[H[i] for i in c])==0]
print('zero 4x4 minors of H:',len(z))
# x(H), sum phi at apexes
xs=set()
for s in range(4):
    r=random.Random(s); xs.add(xH(H,r))
print('x(H) over 4 perturbations:',xs)
ph=[]; 
for k in range(n):
    s,p,nc,_=tipdata(H,k,Q[k]); ph.append(s+p)
print('phi_k:',ph,'sum',sum(ph))
# lk(gamma,-H) several ways
negH=[neg(v) for v in H]
vals=[]
for s in range(5):
    r=random.Random(100+s); p=rvec(r,10**9)
    vals.append(('A=gamma,B=-H',lk(G,negH,p)))
    vals.append(('A=-H,B=gamma',lk(negH,G,p)))
    K=perturb(negH,r,M=10**12,r=1000)
    vals.append(('A=gamma,B=pert(-H)',lk(G,K,p)))
print('lk(gamma,-H):',sorted(set(v for _,v in vals)), 'from',len(vals),'evaluations')
# antipodal consecutive points?
print('consecutive antipodal pairs in gamma:',sum(1 for i in range(m) if all(a==-b for a,b in zip(G[i],G[(i+1)%m]))))
# cost from definitions
def costs(G):
    tot=0; lst=[]; deg=0
    for i in range(m):
        a,b=G[i],G[(i+1)%m]
        for k in range(n):
            vk,vk1,q=H[k],H[(k+1)%n],Q[k]
            da=det4(vk,q,vk1,a); db=det4(vk,q,vk1,b)
            if da==0 or db==0: deg+=1; continue
            if sg(da)==sg(db): continue
            kap=ker5([a,b,vk,vk1,q])
            if 0 in kap: deg+=1; continue
            s=sg(kap[0]); assert sg(kap[1])==s
            al,be,t=-s*sg(kap[2]),-s*sg(kap[3]),-s*sg(kap[4])
            inside=al<0 and be<0 and t<0
            iota=sg(db)
            c=1 if ((iota==-1 and not inside) or (iota==1 and inside)) else 0
            c2=1 if ((iota==1 and not inside) or (iota==-1 and inside)) else 0
            tot+=c; lst.append((i,k,'up' if iota==1 else 'down',inside,c,c2))
    return tot,lst,deg
tot,lst,deg=costs(G)
print('cost(gamma) =',tot,' degenerate tests:',deg)
for e in lst: print('  seg',e[0],'sphere',e[1],e[2],'inside -Delta' if e[3] else 'outside','cost',e[4],'(swapped rule cost',e[5],')')
print('swapped-rule total:',sum(e[5] for e in lst))
# does gamma touch -H or H? check distances crude: any vertex of gamma equal to +-H vertices direction
