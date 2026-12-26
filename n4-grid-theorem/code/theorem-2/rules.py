# soundness of the circle rules, independent of lift.py/homog.py
import json,itertools as I,subprocess,random,sys
import numpy as np
from scipy.optimize import linprog
lib=json.load(open('library.json'))
TRI={'path':(7,[(0,1,2),(0,3,4),(1,5,6)]),'one':(8,[(0,1,2),(0,3,4),(5,6,7)])}
def ss(t):
    inv=sum(1 for i in range(len(t)) for j in range(i) if t[j]>t[i]);return (-1)**inv,tuple(sorted(t))
def cnf(n,tris,rule,fn):
    # points 0..n-1 lifted (p,h_p), point n = (0,0,0,0,1). all 5-tuples
    N=n+1;num={q:i+1 for i,q in enumerate(I.combinations(range(N),5))}
    X=lambda *t:(lambda s:s[0]*num[s[1]])(ss(t))
    S=set();add=lambda pat:S.add(tuple(sorted({-x for x in pat})))
    for A in I.combinations(range(N),3):
        rest=[p for p in range(N) if p not in A]
        for p,q,r,s in I.combinations(rest,4):
            t=((X(*A,p,q),X(*A,r,s)),(X(*A,p,r),X(*A,s,q)),(X(*A,p,s),X(*A,q,r)))
            for sg in (1,-1):
                for e in I.product((1,-1),repeat=3): add([l for (x,y),z in zip(t,e) for l in (z*x,z*sg*y)])
    for T in tris:
        # a linear function 0 on T, >0 on all others incl. n: in the quotient by T (dimension 2) all lie in an open half plane, so no p,q,r turns fully round
        for p,q,r in I.combinations([x for x in range(N) if x not in T],3):
            add([X(*T,p,q),X(*T,q,r),X(*T,r,p)]);add([-X(*T,p,q),-X(*T,q,r),-X(*T,r,p)])
    if rule:
        for f,b in rule: S.add(((1 if b else -1)*X(*f,n),))   # det(lifted p,q,r,s, e5) = det(p,q,r,s)
    S=[c for c in S if not any(-x in c for x in c)]
    open(fn,'w').write(f'p cnf {len(num)} {len(S)}\n'+'\n'.join(' '.join(map(str,c))+' 0' for c in S)+'\n')
for k,(n,tris) in TRI.items():
    cnf(n,tris,None,'/tmp/ru.cnf');print(k,'without rule:',subprocess.run(['./core','/tmp/ru.cnf','1','60'],capture_output=True,text=True).stderr.strip())
    for i,ru in enumerate(lib[k]):
        cnf(n,tris,ru,'/tmp/ru.cnf');r=subprocess.run(['./core','/tmp/ru.cnf','1','60'],capture_output=True,text=True)
        print(k,i,len(ru),r.stderr.strip() or 'ERR',flush=True)
# second way: random real points
rng=np.random.default_rng(5)
def heights(V,tris):
    # y1,y2,y3 in R^4: (y_i-y_j)(p)>=1 for p in T_i not T_j ; =0 shared
    A=[];E=[]
    for i,j in I.permutations(range(3),2):
        for p in tris[i]:
            row=np.zeros(12);row[4*i:4*i+4]=V[p];row[4*j:4*j+4]=-V[p]
            if p in tris[j]: E.append(row)
            else: A.append(-row)
    r=linprog(np.zeros(12),A_ub=np.array(A),b_ub=-np.ones(len(A)),A_eq=np.array(E),b_eq=np.zeros(len(E)),bounds=[(None,None)]*12,method='highs')
    return r.status==0
for k,(n,tris) in TRI.items():
    hits=[0]*len(lib[k]);badh=[0]*len(lib[k]);base=[0,0]
    for rd in range(60):
        V=rng.standard_normal((60000,n,4))*np.exp(rng.standard_normal((60000,1,4))*0)
        D={}
        for ru in lib[k]:
            for f,b in ru:
                f=tuple(f)
                if f not in D: D[f]=np.linalg.det(V[:,f,:])>0
        for i,ru in enumerate(lib[k]):
            m=np.stack([D[tuple(f)]==b for f,b in ru]).all(0)
            for q in np.nonzero(m)[0]:
                if hits[i]>=60: break
                hits[i]+=1;badh[i]+=heights(V[q],tris)
        if rd==0:
            for q in range(200): base[heights(V[q],tris)]+=1
    print(k,'random real points matching the rule:',hits,'of these with common heights:',badh,'| all random triples: circle/heights',base,flush=True)
