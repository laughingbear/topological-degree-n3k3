import numpy as np, time, json
from itertools import combinations
from scipy.optimize import linprog
rng=np.random.default_rng(4)
def gap(P,ms):
    cor=sorted(set(c for t in ms for c in t)); ix={c:i for i,c in enumerate(cor)}; nc=len(cor); n=nc+4*len(ms)+1
    A=[];Ae=[]
    for j,t in enumerate(ms):
        for c in cor:
            row=np.zeros(n); row[nc+4*j:nc+4*j+4]=P[c]; row[ix[c]]-=1
            if c in t: Ae.append(row)
            else: row[-1]=1; A.append(row)
    c=np.zeros(n);c[-1]=-1
    r=linprog(c,A_ub=np.array(A),b_ub=np.zeros(len(A)),A_eq=np.array(Ae),b_eq=np.zeros(len(Ae)),bounds=[(None,None)]*(n-1)+[(0,1)],method='highs')
    return -r.fun if r.status==0 else 0.
d=json.load(open('../GRID-7x7-47-members-no-circle.json'))
R=np.array(d['rays'],float); R/=np.linalg.norm(R,axis=1)[:,None]; mem=d['members']
print(len(mem),"members; contradictory fours listed",len(d['contradictory_fours']),d['contradictory_fours'][:2])
MS=[tuple(m) for m in mem]; print("sample",MS[:3])
t0=time.time();n=0;f4=0;found=[]
while time.time()-t0<70 and len(found)<3:
    n+=1
    # long thin triangles near four lines of a twisted (hyperboloid) position
    P=np.ones((12,4))
    if n%2: P[:,:3]=rng.normal(size=(12,3))
    else:
        a0=rng.uniform(0,2*np.pi)
        for i in range(4):
            a=a0+np.pi/2*i+rng.normal()*.2; b=a+rng.uniform(.8,1.8)
            p=np.array([np.cos(a),np.sin(a),0])*1.5+rng.normal(size=3)*.3; q=np.array([np.cos(b),np.sin(b),0])*1.5+rng.normal(size=3)*.3
            P[3*i,:3]=p;P[3*i+1,:3]=q;P[3*i+2,:3]=(p+q)/2+rng.normal(size=3)*.6
    P=np.round(P,3)
    ms=[(3*i,3*i+1,3*i+2) for i in range(4)]
    if gap(P,ms)>1e-9: continue
    f4+=1
    g=[gap(P,[m for m in ms if m!=o]) for o in ms]
    if min(g)>1e-6: found.append((P.tolist(),g)); print("FOUND",n,g,flush=True)
print("samples",n,"all four contradictory",f4,"with every three fine",len(found))
json.dump(found,open('p7.json','w'))
