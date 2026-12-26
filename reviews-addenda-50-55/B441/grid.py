import json,itertools,time
from circ import circle,lp_feasible
g=json.load(open('../GRID-7x7-47-members-no-circle.json'));ray={i:tuple(r) for i,r in enumerate(g['rays'])}
T=[tuple(t) for t in g['members']];n=len(T);t0=time.time()
print(T[:3],g['contradictory_fours'])
assert all(len(set(a)&set(b))<=1 for a,b in itertools.combinations(T,2))
def cross(s,t):
    cols=[(p,1) for p in s]+[(p,-1) for p in t]
    # common point of cones not explained by the shared corner: weight 1 on unshared corners
    sh=set(s)&set(t)
    rows=[[sg*ray[p][r] for p,sg in cols]+[0] for r in range(4)]+[[0 if p in sh else 1 for p,_ in cols]+[1]]
    return lp_feasible(rows,6)[0]
print('crossing pairs',sum(cross(a,b) for a,b in itertools.combinations(T,2)),flush=True)
def noheights(S,ray):
    k=len(S);cols=[]
    for i in range(k):
        for j in range(k):
            if i!=j:
                for p in S[i]:
                    c=[0]*(4*k+1)
                    for r in range(4): c[4*i+r]=ray[p][r];c[4*j+r]=-ray[p][r]
                    c[-1]=0 if p in S[j] else 1
                    cols.append(c)
    return lp_feasible([[c[r] for c in cols]+[1 if r==4*k else 0] for r in range(4*k+1)],len(cols))[0]
def onecircle(S,ray):
    k=len(S);cols=[]
    for i in range(k):
        j=(i+1)%k
        for a,b,sg in((i,j,1),(j,i,-1)):
            for p in S[a]:
                c=[0]*(4*(k-1)+1);v=[sg*x for x in ray[p]]
                for r in range(4):
                    if i<k-1: c[4*i+r]+=v[r]
                    if i>0: c[4*(i-1)+r]-=v[r]
                c[-1]=0 if p in S[b] else 1
                cols.append(c)
    return lp_feasible([[c[r] for c in cols]+[1 if r==4*(k-1) else 0] for r in range(4*(k-1)+1)],len(cols))[0]
if __name__=='__main__':
    for f in g['contradictory_fours']:
        S=[T[i] for i in f] if isinstance(f[0],int) else [tuple(x) for x in f]
        print('four',f,'no common heights',noheights(S,ray),'one viewpoint',any(onecircle([S[0]]+[S[i] for i in o],ray) for o in itertools.permutations((1,2,3))),flush=True)
    print('triples with a circle',sum(circle(t,ray) for t in itertools.combinations(T,3)),'of',n*(n-1)*(n-2)//6,'%.0fs'%(time.time()-t0))
