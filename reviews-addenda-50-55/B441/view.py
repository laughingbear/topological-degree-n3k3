import sys,pickle,itertools,random,time
from circ import lp_feasible,PAIRS
from fam import *
def fixed_rays(m,M):
    from p822 import rays
    R=rays(m,M);q=4*(M+m)
    for i in (-(m-1),m-1):R['A',i]=(0,0,1,q**(2*i)) if i>=0 else (0,0,q**(-2*i),1)
    return R
def cone_vec(T,ray,rng):
    cols=[]
    for s,(i,j) in enumerate(PAIRS):
        for (a,b,sg) in ((i,j,1),(j,i,-1)):
            for p in T[a]:
                v=[sg*x for x in ray[p]];c=[0]*9
                if s==0:c[0:4]=v
                elif s==1:c[0:4]=[-x for x in v];c[4:8]=v
                else:c[4:8]=[-x for x in v]
                c[8]=0 if p in T[b] else 1
                cols.append((c,s,v))
    rng.shuffle(cols)
    ok,x,D=lp_feasible([[c[0][r] for c in cols]+[1 if r==8 else 0] for r in range(9)],len(cols))
    if not ok: return None
    v=[0]*4
    for t,(c,s,w) in zip(x,cols):
        if s==0:
            for k in range(4): v[k]+=t*w[k]
    return v,D
def before(Ti,Tj,v,ray):
    cols=[ray[p] for p in Ti]+[[-x for x in ray[p]] for p in Tj]
    rows=[]
    for r in range(4):
        sg=-1 if v[r]<0 else 1
        rows.append([sg*c[r] for c in cols]+[abs(v[r])])
    return lp_feasible(rows,6)[0]
def main(m,ns,tl):
    m0,M,c,Z,B,_=pickle.load(open(f'tri_{m}_1_0.pkl','rb'));ray=fixed_rays(m,M)
    T=[(('A',a-b),('B',a),('C',b)) for a,b in Z];rng=random.Random(5);t0=time.time()
    def small(t):
        j0=min(Z[i][0] for i in t);k0=min(Z[i][1] for i in t)
        return sorted((Z[i][0]-j0,Z[i][1]-k0) for i in t)==[(0,0),(0,2),(3,3)]
    sm={t for t in B if small(t)};bs=set(B)
    allc=[];smc=[]
    samp=list(B);rng.shuffle(samp);samp=(sorted(sm)[:ns//3]+samp)[:ns]
    for t in samp:
        vs=[]
        for o in ((0,1,2),(1,0,2)):
            for _ in range(3):
                r=cone_vec([T[t[k]] for k in o],ray,rng)
                if r: vs.append(r)
            if vs: break
        v=[0]*4
        for w,D in vs:
            P=1
            for _,D2 in vs:
                if D2 is not D: P*=D2
            v=[a+b*P for a,b in zip(v,w)]
        n=len(Z);bf=[[i!=j and before(T[i],T[j],v,ray) for j in range(n)] for i in range(n)]
        seen=[u for u in B if (bf[u[0]][u[1]] and bf[u[1]][u[2]] and bf[u[2]][u[0]]) or (bf[u[1]][u[0]] and bf[u[2]][u[1]] and bf[u[0]][u[2]])]
        assert tuple(t) in seen
        allc.append(len(seen));smc.append(sum(u in sm for u in seen))
        if time.time()-t0>tl: break
    print('m',m,'viewpoints',len(allc),'| all circles',len(B),'best',max(allc),'mean %.1f'%(sum(allc)/len(allc)),'| small form',len(sm),'best',max(smc),'mean %.2f'%(sum(smc)/len(smc)),'%.0fs'%(time.time()-t0),flush=True)
main(int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]))
