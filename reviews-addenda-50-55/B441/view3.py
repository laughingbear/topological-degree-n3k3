import pickle,time
from viewlib import *
from collections import Counter
for m in(8,12,16):
    m0,M,c,Z,B,_=pickle.load(open(f'tri_{m}_1_0.pkl','rb'));ray=fixed_rays(m,M);q=4*(M+m)
    print('m',m,'circles by number of A-corners',Counter(len({Z[i][0]-Z[i][1] for i in t}) for t in B),flush=True)
    T=[(('A',a-b),('B',a),('C',b)) for a,b in Z];n=len(Z)
    for nm,v in(('(0,1,-q^3,-q^(m+1))',(0,1,-q**3,-q**(m+1))),('(0,-1,-q^(m+2),q)',(0,-1,-q**(m+2),q))):
        t0=time.time();bf=[[i!=j and before(T[i],T[j],v,ray) for j in range(n)] for i in range(n)]
        S=[u for u in B if (bf[u[0]][u[1]] and bf[u[1]][u[2]] and bf[u[2]][u[0]]) or (bf[u[1]][u[0]] and bf[u[2]][u[1]] and bf[u[0]][u[2]])]
        print('  v',nm,'sees',len(S),'of',len(B),'%.0f%%'%(100*len(S)/len(B)),'example',[Z[i] for i in S[0]] if S else None,'%.0fs'%(time.time()-t0),flush=True)
