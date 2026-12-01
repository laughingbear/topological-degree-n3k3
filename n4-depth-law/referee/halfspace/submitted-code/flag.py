# coverage at "flag directions" d = s1*C_x + e*s2*C_y + e^2*s3*C_z (+ nudge to U), (x,y,z) a permutation of (v,a,b): compare with true min coverage
import itertools, sys, json, math, pickle, collections, numpy as np
from loc import facets, cyc
maps=json.load(open('maps.json')); maps['cyc9']=cyc(9); maps['cyc11']=cyc(11)
for name in sys.argv[1].split(','):
    C=np.array(maps[name],float); C=C/np.linalg.norm(C,axis=1)[:,None]; V=len(C); b=(V-3)//2; F=facets(V)
    Minv=np.array([np.linalg.inv(C[list(G)].T) for G in F]); S=np.array([np.sign(np.linalg.det(C[list(G)].T)) for G in F])
    try: true={tuple(r['hyp']):r['mincov'] for r in pickle.load(open(f'loc_{name}.pkl','rb'))}
    except: true={}
    hist=collections.Counter(); best=collections.Counter(); vsf=collections.Counter(); e=1e-3
    for hyp in itertools.combinations(range(V),3):
        _,_,vt=np.linalg.svd(C[list(hyp)]); l=vt[-1]; vals=C@l
        U=[i for i in range(V) if i not in hyp and vals[i]>0]; L=[i for i in range(V) if i not in hyp and vals[i]<0]
        if len(U)>len(L): U,L=L,U
        h=len(U)
        if h<2: continue
        res={}
        for perm in itertools.permutations(hyp):
            for sg in itertools.product([1,-1],repeat=3):
                d=sg[0]*C[perm[0]]+e*sg[1]*C[perm[1]]+e*e*sg[2]*C[perm[2]]+1e-9*C[U[0]]
                ins=(np.einsum('fij,j->fi',Minv,d)>0).all(1); res[(perm,sg)]=(int(ins.sum()),int((S*ins).sum()))
        m=min(v[0] for v in res.values()); f=h*(2*b+1-h)//2
        vsf[m-f]+=1
        if hyp in true: hist[m-true[hyp]]+=1
        for k,v in res.items():
            if v[0]==m: best[k[1]]+=1
    print(name,'V',V,'| flag-min minus f_b(h):',dict(sorted(vsf.items())),'| flag-min minus true min:',dict(sorted(hist.items())),'| sign patterns achieving flag-min:',dict(best.most_common()),flush=True)
