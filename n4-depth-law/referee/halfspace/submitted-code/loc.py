# Where is the minimum-coverage cell on a hyperplane (v,a,b)?  Records all minimising cells: sign pattern of d in the basis (C_v,C_a,C_b),
# types of covering facets (#U,#L,#H vertices), per-vertex counts.
import itertools, sys, json, math, collections, numpy as np
def facets(V): return [(i,(i+1)%V,j,(j+1)%V) for i in range(V) for j in range(i+2,V) if (j+1)%V!=i]
def cyc(V): return [[(-1)**i*c for c in (math.cos(math.pi*i/V),math.sin(math.pi*i/V),math.cos(3*math.pi*i/V),math.sin(3*math.pi*i/V))] for i in range(V)]
def analyse(C, hyps=None, nprobe=12, eps=(1e-3,1e-5)):
    C=np.array(C,float); C=C/np.linalg.norm(C,axis=1)[:,None]; V=len(C); b=(V-3)//2; F=facets(V)
    Minv=np.array([np.linalg.inv(C[list(G)].T) for G in F]); S=np.array([np.sign(np.linalg.det(C[list(G)].T)) for G in F])
    normals=[]
    for G in F:
        for T in itertools.combinations(G,3):
            _,_,vt=np.linalg.svd(C[list(T)]); normals.append(vt[-1])
    normals=np.array(normals); out=[]
    for v,a,bb in (hyps or itertools.combinations(range(V),3)):
        _,_,vt=np.linalg.svd(C[[v,a,bb]]); l=vt[-1]; vals=C@l
        U=[i for i in range(V) if i not in (v,a,bb) and vals[i]>0]; L=[i for i in range(V) if i not in (v,a,bb) and vals[i]<0]
        if len(U)>len(L): U,L=L,U; l=-l
        h=len(U)
        if h<2: continue
        _,_,vt2=np.linalg.svd(l.reshape(1,4)); B=vt2[1:]
        c=normals@B.T; nr=np.linalg.norm(c,axis=1); c=c[nr>1e-9]/nr[nr>1e-9][:,None]
        key=np.round(c*np.sign(c[:,[0]]+1e-12),7); _,idx=np.unique(key,axis=0,return_index=True); c=c[idx]
        ii,jj=np.triu_indices(len(c),1); X=np.cross(c[ii],c[jj]); n=np.linalg.norm(X,axis=1); ok=n>1e-9; X=X[ok]/n[ok][:,None]
        X=np.concatenate([X,-X]); t1=np.cross(X,np.array([0.3,0.5,0.81])); t1/=np.linalg.norm(t1,axis=1)[:,None]; t2=np.cross(X,t1)
        pts=[X+e*(np.cos(th)*t1+np.sin(th)*t2) for e in eps for th in 2*np.pi*(np.arange(nprobe)+0.37)/nprobe]
        D=np.concatenate(pts)@B; D=D/np.linalg.norm(D,axis=1)[:,None]; Dn=D+1e-9*C[U[0]]
        cov=[]; 
        for s in range(0,len(D),20000):
            lam=np.einsum('fij,nj->nfi',Minv,Dn[s:s+20000]); cov.append((lam>0).all(2))
        ins=np.concatenate(cov); cnt=ins.sum(1); m=cnt.min(); sel=np.where(cnt==m)[0]
        # distinct minimising cells = distinct covering sets
        cells={}
        for k in sel: cells.setdefault(ins[k].tobytes(),k)
        base=np.linalg.pinv(C[[v,a,bb]].T)
        recs=[]
        for kb,k in cells.items():
            co=base@D[k]; sg=''.join('+' if x>0 else '-' for x in co)
            cover=[F[f] for f in np.where(ins[k])[0]]; signs=[int(S[f]) for f in np.where(ins[k])[0]]
            typ=collections.Counter()
            for G in cover: typ[(sum(x in U for x in G),sum(x in L for x in G),sum(x in (v,a,bb) for x in G))]+=1
            perU={x:sum(x in G for G in cover) for x in U}
            onH={x:sum(x in G for G in cover) for x in (v,a,bb)}
            recs.append(dict(sg=sg,cover=cover,signs=signs,typ=dict(typ),perU=perU,onH=onH))
        out.append(dict(hyp=(v,a,bb),U=U,h=h,f=h*(2*b+1-h)//2,mincov=int(m),ncells=len(cells),recs=recs))
    return out
if __name__=="__main__":
    maps=json.load(open('maps.json')); maps['cyc9']=cyc(9); maps['cyc11']=cyc(11)
    name=sys.argv[1]; res=analyse(maps[name])
    import pickle; pickle.dump(res,open(f'loc_{name}.pkl','wb'))
    sg=collections.Counter(); typ=collections.Counter(); nc=collections.Counter(); allpos=0; tot=0; onH=collections.Counter()
    for r in res:
        nc[r['ncells']]+=1
        for q in r['recs']:
            tot+=1; sg[q['sg']]+=1; allpos+= all(s>0 for s in q['signs']) or all(s<0 for s in q['signs'])
            typ[tuple(sorted(q['typ'].items()))]+=1; onH[tuple(sorted(q['onH'].values()))]+=1
    print(name,'hyperplanes',len(res),'mincov-f histogram',dict(collections.Counter(r['mincov']-r['f'] for r in res)))
    print(' number of minimising cells per hyperplane:',dict(sorted(nc.items())))
    print(' sign pattern of d in basis (v,a,b) over minimising cells:',dict(sg),'| all covering facets same sign:',allpos,'of',tot)
    print(' covering facets containing each of v,a,b (sorted triple) :',dict(onH.most_common(8)))
    print(' type profiles {(#U,#L,#H):count} most common:'); 
    for t,c in typ.most_common(6): print('   ',c,dict(t))
