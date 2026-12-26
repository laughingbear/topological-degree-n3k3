import sys,time,pickle,random
from homog import *
from lift import *
def shape(tr):
    s=[set(t) for t in tr]
    com=s[0]&s[1]&s[2]
    if com: return 'star'
    e=[(i,j) for i,j in ((0,1),(0,2),(1,2)) if s[i]&s[j]]
    return ('disj','one','path','closed')[len(e)]
def images(tr):
    """ordered role lists of the union points, all symmetries of the sharing pattern; first element = canonical"""
    out=[]
    for p in I.permutations(tr):
        a,b,c=[set(x) for x in p];k=shape(tr)
        if k=='path' and (b&c): continue
        if k=='one' and not(a&b): continue
        if k=='path':
            x=a&b;y=a&c;parts=[x,y,a-x-y,b-x,c-y]
        elif k=='star':
            x=a&b;parts=[x,a-x,b-x,c-x]
        elif k=='closed':
            x=a&b;y=a&c;z=b&c;parts=[x,y,z,a-x-y,b-x-z,c-y-z]
        elif k=='one':
            x=a&b;parts=[x,a-x,b-x,c]
        else: parts=[a,b,c]
        for q in I.product(*[list(I.permutations(sorted(P))) for P in parts]): out.append(tuple(v for w in q for v in w))
    return out
PAT={}   # shape -> (n, triangles in role positions)
def pattern(k,tr,im0):
    if k not in PAT:
        PAT[k]=(len(im0),[tuple(sorted(im0.index(p) for p in t)) for t in tr])
    return PAT[k]
class Lifter:
    def __init__(S,n,loc):
        pts=[('p',(i,)) for i in range(n)]+[('z',(0,))];S.n=n
        H=Homog(pts,1,(),(),5,False);H.GP()
        for t in loc: H.face(t)
        S.V=[None]+[z3.Bool(f'x{i}') for i in range(1,len(H.names))]
        S.s=z3.SolverFor("QF_FD");S.L=lambda l:S.V[l] if l>0 else z3.Not(S.V[-l])
        for c in H.clauses:S.s.add(z3.Or([S.L(l) for l in c]))
        S.lit={f:S.L(H.chi(f+(n,))) for f in I.combinations(range(n),4)}
    def core(S,signs):
        """signs: dict role 4-tuple -> bool. None if liftable, else minimal list of (f,sign)"""
        def ck(D):
            As=[];nm={}
            for f,b in D:
                a=S.lit[f] if b else z3.Not(S.lit[f]);As.append(a);nm[str(z3.simplify(a))]=(f,b)
            r=S.s.check(*As)
            if r==z3.sat: return None
            assert r==z3.unsat
            return [nm[str(z3.simplify(x))] for x in S.s.unsat_core()]
        D=list(signs.items());random.shuffle(D);D=ck(D)
        if D is None: return None
        i=0
        while i<len(D):
            E=ck(D[:i]+D[i+1:])
            if E is None: i+=1
            else:
                es=set(E);D=[d for d in D[:i]]+[d for d in D[i+1:]];D=[d for d in D if d in es] ; i=min(i,len(D)); i=0 if False else i
                i=sum(1 for d in D if d in done) if False else i
        return D
def run(pts,mem,r,xs,ys,hom,shapes,budget,verbose=True,save=None,lib=None):
    T0=time.time();H=Homog(pts,r,xs,ys,4,hom)
    for T,U in I.combinations(mem,2): H.free(T,U)
    H.GP();H.dimacs('/tmp/ce.cnf');nv=len(H.names)-1
    print('pts',len(pts),'mem',len(mem),'vars',nv,'cl',len(H.clauses),'%.0fs'%(time.time()-T0),flush=True)
    s=z3.SolverFor("QF_FD");s.from_file('/tmp/ce.cnf')
    trs={k:[] for k in shapes}
    for tr in I.combinations(mem,3):
        k=shape(tr)
        if k in trs: trs[k].append(tr)
    ims={k:[(tr,images(tr)) for tr in trs[k]] for k in shapes}
    for k in shapes: print(k,len(trs[k]),len(ims[k][0][1]) if ims[k] else 0)
    lifters={};lib=lib if lib is not None else {k:set() for k in shapes};seen=set();ncl=0
    D=None
    def inst(k,cl):
        out=set()
        for tr,im in ims.get(k,[]):
            for m in im:
                for sg in (1,-1):
                    c=[]
                    for f,b in cl:
                        l=H.chi(tuple(m[i] for i in f)); c.append(-sg*l if b else sg*l)
                    cs=set(c)
                    if any(-x in cs for x in cs): continue
                    out.add(tuple(sorted(cs)))
        return out
    s.check();m=s.model();D={int(d.name().split('!')[-1]):d for d in m.decls()}
    def addc(cs):
        nonlocal ncl
        for c in cs:
            if c in seen: continue
            seen.add(c);ncl+=1
            s.add(z3.Or([D[abs(l)]() if l>0 else z3.Not(D[abs(l)]()) for l in c]))
    for k in lib:
        for cl in lib[k]: addc(inst(k,cl))
    it=0
    while time.time()-T0<budget:
        t1=time.time();res=s.check();it+=1
        if res!=z3.sat: print('RESULT',res,'it',it,'%.0fs'%(time.time()-T0));return str(res),H,lib,None,seen
        m=s.model();val={i:z3.is_true(m[d]) for i,d in D.items()}
        new=0;tested=0;t2=time.time()
        for k in shapes:
            if new>=3: break
            L=list(ims[k]);random.shuffle(L);seenpat=set()
            for tr,im in L:
                n,loc=pattern(k,tr,im[0])
                if k not in lifters: lifters[k]=Lifter(n,loc)
                sg={f:(lambda l:val[abs(l)]==(l>0))(H.chi(tuple(im[0][i] for i in f))) for f in I.combinations(range(n),4)}
                key=tuple(sg.values())
                if key in seenpat: continue
                seenpat.add(key);tested+=1
                c=lifters[k].core(sg)
                if c is not None:
                    c=tuple(sorted(c));lib[k].add(c);addc(inst(k,c));new+=1
                    if new>=3: break
        if verbose: print(it,'solve %.1fs'%(t2-t1),'tested',tested,'new',new,'lib',{k:len(v) for k,v in lib.items()},'cl',ncl,'lens',sorted({len(c) for v in lib.values() for c in v}),'%.0fs'%(time.time()-T0),flush=True)
        if save: pickle.dump(lib,open(save,'wb'))
        if new==0: print('RESULT sat: no sign-forced circle in shapes',shapes);return 'sat',H,lib,val,seen
    return 'time',H,lib,None,seen
if __name__=='__main__':
    r,t=int(sys.argv[1]),int(sys.argv[2])
    pts,mem=grid(r,range(t),range(t))
    try: lib=pickle.load(open('lib.pkl','rb'))
    except Exception: lib=None
    sh=sys.argv[4].split(',')
    if lib is not None:
        for k in sh: lib.setdefault(k,set())
    res=run(pts,mem,r,range(t),range(t),sys.argv[5]=='1',sh,float(sys.argv[3]),save='lib.pkl',lib=lib)
    pickle.dump((res[0],res[3]),open('last.pkl','wb'))
