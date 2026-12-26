import sys,time
from lib import *
def naming(tri):
    """map b->row, c->column with a constant on j-k and different for different j-k; first the listed order, then search"""
    A,B,C=[sorted({t[i] for t in tri}) for i in range(3)]
    assert not (set(A)&set(B) or set(A)&set(C) or set(B)&set(C))
    def ok(row,col):
        d={};e={}
        for a,b,c in tri:
            if b in row and c in col:
                k=row[b]-col[c]
                if d.setdefault(a,k)!=k or e.setdefault(k,a)!=a: return False
        return True
    for x in (B,B[::-1]):
        row={b:i for i,b in enumerate(x)};col={c:i for i,c in enumerate(C)}
        if ok(row,col): return row,col
    def rec(row,col):
        if len(row)<len(B):
            for b in B:
                if b not in row:
                    r=dict(row);r[b]=len(row)
                    x=rec(r,col)
                    if x: return x
        elif len(col)<len(C):
            for c in C:
                if c not in col:
                    k=dict(col);k[c]=len(col)
                    if ok(row,k):
                        x=rec(row,k)
                        if x: return x
        else: return row,col
    return rec({},{})
def main(f):
    t0=time.time(); g=json.load(open(f)); X=g['corners']; T=[tuple(t) for t in g['triangles']]; name=f.split('/')[-1][:-5]
    m,n=map(int,name.split('-')[0].split('x')); out={'grid':name,'corners':len(X),'triangles':len(T)}
    bad=[]
    ints=all(type(x) is int for c in X for x in c) and all(len(c)==4 for c in X)
    if not ints: bad.append('not whole-number 4-vectors')
    if len(X)!=2*(m+n)-1: bad.append('corner count')
    if {i for t in T for i in t}!=set(range(len(X))): bad.append('unused/unknown corner')
    if any(not any(c) for c in X): bad.append('zero vector')
    out['parallel_pairs']=[p for p in itertools.combinations(range(len(X)),2) if rank([X[i] for i in p])<2]
    if out['parallel_pairs']: bad.append('parallel corners')
    if len({frozenset(t) for t in T})!=len(T) or any(len(set(t))<3 for t in T): bad.append('repeated triangle')
    dep=[t for t in T if rank([X[i] for i in t])<3]
    if dep: bad.append(('dependent',dep))
    nm=naming(T)
    if not nm: bad.append('pattern'); 
    else:
        row,col=nm; cells={(row[b],col[c]) for a,b,c in T}
        if len(row)!=m or len(col)!=n or len({t[0] for t in T})!=m+n-1: bad.append('m,n')
        out['missing']=sorted({(j,k) for j in range(m) for k in range(n)}-cells)
        out['naming']='listed order' if list(row.values())==list(range(m)) and list(col.values())==list(range(n)) else 'other'
    zero=[q for q in itertools.combinations(range(len(X)),4) if det([X[i] for i in q])==0]
    out['zero_dets']=[len(zero),zero[:10]]
    out['shared_edges']=[(t,u) for t,u in itertools.combinations(T,2) if len(set(t)&set(u))>1]
    h=halfspace(X); out['halfspace']='yes' if h[0]=='D' else 'no'
    out['halfspace_cert']=[str(x) for x in h[1]]
    st={'lp':0,'simplex':0,'minmargin':9}; cross=[];np_=0
    for t,u in itertools.combinations(T,2):
        s=pair_system(X,t,u); r=decide(*s,st); r2=exact_simplex(*s[:2]); np_+=1
        assert r[0]==r2[0]
        if r[0]=='P': cross.append((t,u,[str(x) for x in r2[1]]))
    out['pairs']=np_; out['crossings']=cross; out['pair_stat']=st
    st={'lp':0,'simplex':0,'minmargin':9}; circ=[];nt=0
    for q in itertools.combinations(T,3):
        r=decide(*triple_system(X,q),st); nt+=1
        if r[0]=='P': circ.append((q,[str(x) for x in r[1]]))
    out['triples']=nt; out['circles']=circ[:20]; out['ncircles']=len(circ); out['triple_stat']=st
    rnd=random.Random(1); smp=0
    for _ in range(100):
        q=rnd.sample(T,3); a=exact_simplex(*triple_system(X,q)[:2])[0]
        b=exact_simplex(*triple_system(X,q[::-1])[:2])[0]
        assert a==b==('P' if any(set(c[0])==set(q) for c in circ) else 'D'); smp+=1
    out['simplex_recheck_triples_both_orders']=smp
    assert np_==len(T)*(len(T)-1)//2 and nt==len(T)*(len(T)-1)*(len(T)-2)//6
    if out['shared_edges']: bad.append('shared edges')
    if cross: bad.append('crossings')
    if circ: bad.append('circles')
    out['bad']=bad; out['verdict']='FAIL' if bad else 'PASS'; out['sec']=round(time.time()-t0)
    json.dump(out,open('out_%s.json'%name,'w'),indent=1)
    print({k:v for k,v in out.items() if k not in('halfspace_cert',)} if not bad else (name,bad,len(cross),len(circ)),flush=True)
if __name__=='__main__':
    for f in sys.argv[1:]: main(f)
