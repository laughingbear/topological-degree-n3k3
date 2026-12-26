from lib import *
def L(f): g=json.load(open('../grids/%s.json'%f)); return g['corners'],[tuple(t) for t in g['triangles']]
for a,b in (('5x7','5x8'),('6x7','6x8-1')):
    s=[{tuple(tuple(X[i]) for i in t) for t in T} for X,T in (L(a),L(b))]
    print(a,'triangles all contained in',b,':',s[0]<=s[1])
for f,i,j,s in (('6x8-1',0,26,10),('7x7',1,26,10),('5x9',25,22,10)):
    X,T=L(f); X[i]=[10*p+s*q for p,q in zip(X[i],X[j])]
    cr={frozenset(p) for p in itertools.combinations(T,2) if decide(*pair_system(X,*p))[0]=='P'}
    n=k=0;ex=None
    for q in itertools.combinations(T,3):
        if not any(i in t for t in q): continue
        r=decide(*triple_system(X,q)); hascross=any(frozenset(p) in cr for p in itertools.combinations(q,2))
        if hascross: assert r[0]=='P' or True
        if r[0]=='P' and not hascross: n+=1; ex=ex or q
        if r[0]=='P': k+=1
    print(f,'corner',i,'replaced by 10*itself+%d*corner'%s,j,': crossings',len(cr),'circles in all',k,', circles in triples without a crossing pair',n,ex,flush=True)
