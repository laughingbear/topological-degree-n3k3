from my import *
for f in ('eq_n4_s106','free_n4_s31'):
    d=json.load(open(f'material/res/{f}.json'));V=vecs(d['P'],d['W'],d['T'],d['Q']);F=[tuple(m) for m in d['family']]
    print(f,d,'\n disjoint',disjoint(F),'size',len(F),'recorded',d['size'],d['exact_ok'])
    A,B,X=V
    for m in F:
        if member(V,*m) is None:
            a,x,j=m; print(' fails',m)
            # Farkas certificate: find 1-2 constraints c1,c2 (2D) with no common open half plane
            p=A[a][2:];q=B[j][2:];t=X[x][1];w=X[x][2:];dd=tuple(w[k]-t*q[k]-p[k] for k in range(3))
            u=[z for z in (cr(dd,e) for e in ((1,0,0),(0,1,0),(0,0,1))) if any(z)][:2]
            Y=[(-dot(p,h),-dot(q,h),*h) for h in u]
            O=[(n,i,v) for n,g,s in (('a',A,a),('b',B,j),('x',X,x)) for i,v in enumerate(g) if i!=s]
            C=[(n,i,dot(v,Y[0]),dot(v,Y[1])) for n,i,v in O]
            for T in combinations(C,3):
                D=lambda s,r:s[2]*r[3]-s[3]*r[2]
                l=(D(T[1],T[2]),D(T[2],T[0]),D(T[0],T[1]))
                if all(z>=0 for z in l) and any(l) or all(z<=0 for z in l) and any(l):
                    print('  Farkas',[c[:2] for c in T],l, 'zero comb',[sum(li*c[k] for li,c in zip(l,T)) for k in (2,3)]);break
    al=[(a,x,j) for a in range(4) for x in range(4) for j in range(4) if member(V,a,x,j)]
    best=0
    def rec(i,f):
        global best
        best=max(best,len(f))
        if i==len(al) or len(f)+len(al)-i<=best: return
        m=al[i]
        if all(sum(p==q for p,q in zip(m,g))<2 for g in f): rec(i+1,f+[m])
        rec(i+1,f)
    rec(0,[]);print(' true faces',len(al),'best exact family',best)
