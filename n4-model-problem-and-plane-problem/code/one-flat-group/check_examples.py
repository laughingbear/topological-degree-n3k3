"""Separate checker: plain fractions only (z3 is used in one place, marked, for 'there is NO d12+d23=d13' = an infeasible LINEAR system)."""
import json, itertools, sys
from fractions import Fraction as Fr
dot=lambda a,b:sum((x*y for x,y in zip(a,b)),Fr(0))
fr=lambda v:[Fr(x) for x in v]
def rank(M):
    M=[r[:] for r in M]; rk=0
    for c in range(len(M[0])):
        p=next((i for i in range(rk,len(M)) if M[i][c]!=0),None)
        if p is None: continue
        M[rk],M[p]=M[p],M[rk]
        for i in range(len(M)):
            if i!=rk and M[i][c]!=0:
                f=M[i][c]/M[rk][c]; M[i]=[a-f*b for a,b in zip(M[i],M[rk])]
        rk+=1
    return rk
det=lambda a,b:a[0]*b[1]-a[1]*b[0]
def solve2(a,b,c):  # c=l a+m b in the plane
    D=det(a,b); return det(c,b)/D,det(a,c)/D
def sep(d,i,j,E,hub,C):
    A=set(E['tri'][i]); B=set(E['tri'][j])
    assert dot(d,hub[i])<0<dot(d,hub[j])
    for c in A|B:
        v=dot(d,C[c]); assert v==0 if c in A&B else (v<0 if c in A else v>0),(i,j,c)
for E in json.load(open('examples.json')):
    hub={h:fr(v) for h,v in E['hubs'].items()}; C={c:fr(v) for c,v in E['corners'].items()}; o=E['order']
    q=[C[c][:2] for c in ("p","p'","q'","q")]
    s=[det(q[i],q[j]) for i in range(4) for j in range(i+1,4)]; assert all(x>0 for x in s) or all(x<0 for x in s)
    ts=[hub[h][3 if E['dim']==4 or 'plane' in E['tag'] else 4] for h in o]  # fourth coordinate; hubs on a line of R^5: fifth
    assert all(hub[h][m]==0 for h in o for m in range(2))
    print('==',E['tag'],'| hub times',dict(zip(o,map(str,ts)))); assert ts==sorted(ts) and len(set(ts))==5
    for c in C: print('   ',c,'= (',', '.join(map(str,C[c])),')')
    if E['kind']=='pairs':
        D={k:fr(v) for k,v in E['d'].items()}
        for i,j in itertools.combinations(o,2):
            if [i,j] in E['dropped']: continue
            sep(D[i+j],i,j,E,hub,C)
        print('    crossing-free pairs verified:',len(D),' dropped:',E['dropped'])
        if E['circlefree']:
            assert [a+b for a,b in zip(D['Oe'],D['ea'])]==D['Oa']; print('    d(O,e)+d(e,a)=d(O,a): O,e,a form NO circle, verified')
        else:
            import z3  # linear system, corners are numbers now
            S=z3.Solver(); q_=lambda x:z3.Q(x.numerator,x.denominator); V={}
            for k in ('Oe','ea','Oa'):
                V[k]=v=[z3.Real(k+str(m)) for m in range(4)]; i,j=k; A,B=set(E['tri'][i]),set(E['tri'][j])
                g=lambda c:z3.Sum([a*q_(b) for a,b in zip(v,c)]); S.add(g(hub[i])<0,g(hub[j])>0)
                for c in A|B: S.add(g(C[c])==0 if c in A&B else (g(C[c])<0 if c in A else g(C[c])>0))
            assert S.check()==z3.sat; S.add(*[V['Oe'][m]+V['ea'][m]==V['Oa'][m] for m in range(4)]); print('    O,e,a form a circle: linear system',S.check(),'(z3)')
    else:
        Y={h:fr(v) for h,v in E['y'].items()}; H={k:Fr(v) for k,v in E['heights'].items()}; pts={**hub,**C}
        for h in o:
            for c,v in pts.items():
                g=H[c]-dot(Y[h],v); assert (g==0) if (c==h or c in E['tri'][h]) else g>0
        for h in o: print('    hub',h,'= (',', '.join(map(str,hub[h])),') height',H[h],' y =',*Y[h])
        print('    heights of corners',{c:str(H[c]) for c in C}); print('    common heights verified: 5 triangles are faces; so 0 crossings, 0 circles; dimension spanned',rank(list(pts.values())))
        for i,j in itertools.combinations(o,2): sep([b-a for a,b in zip(Y[i],Y[j])],i,j,E,hub,C)
        print('    all 10 pairs separated by y_j-y_i (sums add up by themselves)')
        k=5-(3 if 'plane' in E['tag'] else 2); print('    rank of the directions of p,p\',q\' :',rank([C[c][:k] for c in ("p","p'","q'")]),' of p\',q\',q :',rank([C[c][:k] for c in ("p'","q'","q")]))
        # quantities of the proof with alpha..rho taken from the first two coordinates
        al,be=solve2(C['p'],C["q'"],C["p'"]); si,rho=solve2(C["p'"],C['q'],C["q'"])
        com=lambda *t:[sum(f*v[m] for f,v in t) for m in range(5)]
        NF=com((-si,C["p'"]),(-rho,C['q']),(1,C["q'"])); NG=com((-al,C['p']),(-be,C["q'"]),(1,C["p'"]))
        dd=lambda i,j:[b-a for a,b in zip(Y[i],Y[j])]
        for nm,N,L in (('xF',NF,[('A','O'),('O','e')]),('xG',NG,[('a','B'),('e','a')]),('xH=xG+be*xF',com((1,NG),(be,NF)),[('O','e'),('e','a')])):
            print('    ',nm,{i+j:str(dot(dd(i,j),N)) for i,j in L})
print('ALL CHECKS PASSED')
