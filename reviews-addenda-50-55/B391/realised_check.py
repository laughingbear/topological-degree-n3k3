# B391: own exact check (fractions) of the earlier "REALISED" files: which time orders of the six members of list 1 occur.
import json, sys, itertools
from fractions import Fraction as F
MEM=[(1,6,7),(2,5,7),(0,6,8),(1,4,9),(2,3,9),(0,4,10)]   # p q r y1 y2 y3 y4 z1 z2 z3 z4 = 0..10
def orient(a,b,c): return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
def det3(u,v,w): return u[0]*(v[1]*w[2]-v[2]*w[1])-u[1]*(v[0]*w[2]-v[2]*w[0])+u[2]*(v[0]*w[1]-v[1]*w[0])
good={}; nbad=0
for fn in sys.argv[1:]:
    for key,x in json.load(open(fn)).items():
        if not x.get('found'): continue
        P=[(F(a),F(b)) for a,b in x['P']]; s=[F(v) for v in x['s']]; d=[F(v) for v in x['d']]; T=[F(v) for v in x['times']]
        if not(len(P)==11 and len(T)==6): nbad+=1; continue
        sg=set((orient(P[i],P[j],P[k])>0)-(orient(P[i],P[j],P[k])<0) for i,j,k in itertools.combinations(range(11),3))
        ok=len(sg)==1 and 0 not in sg and len(set(T))==6
        sign=next(iter(sg))
        for (a,b,c),t in zip(MEM,T):
            h=[s[i]+t*d[i] for i in range(11)]
            L=lambda i:(P[i][0],P[i][1],h[i])
            for k in range(11):
                if k in (a,b,c): continue
                A,B,C,K=L(a),L(b),L(c),L(k)
                v=det3([B[i]-A[i] for i in range(3)],[C[i]-A[i] for i in range(3)],[K[i]-A[i] for i in range(3)])*sign
                if not v>0: ok=False
        if not ok: nbad+=1; continue
        o=''.join(str(i+1) for i in sorted(range(6),key=lambda i:T[i]))   # members in order of time
        good[o]=key
print('files',len(sys.argv)-1,'entries passing my exact check:',len(good),' failing:',nbad)
print('distinct time orders realised (members in order of time):',len(good))
print('123456 realised:', '123456' in good, ' 654321 realised:','654321' in good)
for o in ['213456','123546','654312','645321']: print(o,'realised in these files:',o in good, '(reversal %s: %s)'%(o[::-1],o[::-1] in good))
json.dump(sorted(good),open('realised_orders.json','w'))
