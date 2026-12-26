# second exact check of a certificate file, written apart from exact.py: tests the given points directly
import json,sys
from fractions import Fraction as F
for fn in sys.argv[1:]:
    c=json.load(open(fn));p,q,X=[[[F(u) for u in r] for r in c[k]] for k in ('p','q','hubs (s,t,h)')]
    ok=all(x[0]>0 and x[1]>0 for x in X);S=set();n=0
    for (i,j,x),v in zip(c['family'],c['points']):
        v=[F(u) for u in v]+[F(1)];n+=1
        a=[sum(y*z for y,z in zip(r,v)) for r in p];b=[sum(y*z for y,z in zip(r,v)) for r in q]
        ok&=a.count(min(a))==1 and a[i]==min(a) and b.count(min(b))==1 and b[j]==min(b)
        w=[s*min(a)+t*min(b)-h for s,t,h in X];ok&=w[x]==0 and all(u<0 for y,u in enumerate(w) if y!=x)
        for k in ((0,i,j),(1,i,x),(2,j,x)): ok&=k not in S;S.add(k)
    print(fn,len(p),len(q),len(X),'members',n,'OK' if ok else 'BAD')
