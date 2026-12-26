# homogeneous table of Z_2^m: points a_w,b_u,c_v; members a_(u+v) b_u c_v; windows with step e_i equal. args: m, options nohom nocircle all(step d1+d2 too) 
import itertools as I,sys,time,random,json
from pysat.solvers import Solver
m=int(sys.argv[1]);opt=sys.argv[2:]
src=open('../grid2/coord/v3.py').read()
D=list(I.product((0,1),repeat=m));add=lambda u,v:tuple((x+y)%2 for x,y in zip(u,v))
pts=[('b',u) for u in D]+[('c',v) for v in D]+[('a',w) for w in D];ix={p:i for i,p in enumerate(pts)};n=len(pts)
M=[(ix['a',add(u,v)],ix['b',u],ix['c',v]) for u in D for v in D]
a=src.index('def srt(t)');b=src.index("HOM='nohom'");exec(src[a:b])
a=src.index('def glue(t,u)');b=src.index('def win(base');exec(src[a:b])
steps=[tuple(int(i==k) for i in range(m)) for k in range(m)]
if 'all' in opt:steps+= [s for s in D if sum(s)>1]
W=[]
for st in steps:
    L=[i for i in range(m) if st[i]]
    for u in D:
        for v in D:
            if sum(st)==1 and (u[L[0]] or v[L[0]]):continue
            if sum(st)>1 and (any(u[i] for i in L) or any(v[i] for i in L)):continue   # word has the same L in these places, base 0 there
            W.append([ix['a',add(u,v)],ix['a',add(add(u,v),st)],ix['b',u],ix['b',add(u,st)],ix['c',v],ix['c',add(v,st)]])
print('points',n,'members',len(M),'windows',len(W))
if 'nohom' not in opt:
    for w in W[1:]:
        for f in I.combinations(range(6),4):glue([W[0][i] for i in f],[w[i] for i in f])
a=src.index('roots=sorted');b=src.index("json.dump([[list(map(list,sh))");s=src[a:b].replace("'nocircle' not in sys.argv","'nocircle' not in opt").replace("open('model.json','w')","open('z2model%d.json'%m,'w')")
exec(s)
json.dump([[list(map(list,sh)),[[list(f),b] for f,b in r]] for sh,r in rules],open('z2rules%d.json'%m,'w'))
