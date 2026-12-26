# B447, written from grid-theorem.tex only (table parsed from the file)
import re,itertools as I,sys,time
from pysat.solvers import Cadical153,Glucose4
tex=open('grid-theorem.tex').read()
RULES={}
for n,a,b in re.findall(r'^([PQ]\d) & \$(.*?)\$ & \$(.*?)\$\\\\',tex,re.M):
    f=lambda s:[tuple(map(int,x)) for x in re.findall(r'\d{4}',s)]
    RULES[n]=(f(a),f(b))
assert len(RULES)==11
SH={'P':((1,2,3),(1,4,5),(2,6,7)),'Q':((1,2,3),(1,4,5),(6,7,8))}
def srt(q):
    s=1
    for i in range(len(q)):
        for j in range(i+1,len(q)):
            if q[i]>q[j]: s=-s
    return tuple(sorted(q)),s
def threeterm(n,k,lit):
    for e in I.combinations(range(n),k-2):
        for r,s,t,u in I.combinations([x for x in range(n) if x not in e],4):
            A,B,C,D,E_,F_=(lit(e+(r,s)),lit(e+(t,u)),lit(e+(r,t)),lit(e+(s,u)),lit(e+(r,u)),lit(e+(s,t)))
            # A B , -C D , E F not all one sign
            for w in (1,-1):
                for x,y,z in I.product((1,-1),repeat=3):
                    yield (-A*x,-B*x*w,-C*y,D*y*w,-E_*z,-F_*z*w)
def small():
    print('rank 5 problems')
    for name,(pl,mi) in RULES.items():
        n=7 if name[0]=='P' else 8            # corners 1..n, e = 0
        var={s:i+1 for i,s in enumerate(I.combinations(range(n+1),5))}
        def lit(q):
            s,g=srt(q);return g*var[s]
        base=list(threeterm(n+1,5,lit))
        for T in SH[name[0]]:
            oth=[x for x in range(n+1) if x not in T]
            for P,Q,R in I.combinations(oth,3):
                a,b,c=lit(T+(P,Q)),lit(T+(Q,R)),lit(T+(R,P)); base+=[(a,b,c),(-a,-b,-c)]
        row=[(lit(q+(0,)),) for q in pl]+[(-lit(q+(0,)),) for q in mi]
        res=[]
        for cs in (base,base+row,base+[(-x[0],) for x in row]):
            res.append(Cadical153(bootstrap_with=cs).solve())
        # is every sign of the row needed?
        need=sum(Cadical153(bootstrap_with=base+row[:i]+row[i+1:]).solve() for i in range(len(row)))
        print(name,len(var),'vars; without row',res[0],' row',res[1],' reversed',res[2],' signs needed %d/%d'%(need,len(row)),flush=True)
# 17 points
V2=[(0,0),(0,1),(1,0),(1,1)]
P=[('a',(e,f)) for e in(-1,0,1) for f in(-1,0,1)]+[('b',x) for x in V2]+[('c',y) for y in V2]
ix={p:i for i,p in enumerate(P)}
TR=[(ix['a',(x[0]-y[0],x[1]-y[1])],ix['b',x],ix['c',y]) for x in V2 for y in V2]
W=[]
for x,y in V2:
    z=x-y
    W.append([ix['a',(e,z)] for e in(-1,0,1)]+[ix['b',(e,x)] for e in(0,1)]+[ix['c',(e,y)] for e in(0,1)])
for x,y in V2:
    z=x-y
    W.append([ix['a',(z,e)] for e in(-1,0,1)]+[ix['b',(x,e)] for e in(0,1)]+[ix['c',(y,e)] for e in(0,1)])
class Sys:
    def __init__(s,wins):
        s.v={q:i+1 for i,q in enumerate(I.combinations(range(17),4))}
        par={i:(i,1) for i in s.v.values()}
        def find(i):
            g=1
            while par[i][0]!=i: g*=par[i][1]; i=par[i][0]
            return i,g
        if wins:
            for w in wins[1:]:
                for q in I.combinations(range(7),4):
                    (k1,g1),(k2,g2)=srt([wins[0][i] for i in q]),srt([w[i] for i in q])
                    (a,s1),(b,s2)=find(s.v[k1]),find(s.v[k2])
                    if a!=b: par[b]=(a,g1*g2*s1*s2)
                    else: assert g1*s1==g2*s2
        roots=sorted({find(i)[0] for i in s.v.values()}); num={r:i+1 for i,r in enumerate(roots)}
        s.n=len(roots); s.t={}
        for k,i in s.v.items():
            r,g=find(i); s.t[k]=g*num[r]
        s.memo={}
    def lit(s,q):
        m=s.memo.get(q)
        if m is None:
            k,g=srt(q); m=s.memo[q]=g*s.t[k]
        return m
    def norm(s,it):
        out=set()
        for c in it:
            r=frozenset(c)
            if any(-l in r for l in r): continue
            out.add(tuple(sorted(r)))
        return out
    def G(s): return s.norm(threeterm(17,4,s.lit))
    def F(s):
        out=[]
        for T,U in I.combinations(TR,2):
            c=set(T)&set(U); assert len(c)<=1
            al=[p for p in T]+[p for p in U if p not in c]
            fives=[al] if c else [[x for x in al if x!=o] for o in al]
            for v in fives:
                co=[((-1)**i*s.lit(tuple(v[:i]+v[i+1:])),1 if p in T else -1) for i,p in enumerate(v) if p not in c]
                for g in(1,-1): out.append(tuple(-g*l*z for l,z in co))
        return s.norm(out)
    def C(s):
        out=[];inst=0
        for sh in 'PQ':
            RR=[v for k,v in RULES.items() if k[0]==sh]
            for A,B,D in I.permutations(TR,3):
                a,b,d=set(A),set(B),set(D)
                if sh=='P' and not(len(a&b)==1 and len(a&d)==1 and not b&d): continue
                if sh=='Q' and not(len(a&b)==1 and not a&d and not b&d): continue
                if sh=='P' and len(a|b|d)!=7: continue
                for p in I.permutations(A):
                    for q in I.permutations(B):
                        if q[0]!=p[0]: continue
                        for r in I.permutations(D):
                            if sh=='P' and r[0]!=p[1]: continue
                            m=dict(zip((1,2,3),p));m.update(zip((4,5),q[1:]));m.update(zip((6,7) if sh=='P' else (6,7,8),r[1:] if sh=='P' else r))
                            inst+=1
                            for pl,mi in RR:
                                row=[s.lit(tuple(m[i] for i in x)) for x in pl]+[-s.lit(tuple(m[i] for i in x)) for x in mi]
                                out.append(tuple(-l for l in row));out.append(tuple(row))
        s.inst=inst
        return s.norm(out)
def solve(name,n,sets,S=Cadical153):
    t=time.time();q=S()
    for c in sets:
        for x in c:q.add_clause(x)
    print(name,sum(map(len,sets)),'clauses','SAT' if q.solve() else 'UNSAT',round(time.time()-t),'s',flush=True);q.delete()
if __name__=='__main__':
    small()
    S=Sys(W);print('classes',S.n)
    g=S.G();f=S.F();c=S.C();u=g|f|c
    print('G',len(g),'F',len(f),'C',len(c),'instances',S.inst,'union',len(u),flush=True)
    if len(sys.argv)>1:
        with open('t2.cnf','w') as o:
            o.write('p cnf %d %d\n'%(S.n,len(u)))
            for x in u:o.write(' '.join(map(str,x))+' 0\n')
    solve('ALL cadical',S.n,[u])
    solve('no C',S.n,[g|f]);solve('no F',S.n,[g|c])
