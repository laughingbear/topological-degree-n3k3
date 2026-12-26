# which members of the 4x4 pattern are needed? selectors per member. arg: 8 or 9 windows
import sys;NW=int(sys.argv[1]);sys.argv=['x']
v3=open('../grid2/coord/v3.py').read()
if NW==8:v3=v3.replace("W=[win(((0,0),(0,0)),(1,1))]","W=[]").replace("assert len(W)==9","assert len(W)==8")
a=v3.index('for T,U in I.combinations(M,2)');b=v3.index('# lifts:');exec(v3[:a])
base=set(base);N=len(num);sel={T:N+1+i for i,T in enumerate(M)}
S=Solver(name='glucose4')
for c in base:S.add_clause(c)
nf=nc=0
for T,U in I.combinations(M,2):
    for c in nofree(T,U):
        c=norm(c)
        if c:S.add_clause(list(c)+[-sel[T],-sel[U]]);nf+=1
lib=json.load(open('../grid2/prover-ramsey/library.json'))
seen=set()
for k,tris in(('path',[(0,1,2),(0,3,4),(1,5,6)]),('one',[(0,1,2),(0,3,4),(5,6,7)])):
    for tr in I.permutations(M,3):
        for o in I.product(*[list(I.permutations(T)) for T in tr]):
            P={};ok=True
            for loc,t in zip(tris,o):
                for x,y in zip(loc,t):
                    if P.setdefault(x,y)!=y:ok=False
            if not ok or len(set(P.values()))<len(P):continue
            for ru in lib[k]:
                l=[(1 if b else -1)*chi(*[P[i] for i in f]) for f,b in ru]
                for s in(1,-1):
                    c=norm([-s*x for x in l])
                    if c is None:continue
                    c=tuple(sorted(c))+tuple(sorted(-sel[T] for T in tr))
                    if c not in seen:seen.add(c);S.add_clause(c);nc+=1
print('windows',NW,'classes',N,'F',nf,'C',nc,flush=True)
t0=time.time();print('all 16:',S.solve(assumptions=list(sel.values())),'%.0fs'%(time.time()-t0),flush=True)
inv={v:k for k,v in sel.items()};name=lambda T:next((u,v) for u in D for v in D if ix['b',u]==T[1] and ix['c',v]==T[2])
best=None
for r in range(int(8)):
    random.seed(r);cur=list(sel.values());random.shuffle(cur);t1=time.time()
    for x in list(cur):
        t=[y for y in cur if y!=x]
        if x in cur and not S.solve(assumptions=t):
            k=set(S.get_core());cur=[y for y in t if y in k]
    Ms=[inv[x] for x in cur];v=len({p for T in Ms for p in T})
    print('minimal set: members',len(Ms),'points',v,'v-e',v-len(Ms),sorted(name(T) for T in Ms),'%.0fs'%(time.time()-t1),flush=True)
