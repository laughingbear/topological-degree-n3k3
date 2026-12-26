# pattern by pattern: star against the ONE pattern it was made from. (1) starfix eval with that pattern alone; (2) A2: rows of tree.py for that pattern alone, run through the binary fixp on a table that can build only this star; (3) A2: complete rows of table.txt
import pickle,subprocess,sys,os
from collections import Counter,defaultdict
seed=sys.argv[1]; HERE='/home/claude/gap1/B222'; A=pickle.load(open(f'{HERE}/adv2_{seed}.pkl','rb')); L=open(f'{HERE}/adv2_{seed}.txt').read().strip().split('\n')
blocks=[];cur=[]
for l in open(HERE+'/w220/final137.pat'):
    if l.startswith('pattern'): cur=[];blocks.append(cur)
    cur.append(l)
env=dict(os.environ,NOTABLE='1',OMP_NUM_THREADS='1'); by=defaultdict(list)
for i,a in enumerate(A): by[a[0]].append(i)
C=Counter()
for pid,ix in by.items():
    open(HERE+'/w220/one.pat','w').write(''.join(blocks[pid]))
    o=subprocess.run(['./starfix','eval','one.pat'],cwd=HERE+'/w220',input='\n'.join(L[i] for i in ix)+'\n',capture_output=True,text=True,env=env).stdout.split(); assert len(o)==len(ix)
    for i,x in zip(ix,o): C[A[i][1],A[i][6],x=='0']+=1
print('starfix (kind of star, own matcher, starfix finds the pattern):',dict(C),flush=True)
sys.path.insert(0,'/home/claude/gap1/A2/v5/x220'); sys.path.insert(0,'/home/claude/gap1/A2/v5'); sys.argv=['x','1','1']
from run import *            # A2: L (patterns), productions, build
PP=productions(); TY={}
for p in PP: TY.setdefault(p[0],len(TY))
# rows of the complete table
f=open('t137/table.txt'); nk,nt,np=map(int,f.readline().split()); 
for _ in range(np): f.readline()
allr=defaultdict(list)
for _ in range(int(f.readline())): z=f.readline().split(); allr[int(z[0])].append(z)
assert nt==len(TY)
D=Counter(); W=HERE+'/w220/mini.txt'; notype=0
def fix(N,adj,rows):
    e={};o=[]
    for u in range(len(N)):
        for i,(v,g) in adj[u].items(): e.setdefault(frozenset(((u,i),(v,g))),len(e))
    used=sorted({TY[n[0]] for n in N}); re={t:j for j,t in enumerate(used)}
    for u,(ty,mk) in enumerate(N): o.append(' '.join(map(str,[re[TY[ty]],sum(b<<i for i,b in enumerate(mk)),1,len(adj[u])]+[x for i in sorted(adj[u]) for x in (i,e[frozenset(((u,i),adj[u][i]))])])))
    R=[[str(re[t])]+z[1:] for t in used for z in rows.get(t,())]
    open(W,'w').write('\n'.join([f'{len(e)} {len(used)} {len(N)}']+o+[str(len(R))]+[' '.join(z) for z in R])+'\n')
    r=subprocess.run(['./fixp',W,'400','0',str(-10**9),'-','-1','1'],capture_output=True,text=True).stdout.strip().split('\n'); assert r[-1]=='FIXED',r[-1]
    b=int(r[-2].split()[3]); assert b==len(N) or b>10**15,(b,len(N)); return b!=len(N)
wrong=[]
for pid,ix in by.items():
    z=Pats(); addall(z,*L_[pid][:2]) if 0 else addall(z,*globals()['L'][pid][:2])
    rows={TY[t]:[[str(TY[t]),str(sum(b<<i for i,b in enumerate(mm)))]+[str(-1 if x is None else x) for x in need]+[str(-1 if x is None else x) for x in give] for mm,need,give,_ in rr] for t,rr in z.byty.items() if t in TY}
    for i in ix:
        _,mo,W4,circ,neg,surf,b=A[i]; Bd={}
        from pats import border
        Bd,_=border(W4); F=[[tuple(sorted(f)) for f,e in Bd.items() if e==s] for s in (0,1)]
        ng=[{tuple(sorted(f)):{tuple(sorted(s)) for s in neg[f]} for f,e in Bd.items() if e==s} for s in (0,1)]; sf=[{tuple(sorted(f)) for f in surf if Bd[f]==s} for s in (0,1)]
        N,adj=build(len(circ),sorted(tuple(sorted(t)) for t in W4),F,ng,sf)
        if any(n[0] not in TY for n in N): D[mo,b,'kind not in A2 table']+=1; continue
        r=fix(N,adj,rows); D[mo,b,r]+=1
        if r!=b: wrong.append((pid,i,mo,b,r))
        if r and not fix(N,adj,allr): D['ALL ROWS MISS IT']+=1
print('A2 (kind, own matcher, fixp finds the pattern):',dict(D)); print('different',wrong[:10],len(wrong))
pickle.dump(wrong,open(HERE+f'/wrong_{seed}.pkl','wb'))
