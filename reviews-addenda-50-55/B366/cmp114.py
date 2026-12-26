# compares the table of page P882 (B366/page/P882.md) with the Lean objects; written from the page and from the meaning of `Obj` (Priced), not from the generator
import re,json
txt=open('B366/page/P882.md').read().split('```')[1].strip().split('\n')
m=json.load(open('cert2/pp/map.json'))['old']
def get(i):
    if str(i) in m: f,n=f"proj/Priced/Pr{m[str(i)]}.lean",f"Q{m[str(i)]}_o"
    else: f,n=f"proj/Priced2/PQ{i}.lean",f"PQ{i}_o"
    r=re.search(r'def '+n+r' : Obj := ⟨(.*)⟩',open(f).read()).group(1)
    r=r.replace('none','None').replace('some','').replace('true','True').replace('false','False')
    return eval('('+r+')')
E5=[True]*5
bad=0; kinds={}
for i,l in enumerate(txt):
    num,k,rho,tet,obj=[x.strip() for x in l.split('|')]
    o=get(i); assert o[0]==int(k)
    T=sorted(sorted(map(int,t.split(','))) for t in tet.split())
    assert sorted(o[1])==T,(num,'tets')
    cl=[];su=[];ri=set();raw=[]
    for w in obj.split():
        if w[0]=='S': a,b=map(int,w[1:].split('-')); ri.add(tuple(sorted((a,b))))
        elif w.startswith('surf-'): t=sorted(map(int,w[6:].split('.'))); su.append((w[5]=='p',t)); cl.append((w[5]=='p',t,'*'))
        elif w.startswith('mark-'):
            c,a,b=map(int,re.match(r'mark-[pq](\d+)\((\d+),(\d+)\)',w).groups()); t=sorted((a,b,c)); su.append((w[5]=='p',t)); cl.append((w[5]=='p',t,'mark')); ri|={tuple(sorted((a,c))),tuple(sorted((c,b)))}
        else:
            t,kk=w[1:].split(':',1); cl.append((w[0]=='p',sorted(map(int,t.split('.'))),kk))
    # a side that lies in a listed triangle of the p-fan and in one of the q-fan is a ring side (P881, repair R2)
    sd=lambda e:{(t[a],t[b]) for x in cl if x[0]==e for t in [x[1]] for a,b in((0,1),(1,2),(0,2))}
    ri|=sd(True)&sd(False)
    lc=sorted((x[0],x[1]) for x in o[2]); pc=[(a,list(b)) for a,b in sorted({(x[0],tuple(x[1])) for x in cl})]
    if lc!=pc: bad+=1; print(num,'clean',lc,pc)
    if sorted(o[3])!=sorted(su): bad+=1; print(num,'surf',o[3],su)
    if set(map(tuple,o[4]))!=ri: bad+=1; print(num,'ring',o[4],ri)
    d={(x[0],tuple(x[1])):x[2] for x in o[2]}
    for e,t,kk in cl: kinds.setdefault((kk),set()).add(str(d[(e,tuple(t))]) if kk in('*','mark','5') else str((d[(e,tuple(t))])))
    if o[5]!=[]: kinds.setdefault('extra',set()).add(str((num,o[5])))
print('bad',bad); 
for a,b in kinds.items(): print(a,b)
