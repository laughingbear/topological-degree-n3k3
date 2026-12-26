# finite steps of rule R2 (section 5.3): model = cyclic orders on every 7 corners, equal splits on common 6-sets
from itertools import permutations, combinations
def splits(order):
    out={}
    for i,c in enumerate(order):
        h=order[:i]+order[i+1:]
        out[c]=frozenset((frozenset(h[0::2]),frozenset(h[1::2])))
    return out
def orders(S):
    S=list(S); f=S[0]; r=[]
    for p in permutations(S[1:]):
        if p[0]<p[-1]: r.append((f,)+p)
    return r
J=tuple(range(7)); base=splits(J)          # heptagon 0..6, extra corner 7
cand=[]
for j in J:
    S=[7]+[x for x in J if x!=j]; L=[]
    for o in orders(S):
        s=splits(o)
        if s[7]==base[j]: L.append(s)
    cand.append(L)
ext=[]
def rec(j,ch):
    if j==7:
        ext.append({frozenset((a,b)):ch[a][b] for a in J for b in J if a<b}); return
    for s in cand[j]:
        if all(ch[i][j]==s[i] for i in range(j)): rec(j+1,ch+[s])
rec(0,[])
print("extensions of a heptagon by one corner:",len(ext))
def partner(sp,s=7):
    for part in sp:
        if s in part: return part-{s}
D=[{k:partner(v) for k,v in e.items()} for e in ext]   # D[e][{i,j}] = partner pair of the new corner in J - i - j
surv=pairs=0
for p in permutations(range(1,7)):
    if p[0]>p[-1]: continue
    lab=dict(zip("abcxyzt",(0,)+p))                     # t stands for z'
    a,b,c,x,y,z,t=(lab[k] for k in "abcxyzt")
    dis=[frozenset(q) for q in combinations((x,y,z,t),2)]
    W=[(n,frozenset(set((a,b,c))-{n})) for n in (a,b,c)]
    for U in D:
        for Wv in D:
            pairs+=1
            if any(U[q]&Wv[q] for q in dis): continue
            if all((U[k]&Wv[k]) and ((t in U[k] and z in Wv[k]) or (n in U[k] and n in Wv[k])) for n,k in W): surv+=1
print("case t = abc: pairs",pairs,"survivors",surv)
# E8 step 6: roles. A=(h1,h3,h5)=(uA,mA,iA), B=(h2,h4,h6)=(iB,mB,uB)
Dr={'uA':{'mA','iA'},'iB':{'mA','iA'},'mA':{'iA','iB'},'mB':{'iA','iB'},'iA':{'iB','mB'},'uB':{'iB','mB'}}
def lem(pa,pb):
    # corner with k-role r_X has k'-role pX[r]_X
    m={**{r+'A':pa[r]+'A' for r in 'umi'},**{r+'B':pb[r]+'B' for r in 'umi'}}
    inv={v:k for k,v in m.items()}
    I={r:len(Dr[r]&{inv[q] for q in Dr[m[r]]}) for r in m}
    return m,I
found=[]
for pa in permutations('umi'):
    for pb in permutations('umi'):
        m,I=lem(dict(zip('umi',pa)),dict(zip('umi',pb)))
        z=[r for r in I if I[r]==0]; o=[r for r in I if I[r]==1]
        if len(z)>=3 and len(o)>=2: found.append((''.join(pa),''.join(pb),sorted(z),sorted(o),[m[r] for r in sorted(o)]))
print("role pairs with at least three empty and two one-point intersections:",found)
