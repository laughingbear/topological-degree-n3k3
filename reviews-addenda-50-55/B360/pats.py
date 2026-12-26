import re,ast
page={}
for l in open('/home/claude/lean707/in/FINAL2-134-with-P707/FINAL2/P707.md'):
    m=re.match(r'(\d+) \| (\d+) \| (.*?) \| (.*?) \|',l)
    if m: page[int(m[1])]=(int(m[2]),m[3],m[4])
print('page patterns',len(page))
diff=0; same=0
for k in range(134):
    src=open(f'BelowSixth/Pat{k}.lean').read()
    o=re.search(rf'def P{k}_o : Obj := ⟨(.*)⟩\n',src)[1]
    v=ast.literal_eval('['+o.replace('true','True').replace('false','False').replace('none','None').replace('some ','')+']')
    n,tets,tris,surf,ring,sides=v
    pn,pt,po=page[k]
    ptets={frozenset(map(int,t.split(','))) for t in pt.split()}
    ptri={};psurf=set();pring=set()
    S=set()
    toks=re.findall(r'S \d+ \d+|\S+',po)
    for t in toks:
        if t.startswith('S '):
            a,b=map(int,t.split()[1:]); pring.add(frozenset((a,b))); continue
        m=re.match(r'mark-([pq])(\d+)\((\d+),(\d+)\)',t)
        if m:
            i,a,b=int(m[2]),int(m[3]),int(m[4]); f=(m[1]=='p',frozenset((i,a,b)))
            psurf.add(f); ptri.setdefault(f,None); pring|={frozenset((i,a)),frozenset((i,b))}; continue
        m=re.match(r'surf-([pq])([\d.]+)',t)
        if m: f=(m[1]=='p',frozenset(map(int,m[2].split('.')))); psurf.add(f); ptri.setdefault(f,None); continue
        m=re.match(r'([pq])([\d.]+):(.*)',t); f=(m[1]=='p',frozenset(map(int,m[2].split('.')))); ptri[f]=m[3]
    ltri={(b,frozenset(t)):kd for b,t,kd in tris}
    lsurf={(b,frozenset(t)) for b,t in surf}; lring={frozenset(e) for e in ring}
    def kind(f,s):
        if s in(None,'*'): return None
        c=sorted(f[1])              # sign list: opposite p, q, corners in order
        if s=='5': return [True]*5
        if s=='X': return [not f[0], f[0], False,False,False] # positive at q for the fan at p
        x=int(s.split('@')[1]); return [False,False]+[i==x for i in c]
    probs=[]
    if n!=pn: probs.append('n')
    if {frozenset(t) for t in tets}!=ptets: probs.append('tets')
    if set(ltri)!=set(ptri): probs.append(('tri extra',set(ltri)-set(ptri),'missing',set(ptri)-set(ltri)))
    if lsurf!=psurf: probs.append('surf')
    if not pring<=lring: probs.append('ring')
    for f in set(ptri)&set(ltri):
        if kind(f,ptri[f])!=ltri[f]: probs.append(('kind',f,ptri[f],ltri[f]))
    if sides: probs.append('sides')
    if probs: diff+=1; print(k,probs)
    else: same+=1
print('same',same,'different',diff)
