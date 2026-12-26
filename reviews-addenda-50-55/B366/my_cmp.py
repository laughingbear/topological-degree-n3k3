# B366's own comparison: page row i  <->  i-th entry of pats114 in PriceQ.lean (order only, no map file used)
import re,ast,os
from fractions import Fraction as Fr
P='/home/claude/lean707/proj/'
page=open('page/P882.md').read()
rows=[l for l in page.split('\n') if re.match(r'\d+ \| \d+ \| \d+ \| ',l)]
proj=open('page/table-typed-from-project-page.txt').read()
r2=[l for l in proj.split('\n') if re.match(r'\d+ \| \d+ \| \d+ \| ',l)]
print('rows',len(rows),len(r2),'two copies equal',rows==r2, 'distinct numbers',len({r.split('|')[0] for r in rows}))
src=open(P+'Priced2/PriceQ.lean').read()
blk=src[src.index('def pats114'):src.index('theorem c2_0')]
ents=re.findall(r'\((P?Q\d+)_o, (\d+)\)',blk); print('lean entries',len(ents),'distinct',len(set(ents)))
defs={}
for d in('Priced','Priced2'):
    for f in os.listdir(P+d):
        if re.match(r'P(r|Q)\d+\.lean$',f):
            for n,b in re.findall(r'^def (P?Q\d+)_o : Obj := ⟨(.*)⟩$',open(P+d+'/'+f).read(),re.M):
                assert n not in defs; defs[n]=b
def lean(n):
    s=re.sub(r'\bnone\b','None',defs[n]); s=s.replace('some ','').replace('true','True').replace('false','False')
    return ast.literal_eval('('+s+')')
fs=frozenset
def dbl(num,key,want):
    if key in want: print('page lists twice: row',num,key[0],sorted(key[1]),want[key])
stat=dict(core=0,ring=0,kind=0); extra=[];undet=[];conf=[];kindforms={};rho={}
sideuse=[]
for r,(n,pr) in zip(rows,ents):
    num,k,rh,tet,obj=[x.strip() for x in r.split('|')]
    N,tets,tris,surf,ring,sides=lean(n)
    errs=[]
    if int(k)!=N: errs.append('n')
    if rh!=pr: errs.append('rho')
    rho[rh]=rho.get(rh,0)+1
    T=[tuple(map(int,t.split(','))) for t in tet.split()]
    if sorted(map(fs,T),key=sorted)!=sorted(map(fs,tets),key=sorted): errs.append('tets')
    if any(list(t)!=sorted(t) for t in tets): errs.append('unsorted')
    # circular order on the page?
    for t in T:
        i=t.index(min(t)); c=t[i:]+t[:i]
        if list(c)!=sorted(c): errs.append('not circular')
    want={}; ws=set(); wr=set()
    for w in obj.split():
        m=re.fullmatch(r'S(\d+)-(\d+)',w)
        if m: wr.add(fs(map(int,m.groups()))); continue
        m=re.fullmatch(r'surf-([pq])([\d.]+)',w)
        if m: key=(m[1],fs(map(int,m[2].split('.')))); dbl(num,key,want); want.setdefault(key,'surf'); ws.add(key); continue
        m=re.fullmatch(r'mark-([pq])(\d+)\((\d+),(\d+)\)',w)
        if m:
            a,b,c=map(int,m.groups()[1:]); key=(m[1],fs((a,b,c))); dbl(num,key,want)
            want.setdefault(key,'mark'); ws.add(key); wr|={fs((a,b)),fs((a,c))}
            if (b-a)%N not in(1,N-1) or (c-a)%N not in(1,N-1): errs.append('mark not consecutive')
            continue
        m=re.fullmatch(r'([pq])([\d.]+):(\*|5|X|1:\d+)',w); assert m,w
        key=(m[1],fs(map(int,m[2].split('.')))); dbl(num,key,want); want[key]=m[3]
    got={('p' if e else 'q',fs(t)):l for e,t,l in tris}
    if len(got)!=len(tris): errs.append('dup')
    if set(got)!=set(want): errs.append('triangles')
    for key,l in got.items():
        w=want.get(key); e,t=key; t=sorted(t)
        # signs: faces opposite p, q, then the three corners in increasing order
        exp=None
        if w=='5': exp=[True]*5
        elif w=='X': exp=[False]*5; exp[1 if e=='p' else 0]=True
        elif w and w.startswith('1:'): exp=[False]*5; exp[2+t.index(int(w[2:]))]=True
        if l!=exp: errs.append(('kind',e,t,w,l))
        kindforms.setdefault(w,set()).add(str(l))
    if {('p' if e else 'q',fs(t)) for e,t in surf}!=ws: errs.append('surf')
    R={fs(x) for x in ring}
    if not wr<=R: errs.append('ring missing')
    for x in R-wr:
        a=any(e=='p' and x<=t for e,t in want); b=any(e=='q' and x<=t for e,t in want)
        a,bx=sorted(x); 
        extra.append((num,sorted(x),a and b, (bx-a)%N in(1,N-1)))
        inp=any(e=='p' and x<=t for e,t in want); inq=any(e=='q' and x<=t for e,t in want)
        if not(inp and inq): errs.append(('extra ring not explained',sorted(x)))
    # both-fan sides that Lean does not list
    allt=[(e,s) for e,t in want for s in [fs(y) for y in(sorted(t)[:2],sorted(t)[1:],sorted(t)[::2])]]
    both={s for e,s in allt if e=='p'}&{s for e,s in allt if e=='q'}
    if both-R: errs.append(('both sides not in ring',both-R))
    if sides: errs.append('sides')
    # which diagonal belongs to which fan: Lean drops it; is it implied by the listed triangles?
    for t in T:
        qd,pd=fs((t[0],t[2])),fs((t[1],t[3])); imp=False
        for e,x in want:
            if x<=fs(t):
                d=pd if e=='p' else qd
                if d<=x: imp=True
                else: conf.append((num,t,e,sorted(x)))
        if not imp: undet.append((num,t))
    if errs: print('ROW',num,n,errs)
    stat['core']+=not errs
print('rows without any difference',stat['core']); print('rho',rho); print('kinds',kindforms)
print('ring sides in Lean not written on the page (all in triangles of both fans):',len(extra),'rows',len({e[0] for e in extra}),'non consecutive',[e for e in extra if not e[3]])
print('diagonal conflicts',conf); print('tetrahedra whose diagonals Lean leaves open',len(undet),'of',sum(len(r.split('|')[3].split()) for r in rows),undet)
# weights
sec=page[page.index('## 2. Weights'):page.index('## 3.')]
pw={a:Fr(b) for a,b in re.findall(r'(\w+) = (-?\d+/\d+)',sec)}
h=open(P+'Priced2/HandQ.lean').read(); b=h[h.index('def cert2'):]; b=b[:b.index('section')]
lw={a:Fr(int(x),int(y)) for a,x,y in re.findall(r'(\w+) := (-?\d+) / (\d+)',b)}
eps=pw.pop('eps'); print('weights equal',pw==lw,len(pw)); W=lw
print('eps',eps,eps==W['c0']/2-W['al']-W['be'],float(eps/840), eps/840>=Fr(311,10**7))
print('side',float(595+4*W['al']+5*W['be']+2*W['de']-W['c0']/2))
# budgets, j from 0
D=[2,0,1,2,0]
def sl(s,a,j,n):
    pat=(s and a==4)or(not s and a==1)
    return W['al']+W['be']*(4-a)+W['de']*(j-2)-(W['c0']/2 if j==1 else 0)+70*D[a]+(21 if (a+s)%2==0 else 0)-(0 if pat else 4)+n*(151-4*W['be'])/4-4*W['OM'],pat
res={0:[],1:[]}
for s in(0,1):
  for a in range(5):
    for j in range(5):
      for n in range(5):
        if a+n+j>=4 and n+j<=4 and n+a<=4:
          v,pat=sl(s,a,j,n)
          if pat and n<1: continue
          res[min(j,1)].append((v,s,a,j,n))
for j in res: m=sorted(res[j]); print('budget j',('=0','>=1')[j],len(m),'least',[(float(x[0]),)+x[1:] for x in m[:3]])
w=W
print('clean budgets',[float(x) for x in (w['al']-w['de']-w['c0']/2-3*w['m'],w['al']-2*w['u']-2*w['a1'],w['al']+w['de']-w['bs']-3*w['a2'],w['al']+2*w['de']-4*w['bi'],w['al']+3*w['be']+w['de']-w['Xb']-3*w['M'],w['al']+3*w['be']+2*w['de']-w['h']-3*w['b2'])])
# finer test: a diagonal lying in ANY listed triangle of the pattern (a chord is a side of only one fan) also fixes it
left=[]
for r in rows:
    f=[x.strip() for x in r.split('|')]; L=[]
    for w in f[4].split():
        m=re.fullmatch(r'mark-([pq])(\d+)\((\d+),(\d+)\)',w)
        if m: L.append((m[1],fs(map(int,m.groups()[1:])))); continue
        m=re.match(r'(?:surf-)?([pq])(\d+)\.(\d+)\.(\d+)',w)
        if m: L.append((m[1],fs(map(int,m.groups()[1:]))))
    for t in f[3].split():
        t=tuple(map(int,t.split(','))); qd,pd=fs((t[0],t[2])),fs((t[1],t[3]))
        a=[(e=='q') for e,x in L if qd<=x]+[(e=='p') for e,x in L if pd<=x]
        if not a: left.append((f[0],t))
        elif not all(a): print('CONFLICT',f[0],t)
print('open after the finer test',len(left),left)
# compiled objects (Dump.lean) = the source text parsed above?
import sys
dl=[l for l in open('dump.txt') if l.startswith('@@')]
ok=0
for l,(n,pr) in zip(dl,ents):
    m=re.match(r'@@ (\d+) (.*)$',l); b=re.sub(r'\bnone\b','None',m[2]).replace('(some ','(').replace('some ','').replace('true','True').replace('false','False')
    ok+= m[1]==pr and (lambda o:(o[0],o[1],[(x[0],)+x[1] for x in o[2]],*o[3:])==lean(n))(ast.literal_eval(b))
print('compiled objects equal to the source text',ok,'of',len(dl))
# across a glued triangle one tetrahedron shows it as p-face, the other as q-face: this carries the diagonals through the tree
fixed=0;bad=[]
for r in rows:
    f=[x.strip() for x in r.split('|')]; T=[tuple(map(int,t.split(','))) for t in f[3].split()]
    face=lambda t,x:'p' if fs((t[1],t[3]))<=x else 'q'
    L=[]
    for w in f[4].split():
        m=re.fullmatch(r'mark-([pq])(\d+)\((\d+),(\d+)\)',w) or re.match(r'(?:surf-)?([pq])(\d+)\.(\d+)\.(\d+)',w)
        if m: L.append((m[1],fs(map(int,m.groups()[1:]))))
    known={t for t in T if any(x<=fs(t) for e,x in L)}; assert known
    g=[(s,t,fs(s)&fs(t)) for i,s in enumerate(T) for t in T[:i] if len(fs(s)&fs(t))==3]
    if len(g)!=len(T)-1: bad.append((f[0],'not a tree'))
    for s,t,x in g:
        if face(s,x)==face(t,x): bad.append((f[0],s,t))
    while True:
        k=len(known); known|={a for s,t,_ in g for a in(s,t) if s in known or t in known}
        if len(known)==k: break
    fixed+=len(known)==len(T)
print('rows whose diagonals are fixed by the listed triangles and the gluing',fixed,'contradictions',bad)
