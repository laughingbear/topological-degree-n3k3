# table of kinds of ONE tetrahedron with the signs of its glued triangles: own encoder against table2.txt (B220)
import sys,itertools
from mysat import M
FC=[(0,1,2),(0,2,3),(0,1,3),(1,2,3)]   # abc, cda (q-side), dab, bcd (p-side); a..d = 0..3 in circular order, ac side of the q-fan
sys.path.insert(0,'w220x'); 
def key(e,ac,bd,fs):
    k=0
    for x in e: k=k*3+x
    k=(k*2+ac)*2+bd
    for x in fs: k=k*3+x
    return k
TAB={}
for l in open('w220/table2.txt'): a=l.split(); TAB[int(a[0])]=set(a[3:])
EC=[(0,1),(1,2),(2,3),(0,3)]
cache={}; seen=set(); diff=[]; weaker=0; n=0
for e in itertools.product(range(3),repeat=4):
  for ac in (0,1):
    for bd in (0,1):
      for fs in itertools.product(range(3),repeat=4):
        k=key(e,ac,bd,fs)
        if k not in TAB: continue
        n+=1; seen.add(k)
        # negative sides of each closed triangle, seen from this triangle
        sg={EC[i]:(1 if e[i]==1 else -1) for i in range(4)}      # sign of (p,q,x,y) in circular direction x->y
        tok=[];ring=[EC[i] for i in range(4) if e[i]==0]; own=set()
        for f in range(4):
            if not fs[f]: continue
            t=FC[f]; E=1 if f<2 else 0; N=[]
            for i,s in enumerate(EC):
                if set(s)<=set(t): own.add(s); N+=[s] if e[i]==1 else []
            if f<2 and ac==(f==1): N.append((0,2))
            if f>=2 and bd==(f==3): N.append((1,3))
            kd='5' if not N else 'X' if len(N)==3 else (set(N[0])&set(N[1])).pop()
            tok.append(('K',E,t,kd))
            if fs[f]==2: tok.append(('H',E,t))
        tok.append(('W',(0,1,2,3))); ck=(tuple(ring),tuple(s for s in ring if s in own))
        if ck not in cache: m=cache[ck]=M(4,*ck); m.start()
        m=cache[ck]
        raw=[]
        for i,(x,y) in enumerate([(0,1),(1,2),(2,3),(3,0)]): raw.append((1 if e[i]==1 else -1)*m.d(0,1,x+2,y+2))
        # ac: negative for abc (corner b) if ac=0: triangle a->c then b... direction a->c seen from cda is c->d->a: positive side sign -1 for the closing side c..a
        raw.append((1 if ac else -1)*m.d(0,1,2,4)); raw.append((-1 if bd else 1)*m.d(0,1,3,5))
        gl=[f for f in range(4) if fs[f]==0]; ok=set()
        for w in itertools.product((0,1),repeat=2*len(gl)):
            r2=list(raw)
            for j,f in enumerate(gl):
                t=[x+2 for x in FC[f]]; r2+=[(1 if w[2*j] else -1)*m.d(0,*t),(-1 if w[2*j+1] else 1)*m.d(1,*t)]
            if m.solveraw(tok,r2): ok.add(''.join(map(str,w)))
        if ok!=TAB[k]:
            if ok<TAB[k]: weaker+=1
            else: diff.append((k,e,ac,bd,fs,sorted(ok-TAB[k]),sorted(TAB[k]-ok)))
print('kinds',n,'of',len(TAB),'mine allows MORE in',len(diff),diff[:4],'mine allows less in',weaker)
