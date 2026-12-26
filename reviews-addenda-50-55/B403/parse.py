import re
def load(fn='pages/P882.md'):
    out=[]
    for l in open(fn):
        m=re.match(r'^(\d+) \| (\d+) \| (\d) \| ([\d, ]+) \| (.*)$',l)
        if not m: continue
        T=[tuple(map(int,x.split(','))) for x in m[4].split()]
        P=dict(id=int(m[1]),n=int(m[2]),rho=int(m[3]),T=T,tri=[],ring=set())
        n=P['n']
        for o in m[5].split():
            if o[0]=='S':
                a,b=map(int,o[1:].split('-')); P['ring'].add(frozenset((a,b)))
            elif o.startswith('surf-'):
                P['tri'].append((o[5],tuple(map(int,o[6:].split('.'))),'*',True))
            elif o.startswith('mark-'):
                mm=re.match(r'mark-([pq])(\d+)\((\d+),(\d+)\)$',o); f=mm[1];t,x,y=int(mm[2]),int(mm[3]),int(mm[4])
                P['tri'].append((f,(x,t,y),'5',True)); P['ring']|={frozenset((x,t)),frozenset((t,y))}
            else:
                mm=re.match(r'([pq])(\d+)\.(\d+)\.(\d+):(\*|5|X|1:(\d+))$',o); assert mm,o
                P['tri'].append((mm[1],tuple(map(int,mm.group(2,3,4))),mm[5],False))
        out.append(P)
    return out
def check(P):
    n=P['n'];err=[]
    used=set(c for t in P['T'] for c in t)
    if used!=set(range(n)): err.append('corners')
    kind={}  # triangle-> list of (tet idx,kind)
    for i,t in enumerate(P['T']):
        r=[(x-t[0])%n for x in t]
        if r!=sorted(r):
            r=[(-x+t[0])%n for x in t]
            err.append('order' + ('(reversed)' if r==sorted(r) else ''))
        a,b,c,d=t
        for f,k in(((a,b,c),'q'),((a,c,d),'q'),((a,b,d),'p'),((b,c,d),'p')): kind.setdefault(frozenset(f),[]).append((i,k))
    gl=[(v[0][0],v[1][0]) for f,v in kind.items() if len(v)==2]
    for f,v in kind.items():
        if len(v)>2 or (len(v)==2 and v[0][1]==v[1][1]): err.append(('glue',f))
    if len(gl)!=len(P['T'])-1: err.append('nottree')
    comp={0}
    for _ in P['T']:
        for x,y in gl:
            if x in comp or y in comp: comp|={x,y}
    if len(comp)!=len(P['T']): err.append('disconnected')
    for f,t,k,s in P['tri']:
        v=kind.get(frozenset(t))
        if not v or len(v)!=1 or v[0][1]!=f: err.append(('tri',f,t,v))
    for r in P['ring']:
        a,b=sorted(r)
        if not(b-a==1 or (a==0 and b==n-1)): err.append(('ring',a,b))
        if not any(a in t and b in t for t in P['T']): err.append(('ringnotet',a,b))
    lt=[frozenset(t) for f,t,k,s in P['tri']]
    if len(set(lt))!=len(lt): err.append('dup')
    return err
if __name__=='__main__':
    L=load(); print(len(L),max(len(P['T']) for P in L), {r:[P['id'] for P in L if P['rho']==r] for r in (2,3)})
    for P in L:
        e=check(P)
        if e: print(P['id'],e)
