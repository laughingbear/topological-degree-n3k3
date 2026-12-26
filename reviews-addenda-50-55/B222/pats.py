# own reader of final137.pat; own structural checks (P1' part: connected, all corners in the part, objects lie on the border of the part)
from itertools import combinations as comb
def read(fn='/home/claude/gap1/B220/work/final137.pat'):
    P=[]
    for l in open(fn):
        z=l.split()
        if not z: continue
        if z[0]=='pattern': P.append(dict(id=int(z[1]),T=[],M=[],H=[],S=[],W=[]))
        elif z[0]=='nodes': P[-1]['n']=int(z[1]); P[-1]['W']=[tuple(map(int,x.split(','))) for x in z[2:]]
        elif z[0]=='T': P[-1]['T'].append((z[1],tuple(map(int,z[2:5])),z[5]))
        elif z[0] in 'MH': P[-1][z[0]].append((z[1],tuple(map(int,z[2:5]))))
        elif z[0]=='S': P[-1]['S'].append(tuple(map(int,z[1:3])))
        elif z[0]=='mode': P[-1]['mode']=z[1]
        elif z[0]=='told': P[-1]['told']=z[1:]
        else: raise Exception(l)
    return P
fs=frozenset
def faces(t):   # (triangle, fan): a,c ends of the q-side, b,d of the p-side
    a,b,c,d=t; return [(fs((a,b,c)),1),(fs((c,d,a)),1),(fs((d,a,b)),0),(fs((b,c,d)),0)]
def border(W):
    c={}
    for t in W:
        for f,e in faces(t): c.setdefault(f,[]).append(e)
    return {f:e[0] for f,e in c.items() if len(e)==1},{f:e for f,e in c.items() if len(e)>1}
def info(p):
    """tokens for the encoder, ring sides, own sides; asserts the structure"""
    W=p['W']; B,G=border(W); n=p['n']
    assert set().union(*map(set,W))==set(range(n)) and len(W)==n-3
    assert all(sorted(e)==[0,1] for e in G.values()) and len(G)==len(W)-1            # tree, each glued triangle: q-face of one, p-face of the other
    for t in W: s=sorted(t); i=s.index(t[0]); assert t in ((s[i:]+s[:i])==list(t) and (t,) or (tuple(reversed(s[i+1:]+s[:i+1])),)),t
    E={'p':0,'q':1}; tr=[]; tok=[]
    for e,t,k in p['T']: assert B.get(fs(t))==E[e]; tr.append((E[e],t)); tok.append(('K',E[e],tuple(sorted(t)),k if k in '*5X' else int(k[2:])))
    for e,t in p['M']+p['H']: assert B.get(fs(t))==E[e]; tr.append((E[e],t)); tok+= [('K',E[e],tuple(sorted(t)),'*'),('H',E[e],tuple(sorted(t)))]
    sd=lambda t:[fs(x) for x in comb(t,2)]
    own={s for e,t in tr for s in sd(t)}
    ring={fs(s) for s in p['S']}
    for e,t in p['M']: ring|={fs(t[:2]),fs((t[0],t[2]))}
    ring|={s for e,t in tr if e==0 for s in sd(t)}&{s for e,t in tr if e==1 for s in sd(t)}
    for s in ring: a,b=sorted(s); assert b-a in (1,n-1),(p['id'],s)
    tok=list(dict.fromkeys(tok))
    return tok,[tuple(sorted(s)) for s in ring],[tuple(sorted(s)) for s in ring&own],[('W',tuple(sorted(t))) for t in W],own
if __name__=='__main__':
    P=read(); no=0
    from collections import Counter
    for p in P:
        tok,ring,rown,W,own=info(p)
        x=[s for s in ring if s not in rown]
        if x: no+=1; print('pattern',p['id'],'ring sides without own triangle',x,p['mode'])
    print(len(P),'structure right; corners',Counter(p['n'] for p in P),'modes',Counter(p['mode'] for p in P),'S sides without own triangle in',no)
