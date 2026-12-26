# what the two sign programs really get: audit of P1', P2', P3 pattern by pattern
import sys,pickle,re
from itertools import combinations as comb
sys.path.insert(0,'/home/claude/gap1/B220/work'); import sat
from pats import *
P=read(); PS=sat.read('/home/claude/gap1/B220/work/final137.pat'); viol={}
def audit(M,own):
    L=M.L; inv={v:k for k,v in L.V.d.items()}; out={'P1':0,'P2':0,'P3':0}; n=0
    for T in comb(M.named,4):
        for sg in (1,-1):
            for c in M.rules(T,sg):
                n+=1; ks=[(inv[abs(x)],x>0) for x in c]
                bey=[]                                 # corners whose being beyond T is a condition of the clause
                for (t,*r),pos in ks:
                    if t=='c':
                        f=r[0]
                        if set(T)<=set(f):
                            v=(set(f)-set(T)).pop(); l=sg*L.chi(*T,v)
                            if -l in c: bey.append(v)
                d=[r for (t,*r),_ in ks if t=='s']
                if not d: continue                    # geometry only
                if any(v not in M.named for v in bey): out['P3']+=1
                U=set(T)|set(bey)
                if not U&{0,1}: out['P1']+=1
                if len(U-{0,1})<3 and frozenset(x-2 for x in U-{0,1}) not in own: out['P2']+=1
    return out,n
if __name__=='__main__':
    tot={}
    for p,q in zip(P,PS):
        tok,ring,rown,W,own=info(p)
        for par in ((False,True) if p['mode']!='nopar' else (False,)):
            for full in (False,True):
                o,n=audit(sat.Model(q,par,full),own)
                k=(par,full); t=tot.setdefault(k,[0,0,{'P1':[],'P2':[],'P3':[]}]); t[0]+=1; t[1]+=n
                for a in o:
                    if o[a]: t[2][a].append((p['id'],o[a]))
    for k,t in tot.items(): print('sat.py parity',k[0],'part',k[1],'patterns',t[0],'clauses',t[1],'breaking',t[2],flush=True)
    # A2: text lines
    sys.path.insert(0,'/home/claude/gap1/A2/v5'); import os; os.chdir('/home/claude/gap1/A2/v5'); import objs
    L=pickle.load(open('t137/p137.pkl','rb')); bad=[]
    from conv137 import read as r2
    C=r2('t137/final137.pat')
    for i,x in enumerate(L):
        tok,ring,rown,W,own=info(P[i]); base=x[2]
        cs=sorted(set().union(*[objs.cor(o) for o in base]))
        for O in (base,base+[('W',t,None,None) for t in C[i]['T'] if ('W',t,None,None) not in base]):
            h={c+0:j+2 for j,c in enumerate(sorted(set().union(*[objs.cor(o) for o in O])))}; ho={frozenset(h.get(c,-9) for c in s) for s in own}
            for l in objs.text(O).split('\n'):
                z=l.split()
                if not z or z[0] not in('adm','facet','deg3'): continue
                v=list(map(int,z[1:]))
                F=[v] if z[0]!='deg3' else [[v[0],v[1],v[2],v[3]],[v[0],v[1],v[2],v[4]],[v[0],v[1],v[3],v[4]]]
                for f in F:
                    r=set(f)-{0,1}
                    if not (len(r)>=3 and set(f)&{0,1}) and not ({0,1}<=set(f) and frozenset(r) in ho): bad.append((i,l))
    print('A2 lines breaking P1/P2:',bad[:5],len(bad))
