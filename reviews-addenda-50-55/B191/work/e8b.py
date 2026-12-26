import pickle
from model import *
S8 = [Struct(sp) for sp in pickle.load(open('/tmp/r2_all8.pkl','rb'))]
N=list(range(8)); k,kp=0,1; L=[2,3,4]
tot=0; f=0
for S in S8:
    if not S.shadow(k,kp,set(L),N): continue
    for tau in L:
        a,b=[x for x in L if x!=tau]
        Na=[e for e in N if e!=a]; Nb=[e for e in N if e!=b]
        if S.deg3_links(k,kp,Na) or S.deg3_links(k,kp,Nb): continue
        tot+=1
        J=[e for e in N if e not in (k,kp)]
        Ja=[e for e in J if e!=a]; Jb=[e for e in J if e!=b]
        ok = all(b not in S.P(s,Ja) and a not in S.P(s,Jb) for s in (k,kp)) and any(not (S.P(s,Ja)&S.P(s,Jb)) for s in (k,kp))
        if not ok: f+=1
print("(structure, tau) pairs meeting hypothesis:",tot," failures:",f)
