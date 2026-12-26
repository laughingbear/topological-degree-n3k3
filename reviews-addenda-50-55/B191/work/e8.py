import pickle, itertools
from model import *
S8 = [Struct(sp) for sp in pickle.load(open('/tmp/r2_all8.pkl','rb'))]
N = list(range(8)); k,kp,tau,a,b = 0,1,2,3,4; O=[5,6,7]; J=[2,3,4,5,6,7]
hyp=0; fail1=0; fail2=0; deg3=0
stats={}
for S in S8:
    if not S.shadow(k,kp,{tau,a,b},N): continue
    deg3+=1
    Na=[e for e in N if e!=a]; Nb=[e for e in N if e!=b]
    if S.deg3_links(k,kp,Na) or S.deg3_links(k,kp,Nb): continue
    hyp+=1
    Ja=[e for e in J if e!=a]; Jb=[e for e in J if e!=b]
    e81 = all(b not in S.P(s,Ja) and a not in S.P(s,Jb) for s in (k,kp))
    e82 = any(not (S.P(s,Ja) & S.P(s,Jb)) for s in (k,kp))
    if not e81: fail1+=1
    if not e82: fail2+=1
print("structures with kk'|{tau,a,b}:",deg3," meeting E8 hypothesis:",hyp," E8-1 fails:",fail1," E8-2 fails:",fail2)
# also: is the hypothesis 'not deg 3 in N-a, N-b' needed? count E8 failures without it
f=0;n=0
for S in S8:
    if not S.shadow(k,kp,{tau,a,b},N): continue
    n+=1
    Ja=[e for e in J if e!=a]; Jb=[e for e in J if e!=b]
    if not (all(b not in S.P(s,Ja) and a not in S.P(s,Jb) for s in (k,kp)) and any(not (S.P(s,Ja) & S.P(s,Jb)) for s in (k,kp))): f+=1
print("without the 'not degree 3' hypothesis: conclusion fails in",f,"of",n)
