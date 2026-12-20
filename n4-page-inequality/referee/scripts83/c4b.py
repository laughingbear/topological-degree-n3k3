"""C4(iv): (a) local infeasibility when a_k=b_k and det(v_{k-1},v_k,v_{k+1},v_{k+2})<0; (b) the stored u on H14."""
import sys, json, random; sys.path.insert(0,'/home/claude/review83/rev')
from mylib import *
r=random.Random(5); R=10**6
res={}
for trial in range(160):
    H=[tuple(r.randint(-R,R) for _ in range(4)) for _ in range(4)]   # v_{k-1},v_k,v_{k+1},v_{k+2}
    q=tuple(r.randint(-R,R) for _ in range(4))
    vm,vk,vk1,vp=H
    D=lambda y:D4(vk,q,vk1,y); a=sgn(D(vm)); b=sgn(D(vp))
    if a!=b: continue
    g=sgn(D4(vm,vk,vk1,vp))
    feas=0; tried=0
    while tried<400:
        uk=tuple(r.randint(-R,R) for _ in range(4)); uk1=tuple(r.randint(-R,R) for _ in range(4))
        if not (D4(vm,vk,vk1,uk)>0 and sgn(D(uk))==a and D4(vk,vk1,vp,uk1)>0 and sgn(D(uk1))==-b): continue
        tried+=1; feas+= D4(vk,vk1,uk,uk1)<0
    res.setdefault((a,g),[0,0]); res[(a,g)][0]+=1; res[(a,g)][1]+= feas>0
print('(a=b, sgn det(v_{k-1..k+2})): [#configs, #configs where some sample satisfies all local C4(iv) conditions]')
for kk in sorted(res): print(kk,res[kk])
# (b) stored instance
base='/home/claude/review83/'
d=json.load(open(base+'p602/cable14.json')); H=[tuple(p) for p in d['H14']]; u=[tuple(p) for p in d['u']]; n=len(H)
V=lambda i:H[i%n]; U=lambda i:u[i%n]
okT=all(D4(V(k-1),V(k),V(k+1),U(k))>0 for k in range(n)); okP=all(D4(V(k),V(k+1),U(k),U(k+1))<0 for k in range(n))
print('stored u: T_k(u_k)>0 all k:',okT,' det(v_k,v_{k+1},u_k,u_{k+1})<0 all k:',okP)
good=0; words=[]
for k in range(n):
    cells=[w for w in tip_pages(H,k) if Pk(H,k,w)==0]
    ok=[w for w in cells if sgn(D4(V(k),w,V(k+1),U(k)))==ab(H,k,w)[0] and sgn(D4(V(k),w,V(k+1),U(k+1)))!=ab(H,k,w)[1]]
    words.append(sorted(set(ab(H,k,w) for w in cells)))
    good+= bool(ok)
print('tips with a P=0 page on which the stored u meets the sign conditions:',good,'/',n)
print('(a,b) available on P=0 pages per tip:',words)
print('det(v_{k-1},v_k,v_{k+1},v_{k+2}) signs:',[sgn(D4(V(k-1),V(k),V(k+1),V(k+2))) for k in range(n)])
