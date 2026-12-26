from fractions import Fraction as F
import itertools as it
o=lambda a,b,c:(b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
def run(A):
    q=F(1,64); P=[];S=[];D=[];ix={}
    def add(n,x,y,s,d): ix[n]=len(P);P.append((x,y));S.append(s);D.append(d)
    for a in range(1,A+1): add(('X',a),-F(1,16**a),-F(1,16**(2*a))/1000,F(1,256**a),F(1,4**a))
    for b in range(1,A+4):
        j=A+4-b; add(('Y',b),F(2,16**j),-F(4,16**(2*j))/1000,F(1,256**j),-F(1,4**j))
    add(('Z',1),q**A/100,-1000/q**A,F(0),F(1)); add(('Z',2),F(0),-1000/q**A-1,F(0),F(0)); add(('Z',3),-q**A/100,-1000/q**A,32*q**A,F(-1))
    n=len(P); conv=all(len({o(P[i],P[(i+1)%n],P[k])>0 for k in range(n) if k not in(i,(i+1)%n)})==1 for i in range(n))
    M=[(-12*q**a,('X',a),('Y',A+4-a),('Z',1)) for a in range(1,A+1)]+[(8*q**A,('X',A),('Y',3),('Z',2))]+[(q**a,('X',a),('Y',A+2-a),('Z',3)) for a in range(A-1,0,-1)]
    ok=all(M[i][0]<M[i+1][0] for i in range(len(M)-1)); seen=set()
    for th,*c in M:
        t=[ix[x] for x in c]; h=[S[i]+th*D[i] for i in range(n)]; O=o(P[t[0]],P[t[1]],P[t[2]])
        for k in range(n):
            if k in t: continue
            w=[o(P[k],P[t[1]],P[t[2]])/O,o(P[t[0]],P[k],P[t[2]])/O,o(P[t[0]],P[t[1]],P[k])/O]
            ok&= h[k]>sum(w[i]*h[t[i]] for i in range(3))
        for pr in it.combinations(sorted(t),2): ok&= pr not in seen; seen.add(pr)
    return conv,ok,len(M)
print({A:run(A) for A in (1,2,3,4,5,6,8,12,16)})
