from lib import *;from gen import *;import sys,time
# patterns with positive count n^(v-e): glue t copies along roots
TRI=[('p1','p2','x'),('p2','p3','y'),('p1','p3','z')]
C9=[('p1','p2','x'),('p2','p3','y'),('p1','p3','z'),('s','q','x'),('q','r','y')]        # half of the core on 15 points, roots z,s,r
S13=[('u1','u2','v3'),('u1','u3','v2'),('u2','u3','V1'),('u3','v1','U2'),('U2','v3','U1'),('U1','u3','V2'),('u1','U2','V3'),('u2','v1','U3'),('u1','U3','W2')]
def glue(Q,R,t):
    return [tuple(p if p in R else p+'_%d'%i for p in m) for i in range(t) for m in Q]
def num(E):
    P=sorted({p for m in E for p in m});return len(P),[tuple(P.index(p) for p in m) for m in E],P
def rank(E):   # least number of points that generate all (two points of a member give the third)
    v,E,_=num(E)
    for k in range(1,v+1):
        for s in I.combinations(range(v),k):
            c=set(s);ch=1
            while ch:
                ch=0
                for m in E:
                    if len(c&set(m))==2:c|=set(m);ch=1
            if len(c)==v:return k
def merge(E,a,b):   # identify b with a, close under linearity; None if a member degenerates
    E=[tuple(a if p==b else p for p in m) for m in E]
    while 1:
        E=list(dict.fromkeys(tuple(sorted(m)) for m in E))
        if any(len(set(m))<3 for m in E):return None
        for m,n in I.combinations(E,2):
            s=set(m)&set(n)
            if len(s)==2:
                x,=set(m)-s;y,=set(n)-s;E=[tuple(x if p==y else p for p in k) for k in E];break
        else:return E
def countok(Q,R):   # gluing lemma: every accidental coincidence between two copies lowers the count
    f=len({p for m in Q for p in m})-len(Q);E=glue(Q,R,2);P=sorted({p for m in Q for p in m if p not in R});tgt=2*f-len(R);bad=[]
    for a in P:
        for b in P:
            M=merge(E,a+'_0',b+'_1')
            if M is not None and rank(M)>=tgt:bad.append((a,b))
    return f,tgt,bad
if __name__=='__main__':
    for nm,Q,R,ts in (('triangle, 2 private roots',TRI,('x','y'),(2,4,8,12)),('triangle, 3 private?',TRI,('x',),(4,8)),('core15 half, roots z s r',C9,('z','s','r'),(2,3,4,6)),('Solymosi 13 points 9 members',S13,(),(1,2,3)),('Solymosi13, 3 private roots',S13,('v2','V1','W2'),(2,3)),('Solymosi13, other private roots',S13,('V1','V2','V3'),(2,3)),('Solymosi13 roots V3 W2 V2',S13,('V3','W2','V2'),(2,3))):
        E=glue(Q,R,1);print(nm,'v-e',num(E)[0]-len(E),'rank',rank(E),'3-partite',threecol(num(E)[1]) is not None,'count check',countok(Q,R) if len(Q)<9 else '-',flush=True)
        for t in ts:
            v,E,P=num(glue(Q,R,t));R5,m=realise(v,E,seed=t,sec=40);print('   t',t,'v',v,'e',len(E),'2-core',len(core2(E)),bool(R5),m,flush=True)
