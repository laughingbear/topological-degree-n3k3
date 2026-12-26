# On crossing-free families: apply the case table of the proof with the family's own hubs; N and M must never occur, V,V',W,W' must give real circles (z3, exact)
import sys,itertools,collections
from ex import *
import ex
def run(fn,J,K,mode,limit=400):
    d,mem=load(fn,J,K,mode);C=Conf(d);T=C.t
    B,bad=order(C,mem); assert not bad,(fn,len(bad))
    return table(C,mem,limit)
def table(C,mem,limit=400):
    t={(j,k):h for h,j,k in mem}
    # angle order
    J=sorted({m[1] for m in mem},key=lambda j:C.be[j]); K=sorted({m[2] for m in mem},key=lambda k:C.g[k])
    rP={j:i for i,j in enumerate(J)};rQ={k:i for i,k in enumerate(K)}
    HP=collections.defaultdict(dict);HQ=collections.defaultdict(dict)
    for h,j,k in mem: HP[j][h]=(h,j,k);HQ[k][h]=(h,j,k)
    c=collections.Counter()
    def circ(name,a,b,cc):
        if len({a,b,cc})<3: return
        c[name]+=1
        if c[name]<=limit:
            if not circle(C,a,b,cc): c[name+' FAIL']+=1; print(name,'FAIL',a,b,cc)
    for (p,q),e in t.items():
        for (p1,qq),A in t.items():
            if qq!=q or rP[p1]<=rP[p]: continue
            for q1 in K:
                if rQ[q1]<=rQ[q] or (p,q1) not in t: continue
                Bq=t[p,q1]
                # N : no O needed
                for h in HQ[q1]:
                    for g in HP[p1]:
                        if e<h<=g<Bq and h<A: c['N2 VIOLATED']+=1
                        if Bq<g<=h<e and A<h: c['N1 VIOLATED']+=1
                if (e<A and e<Bq) or (e>A and e>Bq): c['same side']+=1
                if (p1,q1) not in t: continue
                O=t[p1,q1]; inn=(e,p,q); out=(O,p1,q1)
                if A<O<e<Bq:
                    for a in HP[p1]:
                        if e<a<Bq: circ('V',out,inn,HP[p1][a])
                if A<e<O<Bq:
                    for h in HQ[q1]:
                        if A<h<e: circ("V'",HQ[q1][h],inn,out)
                if Bq<e<O<A:
                    for a in HP[p1]:
                        if Bq<a<e: circ('W',HP[p1][a],inn,out)
                if Bq<O<e<A:
                    for h in HQ[q1]:
                        if e<h<A: circ("W'",out,inn,HQ[q1][h])
    # M : rows/columns
    for p,p1 in itertools.permutations(J,2):
        for q,q1 in itertools.permutations(K,2):
            if not all(x in t for x in [(p,q),(p,q1),(p1,q),(p1,q1)]): continue
            e,Bq,A,O=t[p,q],t[p,q1],t[p1,q],t[p1,q1]
            if e<Bq and O<A:
                for q2 in K:
                    if rQ[q2]>max(rQ[q],rQ[q1]):
                        c['M col tested']+=1
                        if any(e<h<Bq for h in HQ[q2]) and any(O<h<A for h in HQ[q2]): c['M col VIOLATED']+=1
            if e<A and O<Bq:
                for p2 in J:
                    if rP[p2]>max(rP[p],rP[p1]):
                        c['M row tested']+=1
                        if any(e<h<A for h in HP[p2]) and any(O<h<Bq for h in HP[p2]): c['M row VIOLATED']+=1
    return c
if __name__=='__main__':
    for fn,J,K,m in [('a44.txt',4,4,0),('a55.txt',5,5,0),('b44.txt',4,4,1),('b55a.txt',5,5,1),('b55b.txt',5,5,1)]+[(f's44_{s}.txt',4,4,1) for s in(1,3,4,12,15,17)]:
        print(fn,dict(run(fn,J,K,m)),flush=True)
