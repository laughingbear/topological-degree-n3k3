import pickle,sat,sys,itertools
from tenT import star2pat
def sub(P,nodes):
    T=[P.tets[i] for i in nodes]; cs=sorted({c for t in T for c in t}); mp={c:i for i,c in enumerate(cs)}
    from collections import Counter
    faces=Counter(f for t in T for f in map(frozenset,itertools.combinations(t,3)))
    allf=Counter(f for t in P.tets for f in map(frozenset,itertools.combinations(t,3)))
    ob=[]
    for o in P.objs:
        if o[0]=='S':
            if all(c in mp for c in o[1]) and any(set(o[1])<=set(t) for t in T): ob.append(('S',tuple(mp[c] for c in o[1])))
        elif frozenset(o[2]) in faces: ob.append((o[0],o[1],tuple(mp[c] for c in o[2]))+((o[3] if o[3][0]!='1' else '1:%d'%mp[int(o[3][2:])],) if o[0]=='T' else ()))
    return sat.Pattern(0,len(cs),[tuple(mp[c] for c in t) for t in T],ob)
def imp(P,par=False):
    if not [o for o in P.objs if o[0]!='S']: return False
    return sat.Model(P,par,True).run(60)=='IMPOSSIBLE'
def conn(P,ns):
    ns=list(ns);seen={ns[0]};st=[ns[0]]
    while st:
        i=st.pop()
        for j in ns:
            if j not in seen and len(set(P.tets[i])&set(P.tets[j]))==3: seen.add(j);st.append(j)
    return len(seen)==len(ns)
def shrink(P,par=False):
    n=len(P.tets)
    for r in range(1,n+1):
        for ns in itertools.combinations(range(n),r):
            if conn(P,ns):
                Q=sub(P,ns)
                if imp(Q,par):
                    ob=Q.objs;i=0
                    while i<len(ob):
                        o=ob[i]
                        if o[0]=='T' and o[3]!='*':
                            t=ob[:i]+[o[:3]+('*',)]+ob[i+1:]
                            if imp(sat.Pattern(0,Q.n,Q.tets,t),par): ob=t
                        t=ob[:i]+ob[i+1:]
                        if imp(sat.Pattern(0,Q.n,Q.tets,t),par): ob=t
                        else: i+=1
                    return sat.Pattern(0,Q.n,Q.tets,ob)
if __name__=='__main__':
    free=pickle.load(open('ten.pkl','rb')); seen=[]
    for i,f in enumerate(free[:int(sys.argv[1])]):
        Q=shrink(star2pat(f,10)); print(i,Q.n,Q.tets,Q.objs,flush=True)
