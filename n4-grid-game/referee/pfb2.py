import json, sys, itertools
from fractions import Fraction as Fr
def det3(a,b,c):
    return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
def crossing(g,Q):
    a,b,c,d=[g[i] for i in sorted(Q)]
    co=[det3(b,c,d),-det3(a,c,d),det3(a,b,d),-det3(a,b,c)]
    return all(x>0 for x in co) or all(x<0 for x in co)
def analyse(g,k):
    out=[]
    for s in range(1,k+1):
        for t in range(s+2,k+1):
            a,b=2*s-1,2*t
            T=[a-1,a,a+1,b-1,b,b+1]
            def on(u,v):
                Q=[x for x in T if x not in (T[u],T[v])]; return crossing(g,Q)
            tile=[(2,5),(2,3),(0,5),(0,3)]
            c=sum(on(u,v) for u,v in tile)
            ports={'Xlo':on(0,1),'Xup':on(1,2),'Ylo':on(3,4),'Yup':on(4,5)}
            out.append(((s,t),c,ports))
    return out
for fn in sys.argv[1:]:
    D=json.load(open(fn))
    found=0
    for idx,st in enumerate(D):
        k=st['k']; g=[[Fr(repr(x)) for x in p] for p in st['g']]
        # genericity
        N=len(g); z=sum(det3(g[i],g[j],g[l])==0 for i,j,l in itertools.combinations(range(N),3))
        for (pos,c,ports) in analyse(g,k):
            if c==2 and not any(ports.values()):
                print(fn.split('/')[-1],'index',idx,'V',st['V'],'k',k,'LP(all)',st.get('all'),'block',pos,'zero dets',z); found+=1; break
        if found>=3: break
