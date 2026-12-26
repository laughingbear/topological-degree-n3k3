import pickle,sat,itertools
from brute import sides
free=pickle.load(open('ten.pkl','rb'))
def order(S,Fq,Fp,k):  # (a,b,c,d) with ac a side of the q-fan
    s=sorted(S); q={x for t in Fq for x in sides(t)}
    return tuple(s) if (s[0],s[2]) in q else tuple(s[1:]+s[:1])
def star2pat(f,k,i=0):
    Fp,Fq,T4,x,y=f[:5]; ob=[]
    for s,F,K in (('p',Fp,x),('q',Fq,y)):
        for t in F:
            N=K[1][t]; ob.append(('T',s,t,'5' if not N else 'X' if len(N)==3 else '1:%d'%(set.intersection(*[set(e) for e in N]).pop())))
            if t in K[2]:
                m=[c for c in t if sum((c-u)%k in(1,k-1) for u in t)==2]
                if m: c=m[0]; ob.append(('M',s,(c,)+tuple(u for u in t if u!=c)))
                else: ob.append(('H',s,t))
    for a in range(k): ob.append(('S',(a,(a+1)%k)))
    return sat.Pattern(i,k,[order(S,Fq,Fp,k) for S in T4],ob)
if __name__=='__main__':
    for i,f in enumerate(free):
        M=sat.Model(star2pat(f,10,i),False,True); print(i,M.run(60),len(M.learned),'%.1f'%M.time,flush=True)
        if i>=11: break
