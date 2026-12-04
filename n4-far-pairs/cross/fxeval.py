
# fxeval.py (Fable 12-03): evaluate fans (rad.Enc.fan semantics, side +1) on a full sign vector; slot maps.
import itertools, json
def psign(T):
    T=list(T); s=1
    for i in range(len(T)):
        for j in range(i+1,len(T)):
            if T[i]>T[j]: s=-s
    return s, tuple(sorted(T))
class Chi:
    def __init__(self,V,model):
        self.V=V; var={S:i+1 for i,S in enumerate(itertools.combinations(range(V),4))}
        tv={abs(l):(1 if l>0 else -1) for l in model}; self.s={S:tv[v] for S,v in var.items()}
    def br(self,T,N=()):
        s,S=psign(T); return self.s[S]*s*(-1)**len(set(T)&set(N))
    def fan(self,u,N=()):
        """list of (j, value, p, q, t0, t1): slot (j,j+1) of the fan of u (apex u-1, direction u+1) in chi^(N)"""
        V=self.V; a=(u-1)%V; e=(u+1)%V; out=[]
        for i in range(2,V-2):
            j,j1=(u+i)%V,(u+i+1)%V
            g=tuple(x for x in ((k,(k+1)%V,l,(l+1)%V) for k in range(V) for l in range(k+2,V) if (l+1)%V!=k) if set(x)=={a,u,j,j1})[0]
            lg=self.br(g,N); sub=[self.br(tuple(e if x==g[t] else x for x in g),N) for t in range(4) if g[t]!=u]
            val=1 if (lg==1 and all(s==-1 for s in sub)) else (-1 if (lg==-1 and all(s==1 for s in sub)) else 0)
            out.append((j,val))
        return out
    def w(self,u,N=()): return sum(v for _,v in self.fan(u,N))
    def S(self,order): return sum(self.w(u,order[:i]) for i,u in enumerate(order))
def load(path):
    d=json.load(open(path)); return Chi(d['V'],d['model']), tuple(d['U']), d['O']
