# P324: block maxima from the pentagon chain with the staircase's own start.  Block = cell (1,2,3,4) [column (3,4)] + rows 1,2 of
# column (4,5) + k full columns (5,6),(6,7),...  The first two live inside the state s = chirotope on {0,1,2,3,4,5}; then k chain steps.
import numpy as np, itertools, os
here=os.path.dirname(os.path.abspath(__file__)); src=open(os.path.join(here,'..','n4-pentagon-chain','code','c6_chain_own.py')).read()
exec(src[:src.index("# chain on (state, beta)")].replace("\\{","{"))
NEG=-10**6; Pm=W.max(-1).astype(np.int64); Pm[Pm==-9]=NEG
X=bits[states]                                           # NS x 15, chi of sorted 4-sets of {0..4,5}
def chi(t):                                              # chi(t) for an ordered 4-tuple of labels in 0..5 (5 = the point J)
    return X[:, ix6[tuple(sorted(t))]] * perm_sign(t)
def sink(cell):                                          # signed sink of a cell seen from 0: chi(cell)=g, each in-place replacement by 0 gives -g
    g=chi(cell); ok=np.ones(NS,bool)
    for a in range(4):
        r=list(cell); r[a]=0; ok&=(chi(tuple(r))==-g)
    return np.where(ok,g,0)
g0 = sink((1,2,3,4)) + sink((1,2,4,5)) + sink((2,3,4,5))  # column (3,4) row 1; column (4,5) rows 1,2
print('start gains g(s): ',dict(zip(*[x.tolist() for x in np.unique(g0,return_counts=True)])))
def mp(v,Mx):
    out=np.full(Mx.shape[1],NEG,np.int64)
    for lo in range(0,Mx.shape[0],512): out=np.maximum(out,(v[lo:lo+512,None]+Mx[lo:lo+512]).max(0))
    return np.maximum(out,NEG)
f=g0.astype(np.int64); L=[]
for k in range(1,41): f=mp(f,Pm); L.append(int(f.max()))
print('block max, k = 1..40:',L); print('block max - k:',[L[k-1]-k for k in range(1,41)])
print('law k+1+[k odd] holds for k<=40:', all(L[k-1]==k+1+(k%2) for k in range(1,41)))
