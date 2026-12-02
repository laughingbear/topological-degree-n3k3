import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # own folder (python3 -I)
# which (V, l, k) does "per-piece bounds + Theorem-Q coupling (2 per far vertex)" prove?  4S <= Sum - 2k, need <= 2h(V-2-h) + 3
import math, sys
def bounds(V,l,k):
    n=V-4
    Qe=2*math.ceil((l-2)/2)+2*(n-l+2-2*k)+2*k
    Qi=[]
    for j in range(2,l):
        inner=max(0,l-j-2)+max(0,j-3)
        Qi.append(n+1-k-inner if k>=1 else 2*math.ceil((n-inner)/2))
    return 2*Qe+sum(Qi)+2*k*(n+1-k)-2*k
def provable(V,l,k):
    n=V-4; h=l+k; return bounds(V,l,k) <= 2*h*(V-2-h)+3
if __name__=='__main__':
    for V in range(9,int(sys.argv[1])+1,2):
        n=V-4; b=(V-3)//2; bad=[]
        tot=0
        for l in range(2,b+2):
            for k in range(0,b+2-l):
                if k and 2*k-1 > V-l-6: continue
                tot+=1
                if not provable(V,l,k): bad.append((l,k))
        print(f'V={V} b={b}: cases {tot}, not provable {len(bad)}: {bad[:14]}')
