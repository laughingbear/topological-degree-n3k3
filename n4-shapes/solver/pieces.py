import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # own folder (python3 -I)
# per-piece pattern maxima of the 4-ordering sum for a block K = (y_1..y_l) and far singletons Z:
#  Q_j := sum_c [ w_{y_j}(C^(Z^c u L_j)) + w_{y_j}(C^(Z^c u R_j)) ],  L_j = {y_1..y_{j-1}}, R_j = {y_{j+1}..y_l};  B_z as in Theorem Q.
import sys
from lin import *
def pieces(K,Z):
    P={}
    for j,y in enumerate(K):
        L=K[:j]; R=K[j+1:]
        P[f'Q{j+1}']=[(1,y,list(L),1),(1,y,list(R),1),(1,y,list(L)+list(Z),1),(1,y,list(R)+list(Z),1)]
    for i,z in enumerate(Z):
        after=Z[i+1:]; P[f'B{z}']=[(1,z,list(after),1),(1,z,[u for u in K+Z if u!=z and u not in after],1)]
    return P
if __name__=='__main__':
    for V,K,Z in [(11,[0,1,2],[]),(13,[0,1,2],[]),(13,[0,1,2,3],[]),(13,[0,1,2],[6]),(13,[0,1,2,3],[8]),(15,[0,1,2],[6,10]),(15,[0,1,2,3],[8]),(15,[0,1,2,3,4],[9])]:
        h=len(K)+len(Z); P=pieces(K,Z); out={k:maxcomb(V,T,lo=-100,hi=100) for k,T in P.items()}
        tot=sum(out[k]*(2 if k[0]=='B' else 1) for k in out)
        print(f'V={V} K={K} Z={Z}: piece maxima {out}; sum of maxima (with 2B) = {tot}; 4q = 2h(V-2-h) = {2*h*(V-2-h)}', flush=True)
