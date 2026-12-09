import json, numpy as np, sys
def joindeg(A, B, p):
    tot = 0
    for i in range(len(A)):
        for q in range(len(B)):
            T = np.array([A[i], A[(i + 1) % len(A)], B[q], B[(q + 1) % len(B)]])
            if np.all(np.linalg.solve(T.T, p) > 0): tot += int(np.sign(np.linalg.det(T)))
    return tot
W=json.load(open(sys.argv[1])); rng=np.random.default_rng(7)
for m in sorted(W,key=int):
    A,B=np.array(W[m]['A_R3']),np.array(W[m]['B_R3']); A4,B4=np.array(W[m]['A']),np.array(W[m]['Bprime'])
    A3=np.c_[A,np.ones(len(A))]; A3/=np.linalg.norm(A3,axis=1,keepdims=True); B3=np.c_[B,np.ones(len(B))]; B3/=np.linalg.norm(B3,axis=1,keepdims=True)
    GA=A4@A4.T; GL=A3@A3.T; GB=B4@B4.T; GLB=B3@B3.T; GAB=A4@B4.T; GLAB=A3@(-B3).T
    print(m, 'joindeg(A,Bprime)=lk(A,-Bprime):',[joindeg(A4,B4,rng.standard_normal(4)) for _ in range(3)], ' lifted R3 pair: joindeg(A3,-B3)=lk(A3,B3):',[joindeg(A3,-B3,rng.standard_normal(4)) for _ in range(3)],
          '| Gram diffs (A vs lift A) %.1e (Bprime vs -lift B) %.1e (cross) %.1e'%(abs(GA-GL).max(),abs(GB-GLB).max(),abs(GAB-GLAB).max()))
