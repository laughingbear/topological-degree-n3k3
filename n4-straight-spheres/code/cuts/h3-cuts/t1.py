from lib import *
import sys
for m in (2,3,4,5):
    for fl in ('outer','mid'):
        K=build(m,fl); T=Test(K['V'],K['F']); N=K['N']
        print(m,fl,checksphere(K),'whole',T.betti(K['V']),end=' ')
        A,B,C,O=K['A'],K['B'],K['C'],K['O']
        print('A',T.good(A),'B',T.good(B),'B+o',T.good(B+[O]),'C',T.good(C),'AB',T.good(A+B+[O]))
        # pencil, sectors A | C | B
        r=[]
        r.append(all(T.good(C+A[:i]) for i in range(N+1)))
        r.append(all(T.good(C+A[i:]) for i in range(N)))
        r.append(all(T.good(C+B[:i]) for i in range(N+1)))
        r.append(all(T.good(C+B[i:]) for i in range(N)))
        print('   C+A up, down; C+B up, down',r)
        # plane system: which sets A<=i, B<=j, C<k are good on both sides without o
        bad=0;tab={}
        for i in range(N+1):
            for j in range(N+1):
                ok=[k for k in range(m+2) if (i+j+k==0 or T.good(A[:i]+B[:j]+C[:k])) and (i+j+k==2*N+m+1 or T.good(A[i:]+B[j:]+C[k:]))]
                tab[i,j]=ok
        if m<=4:
            for i in range(N+1): print('  ',i,[''.join(map(str,tab[i,j])) for j in range(N+1)])
