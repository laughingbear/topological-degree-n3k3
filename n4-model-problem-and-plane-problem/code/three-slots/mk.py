# writes the spec files
import sys
def w(n,mode,nA,nB,nX,S,M,hm,sb):
    open('spec/'+n,'w').write(f'{mode} {nA} {nB} {nX} {S} {len(M)}\n'+'\n'.join(' '.join(map(str,m)) for m in M)+f'\n{hm} {sb}\n')
import os;os.makedirs('spec',exist_ok=True)
A=[(a,(k-a)%3,k,k) for k in range(3) for a in range(3)]         # one hub per slot
B=[(a,(k-a)%3,3*k+a,k) for k in range(3) for a in range(3)]     # own hub for each member
B2=[(0,2,0,0),(1,0,1,0),(2,1,2,0),(0,1,3,1),(1,2,4,1),(2,0,5,1)] # the known two-slot example, straight
F2=[(0,2,0,0),(1,1,1,0),(2,0,2,0),(0,1,3,1),(1,0,4,1),(2,2,5,1)] # the known two-slot example, bent
alt=[(i,i,i%2,i) for i in range(4)]                              # hubs x y x y: impossible (P987: at most 2n-1 arcs)
for m,l in ((0,'S'),(1,'B')):
    w('A_'+l,m,3,3,3,3,A,9,1)
    w('A2_'+l,m,3,3,2,2,A[:6],9,0)
    for h in (2,3,4,9): w(f'O{h}_'+l,m,3,3,9,3,B,h,0)
    w('ex_'+l,m,3,3,6,2,B2 if m==0 else F2,9,0)
    w('alt4_'+l,m,4,4,2,4,alt,9,0)
    w('alt3_'+l,m,3,3,2,3,alt[:3],9,0)
