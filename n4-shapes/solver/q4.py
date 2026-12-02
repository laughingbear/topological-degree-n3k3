import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # bundle folder (works with python3 -I)
import sys
from lin import *
V=int(sys.argv[1]); b=(V-3)//2
y,x,z1,z2=0,1,3,-2; U=[y,x,z1,z2]; Z=[z1,z2]
W1=range(0,5); W2=range(-3,2)
Qy=[(1,y,N,1) for N in ([],[x],Z,[x]+Z)]
Qx=[(1,x,N,1) for N in ([],[y],Z,[y]+Z)]
B1=[(2,z1,[z2],1),(2,z1,[y,x],1)]
B2=[(2,z2,[],1),(2,z2,[y,x,z1],1)]
for nm,T in [('Qy',Qy),('Qx',Qx),('2B3',B1),('2B-2',B2),('4S',Qy+Qx+B1+B2)]:
    print(V,nm,'pattern max',maxcomb(V,T,lo=-60,hi=60),' | +R(W1,W2):',maxcomb(V,T,radon=(W1,W2),lo=-60,hi=60),flush=True)
print('targets: 4(4b-6)=',4*(4*b-6),' 4(4b-5)=',4*(4*b-5))
