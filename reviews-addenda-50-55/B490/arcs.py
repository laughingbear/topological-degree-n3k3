# t_x free: hub arcs can number |X|*(number of pieces) although (DIR) holds and the hubs are flat. exact
import sys;from mono import *
k,m=int(sys.argv[1]),int(sys.argv[2])
P=[(F(1),F(-2*j),F(j*j)) for j in range(-k,k+1) if j%2==0];Q=[(F(1),F(-2*j),F(j*j)) for j in range(-k,k+1) if j%2]   # x - tangent of y^2
S=[F(2*i-m+1,2*m) for i in range(m)];X=[((1-s/2)/(1+s/2),(F(0),F(0),s*s/4/(1+s/2))) for s in S]
W=trace(P,Q,X,F(-k)+F(1,7),F(k)-F(1,7));print('sizes',len(P),len(Q),len(X),'arcs',1+sum(1 for w in W if w[3] and w[3][0]==2),' (2k)(m-1)=',2*k*(m-1),'lemma checks',check(P,Q,X,W,False))
