from run import *
no=lambda *x:tuple(a for a in ALL if a not in x)
go(5,5,no('J')); go(3,6); go(3,8); go(3,10); go(4,5,no('K'),'minisat22')
for f in ((0,),(1,),(2,),(3,),(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)): go(4,5,no('K'),forms=f)
