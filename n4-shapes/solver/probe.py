import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # own folder (python3 -I)
import sys
from lin import *
from pieces import pieces
V=13; K=[0,1,2]; Z=[]; P=pieces(K,Z)
print('Q1+Q3 max', maxcomb(V,P['Q1']+P['Q3'],lo=-100,hi=100), ' Q1+Q2', maxcomb(V,P['Q1']+P['Q2'],lo=-100,hi=100), ' Q2+Q3', maxcomb(V,P['Q2']+P['Q3'],lo=-100,hi=100))
print('singles', {k:maxcomb(V,T,lo=-100,hi=100) for k,T in P.items()})
