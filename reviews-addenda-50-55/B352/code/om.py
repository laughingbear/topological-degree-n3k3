from tr import *
import sys
w=sys.argv[1]
if w=='a': solve(Track(4,3,omit=[(0,0,0)]))
if w=='b': solve(Track(4,3,omit=[(3,5,2)]))
if w=='np': solve(Track(4,3,plus=False))
if w=='any':
    for m in [(k,k+x,x) for k in range(4) for x in range(3)]:
        print('omit',m); solve(Track(4,3,omit=[m]))
