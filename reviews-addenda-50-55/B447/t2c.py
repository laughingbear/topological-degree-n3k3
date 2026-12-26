from t2 import *
import random
# controls: one step only, no E
S=Sys(W[:4]);solve('step 1 only, classes %d'%S.n,S.n,[S.G()|S.F()|S.C()])
S=Sys(W[4:]);solve('step 2 only, classes %d'%S.n,S.n,[S.G()|S.F()|S.C()])
S=Sys(None);solve('no E, classes %d'%S.n,S.n,[S.G()|S.F()|S.C()])
S=Sys(W[:7]);solve('seven windows',S.n,[S.G()|S.F()|S.C()])
