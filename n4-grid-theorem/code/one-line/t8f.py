import random
from fractions import Fraction as F
def rv():
    r=random.random()
    if r<.4: return F(random.randint(1,30),random.choice((1,7)))
    return F(random.choice((2,10)))**random.randint(-5,7)*random.randint(1,5)
def m(pos,j,k,u): tt,b,be,c,ga=pos; return (b[j]-c[k]*u)/(be[j]+ga[k])
