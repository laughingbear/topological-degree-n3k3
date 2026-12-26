import sys
for l in open('ls.log'):
    a,b=l.split(':');m=int(a.split()[1])
    if m in (9,12,16,24):
        S=set(tuple(map(int,x.split(','))) for x in b.split());print(a)
        for k in range(m,0,-1): print(''.join('#' if (j,k) in S else '.' if (j-k)%2==0 else ' ' for j in range(1,m+1)))
