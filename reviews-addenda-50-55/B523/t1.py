# renaming, windows, coincidence claim (a) of P926 sec 2, toy properties
import random, itertools, math
random.seed(5)
# renaming
bad=0;n=0;ctrl=0
for M in range(1,7):
  for m in range(M,4*M+4):
    for j0 in range(-3*m,3*m):
      for d in [x for x in range(-m,m+1) if x]:
        rows=[j0+d*j for j in range(1,M+1)]
        if min(rows)<1 or max(rows)>m: continue
        for k0 in range(-3*m,3*m) if m<8 else random.sample(range(-3*m,3*m),12):
          cols=[k0+d*k for k in range(1,M+1)]
          if min(cols)<1 or max(cols)>m: continue
          n+=1
          hub={}
          ok=True
          for j in range(1,M+1):
            for k in range(1,M+1):
              h=rows[j-1]-cols[k-1]
              if hub.setdefault(j-k,h)!=h: ok=False
              if abs(h)>m-1: ok=False
          if len(hub)!=2*M-1 or len(set(hub.values()))!=2*M-1 or len(set(rows))!=M or len(set(cols))!=M: ok=False
          if not ok: bad+=1
          # control: different steps in rows and columns break the renaming
          if M>1:
            hub2={}
            for j in range(1,M+1):
              for k in range(1,M+1):
                hub2.setdefault(j-k,set()).add(j0+d*j-(k0+(d+1)*k))
            ctrl+= any(len(s)>1 for s in hub2.values())
print("renaming placements",n,"bad",bad,"control (unequal steps) breaks in",ctrl)
# windows
bad=0;n=0
for m in range(1,41):
  for M in range(1,45):
    q=-(-m//M)
    if m>=M: st=[min(1+M*i,m-M+1) for i in range(q)]
    else: st=[1]
    cov=set(x for s in st for x in range(s,s+M) )
    n+=1
    if not set(range(1,m+1))<=cov or len(st)!=q or (m>=M and (min(cov)<1 or max(cov)>m)): bad+=1
print("window covers",n,"bad",bad)
# (a) coincidences
def mem(j,k): return (('a',j-k),('b',j),('c',k))
def claim(M,I):
  # points used: |i|<=I-1, rows, cols 1..I ; M grid. every coincidence -> degenerate member or two members sharing 2 points
  pts=[('a',i) for i in range(-I+1,I)]+[('b',j) for j in range(1,I+1)]+[('c',k) for k in range(1,I+1)]
  mm=[mem(j,k) for j in range(1,M+1) for k in range(1,M+1)]
  fails=[]
  for p,q in itertools.combinations(pts,2):
    f=lambda x:p if x==q else x
    im=[frozenset(map(f,t)) for t in mm]
    if any(len(s)<3 for s in im): continue
    seen=set();hit=False
    for s in im:
      for e in itertools.combinations(sorted(s),2):
        if e in seen: hit=True
        seen.add(e)
    if not hit: fails.append((p,q))
  return fails
for m in range(2,8): print("m",m,"M=2m-1 failures",len(claim(2*m-1,m)),"| control, full M grid all 4M-1 points, M=",m,":",len(claim(m,m)),claim(m,m)[:3])
