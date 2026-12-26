import pickle,json
VAR,g,m,LM,LG=pickle.load(open('../out/core10.pkl','rb')); inv={v:S for S,v in VAR.items()}
used=sorted({abs(l) for c in g+m for l in c}); num={v:i+1 for i,v in enumerate(used)}
name=lambda S:'['+' '.join(S)+']'
with open('../files/variables.txt','w') as f:
    f.write('# number: variable is true when the determinant of the four rays, in this order, is > 0\n')
    for v in used: f.write('%d %s\n'%(num[v],' '.join(inv[v])))
with open('../files/sign_rules.txt','w') as f:
    f.write('# a b | c d e f : [a b c d][a b e f] - [a b c e][a b d f] + [a b c f][a b d e] = 0, so the three terms are not all >= 0 (not all <= 0) unless all are 0\n')
    for t in sorted(set(LG.values())): f.write('%s %s | %s %s %s %s\n'%t)
with open('../files/member_rules.txt','w') as f:
    f.write('# number | six rays E | parts: sign, left-out ray s, member m : D = sign * D^s is >= 0 on the rays of E outside m | premises: signs of determinants.\n# If all premises hold, the named members are not all members. Rays p=(a,b,1,0) q=(c,-d,0,1) x=(0,0,1,t) e1..e4 unit vectors.\n')
    for i,c in enumerate(sorted(m,key=lambda c:(len(LM[c][2]),len(c),c))):
        E,w,ms=LM[c]
        f.write('%d | %s | %s | %s\n'%(i+1,' '.join(E),' ; '.join('%s %s (%s)'%('+' if s>0 else '-',a,' '.join(mm)) for (a,s),mm in zip(w,ms)),' , '.join(name(inv[abs(l)])+(' < 0' if l>0 else ' > 0') for l in c)))
with open('../files/track43_small.cnf','w') as f:
    f.write('c 4 x 3 track without (p0,q0,x0),(p3,q5,x2); first %d sign clauses, then %d member clauses\np cnf %d %d\n'%(len(g),len(m),len(used),len(g)+len(m)))
    for c in g+m: f.write(' '.join(str(num[abs(l)]*(1 if l>0 else -1)) for l in c)+' 0\n')
