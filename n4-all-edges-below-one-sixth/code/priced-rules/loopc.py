def canon(Q):
    """same part up to turning, reversal, exchange of the ends"""
    best=None;n=Q.n
    for m in range(2):
        for r in range(n):
            f=lambda c:((c if not m else -c)+r)%n
            for sw in (0,1):
                e=lambda s:s if not sw else 'pq'['qp'.index(s)]
                T=tuple(sorted(tuple(sorted(f(c) for c in t)) for t in Q.tets)); O=[]
                for o in Q.objs:
                    if o[0]=='S': O.append('S%s'%sorted(map(f,o[1])))
                    else: O.append('%s%s%s%s'%(o[0],e(o[1]),sorted(map(f,o[2])),(o[3] if o[3][0]!='1' else '1:%d'%f(int(o[3][2:]))) if o[0]=='T' else ''))
                k=(T,tuple(sorted(O)))
                if best is None or k<best: best=k
    return best
