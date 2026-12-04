
LOG=open('hp3review/logs/A6_A7_checks.log','w')
def P(*a):
    s=' '.join(str(x) for x in a); print(s,flush=True); LOG.write(s+'\n'); LOG.flush()
BUNDLE='/home/claude/hp3/bundle/logs/'
dec=json.load(open(BUNDLE+'cross_oneorder_decomp.json')); small=[frozenset(s) for s in dec['small']]
G1=sorted({lab(t) for t in K1}); assert len(G1)==28
def terms_of(labels): return [byl[l] for l in labels]
cache={}
def mxs(labels):
    k=frozenset(labels)
    if k not in cache:
        T=terms_of(sorted(k)); pm=mx(T,'pat',len(T)); rm=mx(T,'RGP',pm); cache[k]=(rm,pm)
    return cache[k]
# (a) the author's 36 "deletion-minimal" sets: maxima, and are they minimal (does every proper subset obtained by one deletion lose the loss)?
l3=[frozenset(s) for s,_ in json.load(open('hp3review/logs/A6_small_lossy.json'))['size3']]
t0=time.time(); nonmin=[]; wrong=[]
for s in small:
    rm,pm=mxs(s)
    if pm-rm<1: wrong.append(sorted(s))
    sub_lossy=[sorted(s-{g}) for g in s if (lambda a: a[1]-a[0]>=1)(mxs(s-{g}))]
    has3=[sorted(q) for q in l3 if q<s]
    if sub_lossy or has3: nonmin.append((sorted(s),len(sub_lossy),has3))
P(f'author\'s 36 small sets: all lossy: {not wrong}; NOT minimal (a single deletion keeps a loss): {len(nonmin)} of {len(small)} [{time.time()-t0:.0f}s]')
for n_ in nonmin: P('    not minimal:',n_[0],'| lossy after one deletion:',n_[1],'| contains lossy 3-set:',n_[2])
five=frozenset(['w:0','w:19','w:20','y:10','y:8']); P('A5 five-slot set',sorted(five),'(R+GP max, pattern max) =',mxs(five),'; subsets:',{str(sorted(five-{g})):mxs(five-{g}) for g in five})
# (b) A7(ii): pairs of disjoint sets among the 36: max(a)+max(b)+max(rest)
t0=time.time(); best=[]
for i,a in enumerate(small):
    for b_ in small[i+1:]:
        if a&b_: continue
        rest=frozenset(G1)-a-b_; best.append((mxs(a)[0]+mxs(b_)[0]+mxs(rest)[0],sorted(a),sorted(b_),mxs(rest)))
best.sort(); P(f'A7(ii): disjoint pairs among the 36 sets: {len(best)}; smallest total max(a)+max(b)+max(rest) = {best[0][0]} (author: 14); distribution',dict(__import__("collections").Counter(t[0] for t in best)),f'[{time.time()-t0:.0f}s]')
P('    best:',best[0])
# (c) A7(iii): pattern level, ordering sum >= K with every one of the 36 sets below its pattern maximum
def all_below(K,sets,solver='cadical195'):
    return ask(K1,K,'pat',solver=solver,extra=[(terms_of(sorted(s)),'le',mxs(s)[1]-1) for s in sets])
for K in (12,11):
    P(f'A7(iii): pattern with ordering sum >= {K} and all 36 sets below their pattern maxima:',{sv:('possible' if all_below(K,small,sv) else 'IMPOSSIBLE') for sv in ('cadical195','glucose4')})
forced11=[sorted(s) for s in small if not all_below(11,[s])]; forced12=[sorted(s) for s in small if not all_below(12,[s])]
P('A7(iii): sets forced to their pattern maximum by sum >= 11:',forced11,'; by sum = 12:',forced12)
P('         same question for the three lossy 3-sets, sum = 12:',[(sorted(s),'forced' if not all_below(12,[s]) else 'not forced') for s in l3],'; all three below max at sum 12:', 'possible' if all_below(12,l3) else 'IMPOSSIBLE')
