# t1_gl.py -- numerical attack on the Gluing Lemma with the referee's encoder (RC2 MaxSAT), cross-checked against the bundle's tp.py.
# For each (V, pieces): LHS = max_{T(U)} S_U (ordering piece by piece), RHS' = sum_i max_{T'(A_i)} S_{A_i}, RHS = sum_i max_{T(A_i)} S_{A_i} (plain, NOT claimed).
# On the maximiser chi of the LHS: (i) S_U(chi) == sum_i S_{A_i}(chi^{D_i}) by explicit evaluation; (ii) chi^{D_i} satisfies every clause of T'(A_i);
# (iv) per piece: max over chi in T(U) of the piece's twisted sum (must be <= max_{T'}(A_i)).
# (iii) chi^{D_i} satisfies T''(A_i; D_i). Usage: python3 t1_gl.py bundle_dir out.jsonl "V:a,b|c,d|..." ...   (a spec ending in "!" = hypothesis deliberately violated)
import sys, os, json, time, copy, importlib.util
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ref_enc as RE
MAXI = RE.maximise if os.environ.get('RC2') == '1' else RE.maximise2   # RC2=1: core-guided MaxSAT (slow for V >= 15); default: totalizer descent, CaDiCaL 1.5.3
def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path); m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m); return m
tp = load(os.path.join(sys.argv[1], 'reviewed_base', 'tp.py'), 'tp_base'); out = sys.argv[2]
cache = {}
def mx(V, order, fam, drop=()):
    key = (V, tuple(order), fam, tuple(sorted(drop)))
    if key not in cache:
        E = RE.Ref(V)
        if fam == 'Tp': E.family_Tprime(order)
        else: E.family_T(order, drop=drop)
        cache[key] = MAXI(E, RE.add_slots(E, order))
    return cache[key]
for spec in sys.argv[3:]:
    t0 = time.time(); viol = spec.endswith('!'); s = spec.rstrip('!'); V, ps = s.split(':'); V = int(V)
    pieces = [tuple(int(x) % V for x in p.split(',')) for p in ps.split('|')]; order = tuple(x for p in pieces for x in p)
    Fs = [set((x + d) % V for x in p for d in (-1, 0, 1)) for p in pieces]
    disjoint = all(not (Fs[a] & Fs[b]) for a in range(len(Fs)) for b in range(a))
    lhs, chi = mx(V, order, 'T')
    tpmax = tp.maximum(V, order, 'transfer', start=lhs + 2)[0]      # bundle encoder: lhs+2 and lhs+1 must be UNSAT, lhs SAT
    full = {}
    import itertools
    for S in itertools.combinations(range(V), 4): full[frozenset(S)] = chi.get(frozenset(S), 1)
    assert RE.eval_S(V, order, full) == lhs
    rp = [mx(V, p, 'Tp')[0] for p in pieces]; rt = [mx(V, p, 'T')[0] for p in pieces]
    split = []; satTp = []; satTpp = []; rpp = []
    for i, p in enumerate(pieces):
        D = [x for q in pieces[:i] for x in q]
        chiD = {S: v * (-1 if len(S & set(D)) % 2 else 1) for S, v in full.items()}
        split.append(RE.eval_S(V, p, chiD))
        E = RE.Ref(V); E.family_Tprime(p); satTp.append(RE.satisfies(E, chiD))
        if not (set(D) & Fs[i]):
            E = RE.Ref(V); E.family_T(p, drop=D); satTpp.append(RE.satisfies(E, chiD)); rpp.append(mx(V, p, 'T', D)[0])
        else: satTpp.append(None); rpp.append(None)
    ptw = []
    EU = RE.Ref(V); EU.family_T(order)
    for p in pieces:
        E = copy.deepcopy(EU); ptw.append(MAXI(E, RE.add_slots(E, order, which=set(p)))[0])
    rec = dict(V=V, piece_twisted_max_over_TU=ptw, piecewise_ok=all(a <= b for a, b in zip(ptw, rp)), pieces=pieces, hypothesis_violated=viol, fixed_blocks_disjoint=disjoint, max_T_U=lhs, tp_max_T_U=tpmax, encoders_agree=(lhs == tpmax),
               piece_max_Tprime=rp, piece_max_T=rt, piece_max_Tpp=rpp, sum_Tprime=sum(rp), sum_T=sum(rt), sum_Tpp=(sum(rpp) if None not in rpp else None),
               GL_holds=(lhs <= sum(rp)), GLpp_holds=(None if None in rpp else lhs <= sum(rpp)), plain_T_gluing_holds=(lhs <= sum(rt)),
               split_values=split, split_identity=(sum(split) == lhs), reoriented_satisfies_Tprime=satTp, reoriented_satisfies_Tpp=satTpp,
               each_piece_within_Tprime_max=all(a <= b for a, b in zip(split, rp)), sec=round(time.time() - t0, 1))
    print(json.dumps(rec), flush=True); open(out, 'a').write(json.dumps(rec) + '\n')
