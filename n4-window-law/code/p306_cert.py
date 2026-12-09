# P306: CERTIFICATES for the middle-column statements at one rung (default 2j = 6), all outer combinations (g, g').
# For every pair i < i2 of common free rows (distance >= 2): hypotheses = outer columns full with patterns g, g'; + sinks (i,c1), (i2,c1);
#   form A: rows i+1, i2-1 of the middle column not - sinks;   form W (pairs where A is satisfiable): rows i-1, i2+1 not - sinks.
# Certificate = lemmas l_1..l_k (signs), each proved by contradiction with pure unit propagation from the hypotheses + earlier lemmas,
# then a final propagation conflict; every step lists the relations / facts it uses (deletion-minimal) and its chain.
# Search uses Cadical (fresh, propagate only); every step is then re-derived and minimised with the own propagator below.
import sys, itertools, json, time, random
import p302_patterns as P, p303_farpair as F, p305_outer as O, p306_look as L, p306_min as M
def labelled(R, first, third, i, i2, notneg):
    c0, var, lit, f = F.setup(R); cls = []; seen = set()
    for c in (c0, c0+1, c0+2):
        for six in P.sixes_of(R, c, True):
            for sig in itertools.combinations(sorted(six), 2):
                rest = tuple(x for x in sorted(six) if x not in sig)
                if (sig, rest) in seen: continue
                seen.add((sig, rest))
                for cl in F.gp_cl(lit, sig, rest): cls.append((cl, ('GP', sig, rest)))
    def cell(r, ci): G, subs = F.cellsubs(r, c0 + ci); return lit(G), [lit(x) for x in subs]
    for ci, X in ((0, first), (2, third)):
        for r, s in enumerate(X, 1):
            g, subs = cell(r, ci)
            if s == 1: cls += [([g], ('sink', ci, r))] + [([-x], ('sink', ci, r)) for x in subs]
            else: cls += [([g] + [-x for x in subs], ('nonneg', ci, r)), ([-g] + subs, ('nonpos', ci, r))]
    for r in (i, i2): g, subs = cell(r, 1); cls += [([g], ('sink', 1, r))] + [([-x], ('sink', 1, r)) for x in subs]
    for r in notneg:
        if 1 <= r <= R: g, subs = cell(r, 1); cls.append(([g] + [-x for x in subs], ('nonneg', 1, r)))
    return cls, var, lit, f, c0
def up(cls, units, inv=None, f=None):
    """pure unit propagation, breadth first; returns None or (used label list, chain lines)"""
    allc = cls + [([l], ('given', l)) for l in units]; occ = {}
    for k, (cl, lab) in enumerate(allc):
        for l in cl: occ.setdefault(abs(l), []).append(k)
    val = {}; reason = {}; order = []; conflict = None; cand = set(range(len(allc)))
    while cand and conflict is None:
        new = {}
        for k in sorted(cand):
            cl = allc[k][0]; unk = None; cnt = 0; sat = False
            for l in cl:
                s = val.get(abs(l), 0) * (1 if l > 0 else -1)
                if s == 1: sat = True; break
                if s == 0: cnt += 1; unk = l
            if sat: continue
            if cnt == 0: conflict = k; break
            if cnt == 1 and abs(unk) not in new: new[abs(unk)] = (unk, k)
        if conflict is not None: break
        cand = set()
        for v, (l, k) in new.items():
            val[v] = 1 if l > 0 else -1; reason[v] = k; order.append(v); cand.update(occ[v])
    if conflict is None: return None
    need = set(abs(l) for l in allc[conflict][0]); stack = list(need); usedk = {conflict}
    while stack:
        v = stack.pop(); k = reason[v]; usedk.add(k)
        for l in allc[k][0]:
            if abs(l) not in need: need.add(abs(l)); stack.append(abs(l))
    labs = sorted(set(allc[k][1] for k in usedk), key=str); chain = None
    if inv:
        chain = [f"chi({f(inv[v])}) = {val[v]:+d}   [{allc[reason[v]][1]}]" for v in order if v in need] + [f"CONTRADICTION   [{allc[conflict][1]}]"]
    return labs, chain
def step_core(cls, units, rounds=3):
    r = up(cls, units)
    if r is None: return None
    labs = [l for l in r[0] if l[0] != 'given']; best = None
    for rd in range(rounds):
        cur = list(labs); random.Random(rd).shuffle(cur); n = 0
        while n < len(cur):
            t = set(cur[:n] + cur[n+1:])
            if up([c for c in cls if c[1] in t], units) is not None: cur = cur[:n] + cur[n+1:]
            else: n += 1
        if best is None or len(cur) < len(best): best = cur
    return best
def certify(R, g, g2, i, i2, form):
    FP = O.fulls(R); notneg = [i+1, i2-1] if form == "A" else [i-1, i2+1]
    pb = L.Prob(R, g, g2, i, i2, notneg); best = None
    if not pb.up([])[0]: best = []
    else:
        for cand in (pb.planar, list(pb.var.values()), list(reversed(list(pb.var.values())))):
            seq = M.collect(pb, cand)
            if seq is None: continue
            m = M.minimise(pb, seq)
            if best is None or len(m) < len(best): best = m
    if best is None: return None
    cls, var, lit, f, c0 = labelled(R, FP[g], FP[g2], i, i2, notneg); inv = {v: T for T, v in var.items()}
    tosign = lambda l: (list(pb.inv[abs(l)]), 1 if l > 0 else -1); mine = lambda l: var[pb.inv[abs(l)]] * (1 if l > 0 else -1)
    seq = [mine(l) for l in best]; steps = []
    for t in range(len(seq) + 1):
        units = seq[:t] + ([-seq[t]] if t < len(seq) else []); core = step_core(cls, units)
        assert core is not None, "own propagator disagrees"
        sub = [c for c in cls if c[1] in set(core)]; labs, chain = up(sub, units, inv, f)
        steps.append({"claim": (tosign(best[t]) if t < len(seq) else "contradiction"), "uses": [list(map(lambda z: list(z) if isinstance(z, tuple) else z, l)) for l in core],
                      "relations": sum(1 for l in core if l[0] == 'GP'), "chain": chain})
    return {"R": R, "g": g, "g2": g2, "pair": [i, i2], "form": form, "lemmas": [tosign(l) for l in best], "steps": steps}
if __name__ == "__main__":
    R = int(sys.argv[1]); surv = json.load(open(f"p305_survey_R{R}.json")); out = []; t = time.time()
    for k, r in surv.items():
        gg, pr = k.split(':'); g, g2 = map(int, gg.split(',')); i, i2 = map(int, pr.split(',')); form = "A" if r["A"] else "W"
        c = certify(R, g, g2, i, i2, form)
        if c is None: print(f"  (g,g')=({g},{g2}) pair ({i},{i2}) form {form}: NO failed-literal certificate"); continue
        out.append(c); print(f"  (g,g')=({g},{g2}) pair ({i},{i2}) form {form}: {len(c['lemmas'])} lemmas; relations per step {[s['relations'] for s in c['steps']]}; chain lengths {[len(s['chain'])-1 for s in c['steps']]}", flush=True)
    json.dump(out, open(f"p306_cert_R{R}.json", "w"), indent=0); print(f"R={R}: {len(out)} of {len(surv)} pairs certified [{time.time()-t:.0f}s]")
