# P307: second pass - statements without a plain failed-literal certificate get a NESTED one: a lemma may itself be proved by
# contradiction with sub-lemmas (depth 2).  Rewrites the 'failed' lines of the p307_lazy_*.jsonl files in place.
#  node = {"lemmas": [{"sign": [T, s], "proof": node-or-step}], "final": step};  step = {"uses": [...], "relations": n}
import sys, json, glob, time, os
import p306_cert as C, p306_min as M, p307_gen as G, p307_lazy as Z
class W:
    def __init__(self, pb, base): self.pb = pb; self.ass = list(base)
    def up(self, extra): return self.pb.so.propagate(assumptions=self.ass + extra)
def collect(w, cand, rounds=3):
    seq = []
    for rd in range(rounds):
        ok, props = w.up(seq)
        if not ok: return seq
        known = set(abs(l) for l in props) | set(abs(l) for l in seq) | set(abs(l) for l in w.ass); new = 0
        for v in cand:
            if v in known: continue
            for s in (1, -1):
                if not w.up(seq + [s * v])[0]:
                    seq.append(-s * v); new += 1; ok2, props = w.up(seq)
                    if not ok2: return seq
                    known |= set(abs(l) for l in props); break
        if not new: return None
    return seq if not w.up(seq)[0] else None
def minimise(w, seq):
    def valid(sq):
        for t, l in enumerate(sq):
            if w.up(sq[:t] + [-l])[0]: return False
        return not w.up(sq)[0]
    n = len(seq) - 1
    while n >= 0:
        t = seq[:n] + seq[n+1:]
        if valid(t): seq = t
        n -= 1
    return seq
def deep(R, cols, part, tmax=120):
    cls, var, lit, f, c0, cell = Z.labelled(R, cols, part); pb = G.Prob(cls, var, f, c0); allv = list(var.values()); t0 = time.time()
    base = []; lem = []                                  # lem: list of (literal, subsequence or None)
    while True:
        w = W(pb, base); seq = collect(w, allv)
        if seq is not None: seq = minimise(w, seq); break
        found = False
        for v in pb.planar + [x for x in allv if x not in set(pb.planar)]:
            if time.time() - t0 > tmax: pb.so.delete(); return None
            if not w.up([v])[0] or not w.up([-v])[0]: continue          # plain failed literals are handled by collect
            for s in (1, -1):
                w2 = W(pb, base + [s * v]); sub = collect(w2, allv, rounds=2)
                if sub is not None:
                    lem.append((-s * v, minimise(w2, sub))); base.append(-s * v); found = True; break
            if found: break
        if not found: pb.so.delete(); return None
    pb.so.delete(); inv = pb.inv; tosign = lambda l: [list(inv[abs(l)]), 1 if l > 0 else -1]
    def step(units):
        core = C.step_core(cls, units, rounds=1); assert core is not None
        return {"relations": sum(1 for l in core if l[0] == 'GP'), "uses": [[l[0], list(l[1]), list(l[2])] if l[0] == 'GP' else list(l) for l in core]}
    def node(given, sq):
        return {"lemmas": [{"sign": tosign(l), "proof": step(given + sq[:t] + [-l])} for t, l in enumerate(sq)], "final": step(given + sq)}
    top = {"lemmas": [], "final": None}; given = []
    for l, sub in lem:
        top["lemmas"].append({"sign": tosign(l), "proof": node(given + [-l], sub)}); given.append(l)
    tail = node(given, seq); top["lemmas"] += tail["lemmas"]; top["final"] = tail["final"]
    return top
if __name__ == "__main__":
    tmax = float(sys.argv[1]) if len(sys.argv) > 1 else 150; t0 = time.time(); left = 0; fixed = 0
    for fn in sorted(glob.glob("p307_lazy_R6_*_T*.jsonl")):
        lines = [json.loads(l) for l in open(fn)]
        if not any(c.get("failed") for c in lines): continue
        for c in lines:
            if not c.get("failed"): continue
            if time.time() - t0 > tmax: left += 1; continue
            part = {(ci, r): s for ci, r, s in c["partial"]}; tr = deep(c["R"], c["cols"], part, tmax=max(10, tmax - (time.time() - t0)))
            if tr is None: left += 1; print("  still without certificate:", fn, c["partial"], flush=True); continue
            c.pop("failed"); c["tree"] = tr; fixed += 1
            print(f"  nested certificate: {fn} ({len(tr['lemmas'])} top lemmas, {sum(1 for x in tr['lemmas'] if 'lemmas' in x['proof'])} nested) [{time.time()-t0:.0f}s]", flush=True)
        open(fn, "w").write("".join(json.dumps(c) + "\n" for c in lines))
    print(f"fixed {fixed}, remaining {left}")
