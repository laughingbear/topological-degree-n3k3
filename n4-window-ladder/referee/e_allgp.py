# (e) extra: are the attaining values also attained under ALL three-term GP relations (every 6-subset of the whole point set),
# i.e. by a uniform rank-4 chirotope on 0..R+1, C_0..C_K (not only by the window relaxation)? Own encoder + Kissat; witness
# checked solver-free against every 6-subset; witness chi saved to JSON.
import sys, os, itertools, subprocess, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import my_encoder as E
from model_check import chi, check

class AllGP(E.Enc):
    def sixsets(self):
        pts = list(range(self.R + 2)) + self.C
        return [tuple(S) for S in itertools.combinations(pts, 6)]

def full_check(m, pts):
    bad = 0; n = 0
    for S in itertools.combinations(pts, 6):
        for s, t in itertools.combinations(S, 2):
            a, b, c, d = [p for p in S if p not in (s, t)]; n += 1
            if chi(m, (s, t, a, b)) * chi(m, (s, t, c, d)) == -chi(m, (s, t, a, c)) * chi(m, (s, t, b, d)) == chi(m, (s, t, a, d)) * chi(m, (s, t, b, c)): bad += 1
    return bad, n

if __name__ == "__main__":
    out = sys.argv[1]; os.makedirs(out, exist_ok=True)
    for word in sys.argv[2:]:
        w = [int(c) for c in word]; e = AllGP(len(w)); cl = e.build(w); fn = f"{out}/allgp_{word}.cnf"; E.write_dimacs(fn, e.nv, cl); t0 = time.time()
        p = subprocess.run(["/home/claude/kissat/build/kissat", "-q", "--time=900", fn, f"{out}/allgp_{word}.drat", "--no-binary"], capture_output=True, text=True)
        rec = {"word": word, "vars": e.nv, "clauses": len(cl), "kissat_exit": p.returncode, "s": round(time.time() - t0, 1)}
        if p.returncode == 10:
            val = {abs(int(x)): (1 if int(x) > 0 else -1) for l in p.stdout.splitlines() if l.startswith('v') for x in l[1:].split() if int(x)}
            m = {q: val[v] for q, v in e.x.items()}; pts = list(range(8)) + e.C
            bad, n = full_check(m, pts); _, _, gains = check(m, len(w))
            rec.update(result="SAT", allgp_violations=bad, allgp_relations=n, gains=gains, ok=(bad == 0 and gains == w))
            json.dump({"word": word, "points": pts, "chi_sorted_4sets": {','.join(map(str, q)): s for q, s in m.items()}}, open(f"{out}/witness_allgp_{word}.json", "w"))
            os.remove(f"{out}/allgp_{word}.drat")
        elif p.returncode == 20:
            d = subprocess.run(["/home/claude/drat-trim/drat-trim", fn, f"{out}/allgp_{word}.drat"], capture_output=True, text=True)
            rec.update(result="UNSAT", drat=[l for l in d.stdout.replace('\r', '\n').splitlines() if l.startswith('s ')][-1:])
        else: rec["result"] = "UNKNOWN (time limit)"
        print(json.dumps(rec), flush=True)
