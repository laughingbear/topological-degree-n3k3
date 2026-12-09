# Driver: own encoder -> DIMACS -> Kissat (DRAT proof on UNSAT, checked by drat-trim; model on SAT, checked by model_check).
# usage: python3 solve_words.py OUTDIR LOG word [word ...]     word = comma-separated gains, e.g. 3,3,-1,3,3 (or digits only if all 0..9)
import sys, os, subprocess, time, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from my_encoder import encode, write_dimacs
from model_check import check
KISSAT = "/home/claude/kissat/build/kissat"; DRAT = "/home/claude/drat-trim/drat-trim"

def parse(word): return [int(x) for x in word.split(',')] if ',' in word else [int(c) for c in word]

def run(word, out, proof=True):
    w = parse(word); t0 = time.time(); e, cl = encode(w); tag = word.replace(',', '_').replace('-', 'm')
    fn = f"{out}/m{tag}.cnf"; write_dimacs(fn, e.nv, cl)
    args = [KISSAT, "-q", fn] + ([f"{out}/m{tag}.drat", "--no-binary"] if proof else ["--no-proof"] if False else [])
    p = subprocess.run(args, capture_output=True, text=True); rec = {"word": word, "vars": e.nv, "clauses": len(cl)}
    if p.returncode == 10:
        lits = [int(x) for l in p.stdout.splitlines() if l.startswith('v') for x in l[1:].split()]
        val = {abs(l): (1 if l > 0 else -1) for l in lits if l}
        m = {q: val[v] for q, v in e.x.items()}
        bad, nrel, gains = check(m, len(w)); rec.update(result="SAT", model_bad_relations=bad, relations=nrel, model_gains=gains,
                                                        model_ok=(bad == 0 and gains == w))
        if proof and os.path.exists(f"{out}/m{tag}.drat"): os.remove(f"{out}/m{tag}.drat")
        os.remove(fn)
    elif p.returncode == 20:
        rec["result"] = "UNSAT"
        if proof:
            d = subprocess.run([DRAT, fn, f"{out}/m{tag}.drat"], capture_output=True, text=True)
            st = [l for l in d.stdout.replace('\r', '\n').splitlines() if l.startswith('s ')]
            rec["drat"] = st[-1] if st else "NO STATUS"; rec["drat_exit"] = d.returncode
    else: rec["result"] = f"kissat exit {p.returncode}"
    rec["s"] = round(time.time() - t0, 1); return rec

if __name__ == "__main__":
    out, log = sys.argv[1], sys.argv[2]; os.makedirs(out, exist_ok=True)
    with open(log, "a") as fh:
        for word in sys.argv[3:]:
            r = run(word, out); fh.write(json.dumps(r) + "\n"); fh.flush(); print(json.dumps(r), flush=True)
