"""Mutation tests for the referee's checkers: corrupt certificates and make sure check_A1 / check_A2 reject them."""
import sys, json, os, random, copy, itertools
sys.path.insert(0, os.path.dirname(__file__))
import check_A1, check_A2

def mutations_A1(certs, rng):
    out = []
    for idx, c in enumerate(certs):
        # (a) flip a lemma sign
        if c["lemmas"]:
            m = copy.deepcopy(c); n = rng.randrange(len(m["lemmas"])); m["lemmas"][n][1] *= -1; out.append(("flip lemma", idx, m))
        # (b) delete one relation use from the final step
        m = copy.deepcopy(c); st = m["steps"][-1]; gps = [u for u in st["uses"] if u[0] == 'GP']
        if gps:
            st["uses"].remove(rng.choice(gps)); out.append(("drop relation", idx, m))
        # (c) delete one fact
        m = copy.deepcopy(c); st = m["steps"][-1]; fs = [u for u in st["uses"] if u[0] != 'GP']
        if fs:
            st["uses"].remove(rng.choice(fs)); out.append(("drop fact", idx, m))
        # (d) move a fact to a row that is not a hypothesis (sink of the free column at a third row)
        m = copy.deepcopy(c); i, i2 = m["pair"]; fc = m["cols"].index(None)
        other = [r for r in range(1, 7) if r not in (i, i2)]
        m["steps"][-1]["uses"].append(["sink", fc, rng.choice(other)]); out.append(("extra non-hypothesis fact", idx, m))
        # (e) widen the pattern: pretend the free column pair is a different pair
        m = copy.deepcopy(c); m["pair"] = [i, i2 + 1] if i2 < 6 else [i - 1, i2]; out.append(("change pair", idx, m))
        # (f) a relation with a 6-set outside the system (use column vertices c0 and c2)
        m = copy.deepcopy(c); m["steps"][-1]["uses"].append(["GP", [0, 1], [2, 3, 8, 10]]); out.append(("relation outside system", idx, m))
    return out

def mutations_A2(lines, rng):
    out = []
    sts = [c for c in lines if not c.get("done")]
    for idx, c in enumerate(sts):
        if "tree" in c:
            continue
        if c["lemmas"]:
            m = copy.deepcopy(c); n = rng.randrange(len(m["lemmas"])); m["lemmas"][n][1] *= -1; out.append(("flip lemma", idx, m))
        m = copy.deepcopy(c); st = m["steps"][-1]; gps = [u for u in st["uses"] if u[0] == 'GP']
        if gps:
            st["uses"].remove(rng.choice(gps)); out.append(("drop relation", idx, m))
        m = copy.deepcopy(c); st = m["steps"][-1]; fs = [u for u in st["uses"] if u[0] != 'GP']
        if fs:
            st["uses"].remove(rng.choice(fs)); out.append(("drop fact", idx, m))
        # weaken the partial pattern: turn a '+' into '.'
        m = copy.deepcopy(c); pl = [p for p in m["partial"] if p[2] == '+']
        if pl:
            p = rng.choice(pl); p[2] = '.'; out.append(("weaken partial", idx, m))
        # add a fact about a row of the free column not in the partial pattern
        m = copy.deepcopy(c); free = [k for k in range(5) if m["cols"][k] is None]
        cells = {(p[0], p[1]) for p in m["partial"]}
        cand = [(k, r) for k in free for r in range(1, 7) if (k, r) not in cells]
        if cand:
            k, r = rng.choice(cand); m["steps"][-1]["uses"].append(["sink", k, r]); out.append(("extra non-hypothesis fact", idx, m))
    return out

if __name__ == "__main__":
    rng = random.Random(1)
    certs = json.load(open(sys.argv[1]))
    muts = mutations_A1(certs, rng)
    rej = 0
    for name, idx, m in muts:
        ok, why = check_A1.check_cert(m)
        if not ok:
            rej += 1
        else:
            # a dropped fact/relation may be redundant for propagation: check the weaker statement is still real (sound but not minimal)
            print(f"  A1 mutation '{name}' on cert {idx} ACCEPTED (certificate not minimal, still sound?)")
    print(f"A1 mutations: {rej} of {len(muts)} rejected")
    folder = sys.argv[2]
    tot = 0; rej = 0; acc = []
    for fn in sorted(os.listdir(folder)):
        if not fn.startswith("p307_lazy_R6_"):
            continue
        lines = [json.loads(l) for l in open(os.path.join(folder, fn))]
        cols = [c for c in lines if not c.get("done")][0]["cols"]
        for name, idx, m in mutations_A2(lines, rng):
            tot += 1
            try:
                ok = check_A2.statement_ok(m, cols, {'steps': 0, 'nested': 0, 'tree': 0})
            except ValueError:
                ok = False
            if not ok:
                rej += 1
            else:
                acc.append((fn, name, idx))
    print(f"A2 mutations: {rej} of {tot} rejected")
    from collections import Counter
    print("  accepted by kind:", Counter(a[1] for a in acc))
