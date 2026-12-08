# Referee B2 (P293): the words j j 2 / 2 j j / j 2 j / j j 1 at columns J, J+1, J+2 (J = R+2), rows 1..R, V = J + 4 points.
#   python3 b2_j2j.py table R        five relation systems between F_R and all GP
#   python3 b2_j2j.py twosets R      F_R (three variants) + the two 6-sets {0,1,R,R+1}+{c,c+1}, {0,R-1,R,R+1}+{c,c+1}; each alone; neither
import sys, os, itertools, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ref_enc import Enc, sys_FR, sys_two_sets, word_sat
mode, R = sys.argv[1], int(sys.argv[2]); J = R + 2; V = J + 4; j = R // 2; cols = [J, J + 1, J + 2]; t0 = time.time()
WORDS = {"j j 2": [j, j, 2], "2 j j": [2, j, j], "j 2 j": [j, 2, j], "j j 1": [j, j, 1]}

def tail_ok(S, anchor):
    """6-set lies inside anchor + {c, c+1} for a column c (tail of <= 2 consecutive labels >= J), or inside the anchor."""
    T = [x for x in S if x not in anchor]
    return (not T) or (len(T) <= 2 and max(T) - min(T) <= 1 and min(T) >= J)

if mode == "table":
    A0 = set(range(R + 1)); A1 = set(range(R + 2)); W = {0} | set(range(R + 1, V))
    systems = [
        ("(i)   F_R", lambda S: tail_ok(S, A0)),
        ("(ii)  anchor {0..R+1}", lambda S: tail_ok(S, A1)),
        ("(iii) F_R + sets through R+1", lambda S: tail_ok(S, A0) or (tail_ok(S, A1) and (R + 1) in S)),
        ("(iv)  F_R + sets inside {0} u {R+1..V-1}", lambda S: tail_ok(S, A0) or set(S) <= W),
        ("(v)   all GP", lambda S: True)]
    all6 = list(itertools.combinations(range(V), 6))
    nFR = sum(1 for S in all6 if tail_ok(S, A0))
    for name, f in systems:
        sets = [S for S in all6 if f(S)]; row = []
        for wn, w in WORDS.items():
            e = Enc()
            for S in sets: e.gp6(S)
            row.append(f"{wn}: {'SAT' if word_sat(e, R, J, w) else 'UNSAT'}")
        print(f"R={R} V={V} {name:42s} [{len(sets):5d} six-sets, {len(sets) - nFR:5d} beyond F_R]  " + "   ".join(row) + f"  [{time.time()-t0:.0f}s]", flush=True)
else:
    for variant in ("full", "p291", "views"):
        for which, label in (((), "neither"), ((1,), "only {0,1,R,R+1}"), ((2,), "only {0,R-1,R,R+1}"), ((1, 2), "both")):
            e = Enc(); sys_FR(e, R, cols, variant); n0 = len(e.done6); sys_two_sets(e, R, cols, which)
            r = word_sat(e, R, J, WORDS["j 2 j"])
            print(f"R={R} V={V} F_R[{variant:5s}] ({n0} six-sets) + {label:20s} (+{len(e.done6) - n0}): j 2 j = {j} 2 {j}: "
                  f"{'SAT' if r else 'UNSAT'}  [{time.time()-t0:.0f}s]", flush=True)
