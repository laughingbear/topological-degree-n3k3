# Which half-space shapes does the general bound need? (exploratory, by computer)

Part of the tenth addendum ([../README.md](../README.md)). **No theorem here.** This is the computer exploration that chose
Theorem B as the next proof. It was checked in the same cold review (`../referee/`): the reformulation, the half-space
enumeration and every logged run were confirmed. Three statements had no log in the reviewed package; the referee
reproduced them, and they are marked below with the referee's output file. Commands are in `COMMANDS.txt`.

## 1. The covering reformulation

At odd V = 2b + 3 the goal is |deg C| ≤ D(V) := f_b(b) = f_b(b + 1) for every map. If U is a half-space set of C, then
deg C = S(U) by (A2). So **a map is settled as soon as some half-space set U of it has a hand-proved bound
|S(U)| ≤ D.** Call such a map *covered*. Hand-proved bounds by shape, odd V:
- f_b(h) for h ≤ 2, for sparse U (Theorem P), for the shapes of Theorem Q and Theorem B, for {−2, 0, 1, 3} (Theorem G);
- ⌊Σ_y β(y, U∖y)/2⌋ for every U (Theorem P′).

Only sets with |U| ≤ b + 1 are needed, since the complement of a half-space set is one too. Two facts cut the problem down:
- **Depth.** The *depth* is the least size of a half-space set (the Tukey depth of the origin for the vectors C_i). At
  odd V it is ≤ b: a hyperplane through any three vectors splits the other 2b, and one open side holds ≤ b of them.
  Rotating ℓ along a generic path shows that every size from the depth up to V − depth occurs.
- **Maps of depth ≤ 2 are covered** by the h ≤ 2 theorem. Only maps of depth 3, …, b matter.

So the maximal degree D(V) on C(V,4) at odd V would follow from a **covering statement**: every map has a half-space set
of size ≤ b + 1 whose shape has a proved bound ≤ D. The geometry fixes the family of half-space sets; the labeling (which
vector is which vertex of C(V,4)) fixes their shapes. (The referee notes this is the standard Tukey-depth / k-set
picture, used here as a restatement, not claimed as new.)

`hs.py` lists all half-space sets of a configuration: every one is pos(r) ∪ S, with r the normal of a hyperplane through
three of the vectors T and S ⊆ T (extreme rays of the cone of admissible ℓ; proof in the review, §2.10). The referee
compared it with an exact LP over all 2^V subsets on 9 maps.

## 2. The deepest configurations

- The extremal map of the published lower bound, C_i = (−1)^i (cos t, sin t, cos 3t, sin 3t) with t = πi/V (the *trig
  map*), has depth b at V = 9, 11, 13, 15. In its natural labeling its half-space sets of size b are exactly the sparse
  b-subsets of the cycle (30, 55, 91 at V = 9, 11, 13), so Theorem P covers it. Its (b+1)-sets are sparse, Theorem Q
  shapes, or shapes with one adjacent pair and gaps of 2 (`log_exhaustive.txt`, part t1).
- The depth-b configurations are not all alike. 27 random depth-3 configurations at V = 9 and 5 random depth-4
  configurations at V = 11 have the same numbers of half-space sets of sizes b and b + 1 as the trig map ((30, 63) and
  (55, 121)), but their size-b sets are not the independent b-sets of any Hamiltonian cycle (`uniq.py`, `log_uniq.txt`).

## 3. Every labeling, V = 9 and 11 (`log_exhaustive.txt`)

| configurations | labelings each | covered by h ≤ 2, P and Q alone |
|---|---|---|
| V = 9: trig map + 27 random depth-3 configurations | 40,320 | all |
| V = 11: trig map (depth 4) + 5 random depth-4 + 15 random depth-3 configurations | 3,628,800 | all |

- Ablations at V = 11 (trig map): P alone leaves 8,804 labelings uncovered; P and P′ leave 706; P and Q leave 0.
  Q, G and P′ without P also leave 0. The least number of covering half-space sets over all labelings is 3 at both V.
- So at V = 9 and 11 the published Theorems P and Q cover every configuration tested, in every labeling.
- The "negative control" lines of the log (an empty predicate leaves all labelings uncovered; Q alone leaves 2 at
  V = 9) were run inline; no script for them is shipped.

## 4. Adversarial labelings at V = 13, 15, 17 (trig map only; hill climbing, not exhaustive)

| V | shapes allowed | uncovered labelings found | log |
|---|---|---|---|
| 13 | h ≤ 2, P, Q, P′, G | referee's run, 100 restarts: 13 families, each one unit short (best proved bound D + 1), \|deg\| ≤ 3; 12 of 13 contain the block of 4 plus a far vertex {0,1,2,3,8}, and every one contains some shape of Theorem B (our session run, 300 restarts, found 19 families; not logged) | `../referee/G-B-scope/referee-code/rerun/scope/uncov13_noB.txt` |
| 13 | + family B | 0 / 300 | `log_uncovB13.txt` |
| 13 | + Theorem B as proved | 0 / 300 | `log_uncovBp13.txt` |
| 15 | h ≤ 2, P, Q, P′, G | 300 / 300 (two units short) | `log_uncov15.txt` |
| 15 | + Theorem B as proved | 200 / 200 (two units short) | `log_uncovBp15.txt` |
| 15 | + family B | 12 / 300 (2–4 units short; \|deg\| ≤ 6) | `log_uncovB15.txt` |
| 15 | + family B + family B\* | 0 / 300 | `log_uncovBs15.txt`; with Theorem B as proved: `log_uncovBpBs15.txt` |
| 17 | + family B + family B\* | 6 / 150 (three units short; \|deg\| ≤ 4) | `log_uncovBs17.txt` |

Here *family B* is one block of any length plus vertices at distance ≥ 3 from it (allowed with its pattern-level bound
from the survey), and *family B\** is several blocks pairwise at distance ≥ 4 plus vertices at distance ≥ 3 from the
blocks. The V = 15 uncovered labelings with family B all contain {0,1,2,5,6,9,10}, three blocks spaced 3 apart, whose
pattern maximum is 22 > 21 (referee: `../referee/G-B-scope/referee-code/rerun/scope/pat15_7.txt`). The V = 17 ones contain
{0,1,2,3,5,6,10,15}: a block of 4 and a pair with a gap of 2 between them, plus two far vertices; its pattern maximum was
not computed (`log_pat17.txt`: no answer within 25 minutes). At V = 17 only family B, not Theorem B as proved, was
allowed.

300 random labelings at V = 13 and at V = 15 are all covered (referee:
`../referee/G-B-scope/referee-code/rerun/scope/gapdist.txt`). Configurations of lower depth keep many covering sets even
adversarially: at V = 13, the fewest over adversarial labelings is ≥ 21 for five depth-3 configurations and ≥ 10 for
five depth-4 configurations with h ≤ 2, P, Q, P′, G, and ≥ 40 and ≥ 25 with family B added (`log_adv13_low.txt`).
(Our reviewed record said "≥ 26 and ≥ 11"; the log gives 21 and 10.) The uncovered labelings are rare,
found only adversarially, and give maps of small degree: gaps in the proofs, not candidates for a larger degree.

## 5. Pattern-level support for the families (from the published survey, `survey.py`, `survey2.py`)

The survey is [../../n4-sparse-and-V14/logs/survey/](../../n4-sparse-and-V14/logs/survey/): odd V ≤ 15, all h ≤ b + 1 for
V ≤ 13, but only h ≤ 6 at V = 13 and h ≤ 5 at V = 15.
- Family B: the depth law holds at pattern level in all 137 classes, with pattern maximum ≤ h(V − 2 − h)/2 in all of
  them. With a vertex at distance 2 from the block it fails in 34 classes (for a pair: the reason for Theorem G).
- Family B\*: holds in all 23 classes. With blocks at distance 2 or 3 it fails (as for the refuted guess of the ninth
  addendum).
- Even V, family B: 2 of 183 classes exceed h(V − 2 − h)/2, at V = 12, h = 5 (`survey.py` as shipped skips even V; the
  referee reproduced this with a variant).

## 6. What this says

1. Theorem B was the next target (proved in part, [../README.md](../README.md) §4); family B\* is next. Both hold at
   pattern level in the survey, so the four-ordering method may reach them; that they hold beyond V = 15 is an
   extrapolation.
2. With P, Q, Theorem B as proved and family B\*, the trig configuration has no uncovered labeling found up to V = 15.
3. The route does not close by itself. At V = 17 a shape with two blocks separated by a gap of 2 is needed. Gaps of 2
   often need geometry (as Theorem G's windows do), though not always at pattern level (17 of 20 such classes in the
   survey satisfy the law). The list of needed shapes grew with V (13: B; 15: B\*; 17: block–gap 2–block). The covering
   route gives a sequence of shape theorems, each checkable; whether they become general enough to reach every V is open.
4. For V ≤ 15 the maximal degree on C(V,4) is already known by computer (eighth addendum), so the covering statement
   there is of interest only for showing which hand-proof families suffice.

## 7. Caveats

- At V ≥ 13 the searches are adversarial hill climbs over the labelings of the trig configuration only, not exhaustive.
  A random depth-5 configuration at V = 13 was not found in the time allowed, and other depth-b families exist (§2).
- In the V ≥ 13 runs Theorem G was allowed; whether it mattered there was not checked.

## Files

Scripts run with `python3 -I` from any folder; they use `../../n4-adjacent-pairs/verify/exact.py`,
`../../n4-adjacent-pairs/solver/model.py` and the published survey logs (found automatically), and need numpy and
python-sat. `hs.py` (half-space sets), `cover.py` (proved bounds by shape), `chk.py`, `ablate.py`, `mincov.py`, `ctl.py`,
`exh.py`, `t1.py`, `uniq.py` (§2–3), `uncov.py`, `adv.py`, `gapdist.py` (§4), `gen.py` (random configurations of given
depth; `confs_*.json`), `survey.py`, `survey2.py` (§5), `e1.py`, `e2.py` (early experiments, logs `log_e2_*.txt`),
`trig.json`, `trigs.json`, `uncov_*.json` (uncovered labelings found).
