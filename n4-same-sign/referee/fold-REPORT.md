# Cold review: fold system and the 1/8 cap at V <= 13 (CLAIMS-fold-2026-12-06.md, claims F1-F7)

Referee: Claude (Fable 5.1), 2026-12-06. Package: `fold-review-2026-12-06.zip` (p222pkg). Everything was re-run in a
clean Linux container (2 cores, Python 3.13.18, python-sat 1.9.dev26 with Glucose4 and CaDiCaL 1.5.3, networkx 3.7).
Referee scripts and logs: `referee-fold-2026-12-06.zip`.

## Verdict table

| Claim | Verdict | One-line summary |
|---|---|---|
| F1 fold lemma, \|deg\| <= alpha(D_v) | **CONFIRMED** | Statement and proof correct, including (a) facets containing v and (b) the orientation step. Stronger than stated: the sign alternation holds at the chirotope level, so the bound also holds inside the pure fold system. Not found in Bihan's two papers; no reference known to me for the independence-number form. |
| F2 max M_4(v) = alpha(D_v) on 73, 74, 943, C(10,4) | **CONFIRMED** | `python fold.py F2` reproduces all 40 pairs exactly. The inequality direction max M_4(v) <= alpha(D_v) is a theorem (F1 at the chirotope level); only the equality is computational. |
| F3 GP-free census, cap 8 on all 3,540 | **CONFIRMED** (with a gap in the original census closed by the referee run) | d = 9 UNSAT and d = 10 UNSAT on all 3,540 spheres (referee run, 430 core-seconds). 300-sphere random max search agrees with the census file row by row; min_v alpha and the full-relaxation column agree on all 3,540. The original incremental search never ran d = 9 on the 166 spheres with GP-free max 7 and min alpha 9; see item 4. |
| F4 pure fold: 8 / 9 / 9 / 7 on 73 / 74 / 943 / C(10,4); seed-222 sample | **CONFIRMED** | Reproduced on 73, 74, 943 and 10 sample indices; the seed-222 sample is exactly `random.Random(222).sample(range(3540),300)`, it contains 943, and the other 299 give 8 on 294 / 7 on 5 as stated. Referee extra: exactly 6 spheres (74, 890, 915, 943, 2400, 2879) have d = 9 SAT in the pure fold system. |
| F5 d = 9 UNSAT in full / no-link / no-GP on 73, 74, 943, C(10,4); full d = 8 SAT/SAT/SAT/UNSAT | **CONFIRMED** | `python fold.py F5` reproduces every entry. |
| F6 cyclic C(V,4), fold-only: 3,4,6,7,10,13 for V = 7..12; V = 13: 15 SAT, 17 UNSAT | **CONFIRMED** (wording note) | All SAT/UNSAT values reproduced, including C(13,4) d = 17 UNSAT with CaDiCaL (306 s here vs 127 s claimed) and d = 15 SAT. Referee extra: d = 12, 13 (V = 11) and d = 15, 16 (V = 12) are also UNSAT, so "largest SAT d" is correct up to the alpha bound for V <= 12. `out/p223_cyclic_fold.json` does not record the 17 UNSAT result. |
| F7 reading (sum_G s_G N_G = V deg, same-sign models, mean N_G, GP violations) | **UNCLEAR** (identity CONFIRMED; model statistics not reproducible from the package) | The identity is correct. "Same-sign", mean N_G and "20-25 % GP violated" are properties of one solver model each, not of the extremal set, and no code for them is in the package. The V = 12 figure 2.89 = 156/54 is inconsistent with "one exception" unless the exceptional facet has N_G = 0 (see item 7). |

Nothing in F1-F6 is wrong. The real findings of this review are about what the evidence does and does not say (items 4, 6, 7).

---

## 1. F1, the fold lemma

**Statement.** K a simplicial 3-sphere, coherently oriented; C_v in R^4 with all 4x4 minors nonzero; v a vertex; D_v the
dual graph of the facets avoiding v (adjacent = sharing a triangle). Then |deg| <= alpha(D_v).

**Proof, checked line by line.**

Identity deg = M_4(v) (reviewed earlier; I re-checked the genericity it needs). The degree formula "sum of s_G over facets
whose open cone contains u" is valid for any u not in the image of the 2-skeleton, i.e. not in the cone of any three
columns. Any three columns are linearly independent (a dependent triple would make every 4x4 minor containing it zero),
so -C_v is not a nonnegative combination of any three columns, including triples containing v. Hence u = -C_v is
admissible, and deg is the sum of s_G over facets G with -C_v in the open cone of C_G.

(a) *A facet containing v never contributes.* If -C_v = a C_v + sum_{g in G-v} lambda_g C_g with a, lambda >= 0, then
(1+a) C_v + sum lambda_g C_g = 0 is a nontrivial linear relation among the four columns of G, contradicting
det C_G != 0. So -C_v is not even in the closed cone of a facet containing v. Correct. (The claims file says this for
the open cone; the closed-cone version is what the degree formula actually needs, and it holds for the same reason.)

(b) *Adjacent counted facets have opposite signs.* Let G = T + a, G' = T + b share the triangle T, v not in G, G', and
suppose -C_v lies in both open cones. Write -C_v = sum_{t in T} mu_t C_t + lambda_a C_a with all coefficients > 0.
Let phi be a linear functional vanishing on span(C_T) (a hyperplane, since any three columns are independent). Then
phi(-C_v) = lambda_a phi(C_a), so C_a lies on the same side of span(C_T) as -C_v; likewise C_b. Neither is on the
hyperplane, and -C_v is not on it (det(C_T, C_v) != 0). So sign det(C_T, C_a) = sign det(C_T, C_b) with the columns in
the order (t_1, t_2, t_3, x). Orientation: write the oriented facet as eps'_G [t_1, t_2, t_3, a], where eps'_G = eps_G
times the sign of the permutation from the sorted order; then s_G = eps_G sign det(C_{sorted G}) = eps'_G
sign det(C_T, C_a), because the permutation sign enters both factors. The face T, omitted at position 4, receives the
induced orientation (-1)^3 eps'_G [T] = -eps'_G [T] from G and -eps'_{G'} [T] from G'. Coherence means the two induced
orientations are opposite, so eps'_G = -eps'_{G'}, hence s_G = -s_{G'}. Correct; this is exactly the claims' "eps_G =
-eps_G' relative to T".

Conclusion: the counted facets with s_G = +1 are pairwise non-adjacent in D_v, so deg = (#counted +1) - (#counted -1)
<= #counted +1 <= alpha(D_v). The counted facets with s_G = -1 are also pairwise non-adjacent by the same argument, so
-deg <= alpha(D_v) without reversing the orientation. Correct.

**Two remarks the authors should add.**

1. The argument never uses realisability. In the fold encoding, "all four coordinates of C_v in basis G negative" is
   chi(G with g_i -> v) = -chi(G) for each i. For G = T + a and G' = T + b this gives chi(T, v) = -chi(T, a) and
   chi(T, v) = -chi(T, b) in a common ordering, so chi(T, a) = chi(T, b), and with eps'_G = -eps'_{G'} again
   s_G = -s_{G'}. **So M_4(v) <= alpha(D_v) is a theorem inside the pure fold system itself**, for every model, with no
   GP relation and no link bound. This has two consequences used below: (i) d >= alpha(D_v) + 1 is UNSAT in every fold
   system by a proof, not a solver run, which closes the monotonicity gap in the incremental searches (item 4); (ii) F2 is
   the statement that this combinatorial bound is attained, not an independent computation of the bound.
2. The argument says more than the lemma: every adjacent pair among the facets whose open cone contains -C_v has opposite
   signs, so the counted facets form a set in which each connected component (in D_v) is properly 2-coloured by s_G.

**Literature.** I checked Bihan's two papers on this degree (arXiv 2610.29808 "Topological degree of sparse polynomial
maps", v2 25 Nov 2026, and arXiv 2611.34336 "Descartes' rule of signs for the topological degree", 25 Nov 2026).
Theorem A of the first paper is the degree formula used here (sum over facets whose cone contains u of
sign det C_Gamma times eps_Gamma, up to the global sign (-1)^n). The second paper bounds |deg| by half a signed count
over facets (Proposition 3.1, Theorem 1) and by (1/2) M(n, N) with M(4, N) = N(N-3)/2 (Theorem 2; for n = 4 this is
|deg| < N(N-3)/4, twice the cap studied here). Neither paper contains the independence-number bound or the
adjacent-facet sign argument. The ingredient "two adjacent simplices whose images both contain a regular value, folded
over the image of their common face, have opposite local degrees" is the standard fold argument of PL degree theory; I
do not know a reference that states F1 (bound by alpha of the dual graph of K - st(v)) and I will not invent one. Treat
it as new until someone finds it.

Verdict F1: CONFIRMED.

## 2. Soundness of the encoding (fold.py vs wsat.py vs the definitions)

`diff` of the shared blocks (referee log `logs/` and the commands below): the GP block of `Fold.__init__` (gp=True) is
identical to `wsat.Enc.__init__` modulo whitespace; the coordinate-sign / m4 / m0 block is identical modulo whitespace
except that `wsat` also builds `m3` (not needed here). `chi`, `new`, `xnor`, `AND`, `atleast` are the same. `orient`
and `perm_sign` are imported from `wsat`.

Checked against the definitions at the top of the claims:

- `chi(t) = var[sorted t] * perm_sign(t)`: sign of det with columns in the order t. Correct.
- Coordinate i of C_v in basis C_G is det(G with column i replaced by v) / det(G) (Cramer), so its sign is
  chi(H_i) chi(G); `pos[i] = xnor(chi(H_i), chi(G))` is "coordinate i positive". Correct.
- `s_G = chi(G) * eps_G` with G sorted (`perm_sign` = 1). Correct.
- `orient`: for facets a, b sharing a[:i]+a[i+1:] = b[:j]+b[j+1:], sets o[b] = -o[a] (-1)^i (-1)^j, which is the
  coherence condition (-1)^i o[a] = -(-1)^j o[b]; it asserts consistency on every triangle. Correct.
- `atleast(plus, minus, K)`: #plus_true - #minus_true >= K encoded as atleast(plus + not(minus), K + |minus|), with
  the empty clause when K + |minus| > |lits| and no clause when K + |minus| <= 0. Correct.
- `clauses(d, wmax)`: M_4(v) >= d, M_4(v) <= d, M_0(v) >= d - wmax, M_0(v) <= d + wmax for every v. This is the subset
  {(ii), (iii)} of wsat.query's constraints {sum_v(M_4 - M_0) >= K, M_4 = d, M_3 - M_0 >= K - 5d, |d - M_0| <= wmax}.
  Correct.
- `sat`: fresh solver per query over `s.cl` (xnor/AND definitions, plus GP if gp=True) plus the cardinality clauses;
  CaDiCaL path without interrupt. Aux variable ids from `CardEnc` start above `pool.top` and are re-used across queries;
  harmless because every query uses a fresh solver.
- `maxM4_one_vertex` imposes only M_4(v) >= d for one v and searches upward; M_4 >= d is monotone in d, so the first
  UNSAT gives the maximum. Correct.
- `alpha_dual`: dual graph on facets avoiding v, edge iff a triangle is in two of them (boundary triangles of the ball
  lie in one facet and give no edge), alpha = max clique of the complement. Correct.
- `cyclic(V)`: Gale evenness; I checked |facets| = V(V-3)/2 for V = 7..13.

**Relaxation argument.** Every real vertex map with deg = d satisfies, for its actual chirotope, (i) all GP relations,
(ii) M_4(v) = d for all v (identity deg = M_4(v)), (iii) |d - M_0(v)| <= wmax (identity M_0(v) = deg - w_v and the
link bound). Dropping (i), or (i) and (iii), only removes clauses, so every model of the fuller system is a model of
the weaker one; UNSAT of the weaker system implies UNSAT of the fuller one implies no real map of degree d. Correct.
Note that (iii) is an **external input**: wmax = floor((3 d_v - 8)/4) = 4 at d_v = 9 is "our n = 3 theorem" on
2-spheres, not something proved or re-checked in this package. F3 depends on it on 383 spheres (item 6).

**End-to-end test (referee script `ref_encoding_test.py`).** For 120 random real maps (Gaussian C_v, all minors
checked nonzero) on 73, 74, 943, C(10,4) and four random spheres: (1) deg computed from a random generic u equals
M_4(v) computed from the real coordinates at all 10 vertices, and |deg - M_0(v)| <= 4 held; (2) with the SAT variables
fixed to the real chirotope by unit clauses, `Fold.sat(deg, 4)` is SAT and `Fold.sat(d, 4)` is UNSAT for every
d != deg in [-10, 10]; (3) the same with gp=True is SAT (the real chirotope satisfies all GP clauses). 0 failures. This
tests the sign conventions (orientation, chi, Cramer) of the encoding, which a code diff alone cannot. Caveat: random
maps only reach |deg| <= 2, so the test exercises the conventions, not the high-degree regime.

Verdict item 2: CONFIRMED.

## 3. Re-runs of F2, F5, F6

All commands run from `p222pkg/code/`.

```
$ python fold.py F2            (1.8 s)
73 [(9, 9), (9, 9), (9, 9), (8, 8), (9, 9), (9, 9), (9, 9), (9, 9), (9, 9), (10, 10)]
74 [(9, 9), (9, 9), (9, 9), (9, 9), (10, 10), (9, 9), (10, 10), (9, 9), (9, 9), (10, 10)]
943 [(9, 9), (10, 10), (9, 9), (9, 9), (9, 9), (9, 9), (9, 9), (9, 9), (10, 10), (9, 9)]
C10 [(9, 9), (9, 9), (9, 9), (9, 9), (9, 9), (9, 9), (9, 9), (9, 9), (9, 9), (9, 9)]
```
Matches F2 exactly.

```
$ python fold.py F5            (1.8 s)
73  full d=9: False | no link: False | no GP: False | no GP no link: False | full d=8: True  | full d=7: True
74  full d=9: False | no link: False | no GP: False | no GP no link: True  | full d=8: True  | full d=7: True
943 full d=9: False | no link: False | no GP: False | no GP no link: True  | full d=8: True  | full d=7: True
C10 full d=9: False | no link: False | no GP: False | no GP no link: False | full d=8: False | full d=7: False
```
Matches F5 exactly (the "no GP no link" column is F4's 74/943 = 9).

```
$ python fold.py F6 7 3   SAT 0.0s     $ python fold.py F6 7 4   UNSAT 0.0s
$ python fold.py F6 8 4   SAT 0.0s     $ python fold.py F6 8 5   UNSAT 0.0s
$ python fold.py F6 9 6   SAT 0.0s     $ python fold.py F6 9 7   UNSAT 0.0s
$ python fold.py F6 10 7  SAT 0.0s     $ python fold.py F6 10 8  UNSAT 0.1s
$ python fold.py F6 11 10 SAT 0.5s     $ python fold.py F6 11 11 UNSAT 0.3s
$ python fold.py F6 12 13 SAT 31.0s    $ python fold.py F6 12 14 UNSAT 1.3s
$ python fold.py F6 13 17 cadical      C(13,4) fold-only d=17: UNSAT  (305.7s)
$ python fold.py F6 13 15 cadical      C(13,4) fold-only d=15: SAT    (12.0s)
referee extra:
$ python fold.py F6 11 12 UNSAT 0.1s   $ python fold.py F6 11 13 UNSAT 0.1s
$ python fold.py F6 12 15 UNSAT 0.2s   $ python fold.py F6 12 16 UNSAT 0.1s
```
Matches F6 (the 127 s for d = 17 became 306 s on this machine; the answer is the same). alpha(D_v) on C(V,4), computed
by the referee, is 3, 4, 7, 9, 13, 16, 21 for V = 7..13 (the same at every vertex), so by F1 every d above these is
UNSAT by proof; together with the extra runs, "largest SAT d" is established for V <= 12 without any monotonicity
assumption. For V = 13, d = 16 and d = 18..21 are untested; the claim says 16 is undecided, which is the right
statement, and the referee did not attempt d = 16.

Verdict F2, F5, F6: CONFIRMED.

## 4. F3, the main computational claim

Referee run (`ref_F3_all.py`, two workers, 430 core-seconds in total): for every one of the 3,540 spheres,
`Fold(10, F).sat(9, 4)` and `Fold(10, F).sat(10, 4)`, plus min_v alpha(D_v); for a random sample of 300 spheres
(`random.Random(1).sample(range(3540), 300)`) also the incremental max search `maxd(E, 4, 6)` exactly as `fold.py F3`
does. Comparison (`compare_F3.py`, log `F3_compare.log`):

```
d=9 SAT count (claim: 0): 0
d=10 SAT count (expected 0): 0
census GP-free max distribution (claim 7:1953, 8:1587): {7: 1953, 8: 1587}
census min_alpha distribution: {8: 3157, 9: 383}
min_alpha mismatches referee vs census: 0
full-relaxation column mismatches vs neighbourly10_maxdeg.json: 0
sampled spheres with full max search: 300;  mismatches vs census: 0;  distribution {7: 163, 8: 137}
breakdown (full, GP-free, min_alpha): identical to the ten triples in the claims file
```

So: d = 9 is UNSAT on all 3,540 in the fold system with link bound; d = 10 too (which F1 already implies, since
min alpha <= 9 everywhere); the census file is correct in every column I could check; the 300-sphere max search agrees
with it row by row.

**A gap in the original census, now closed.** `fold.py F3` finds the "GP-free max" by `maxd`, which stops at the
first UNSAT d. On the 1,953 spheres with max 7 it therefore ran d = 6, 7, 8 and never ran d = 9. The claim "d = 9 UNSAT
on all" was thus not computed for those spheres; it was inferred from d = 8 UNSAT, i.e. it assumed that SAT is
monotone in d in the relaxation, which is not proved (a model for d = 9 need not yield one for d = 8). On 1,787 of
them this does not matter, because min alpha = 8 and F1 (chirotope version, item 1) proves d = 9 UNSAT. On the
remaining **166 spheres (GP-free max 7, min alpha 9)** d = 9 was neither run nor implied. The referee run now covers
them. The authors should either state the cap as "d = 9 UNSAT on all 3,540 and d >= 10 UNSAT by F1" and run d = 9
everywhere themselves, or prove monotonicity. The same remark applies to every "largest SAT d" in F4 and F6 (item 3
shows the gap is closed for C(V,4), V <= 12).

**What the census actually shows, restated.** On 3,157 of the 3,540 spheres min_v alpha(D_v) = 8, so the cap 8 follows
from F1 alone, with no SAT solver, no link bound and no GP. The SAT run is needed only on the 383 spheres with
min alpha = 9, and there the link bound does the work: in the pure fold system (no link) d = 9 is SAT on exactly 6 of
them (referee extra `ref_purefold_alpha9.py`: 74, 890, 915, 943, 2400, 2879) and UNSAT on the other 377. The claims file
says "on a few spheres the cap 8 needs the link bound or GP"; the number is six.

Verdict F3: CONFIRMED; the statement should be rewritten as above.

## 5. F4

```
$ python fold.py F4 73 74 943 129 2741 2174 1961 2562 3190 441 963 1163 1253
73 (8, 9)  74 (9, 10)  943 (9, 10)  129 (7, 8)  2741 (7, 8)  2174 (7, 8)  1961 (7, 8)  2562 (7, 8)
3190 (8, 9)  441 (8, 9)  963 (8, 9)  1163 (8, 9)  1253 (8, 9)
```
(129, 2741, 2174, 1961, 2562 are the five "7" spheres of the sample; 3190 ... 1253 are the first five sample indices.)
Referee script `ref_F4.py` adds direct d = 9 and d = 10 queries: d = 9 SAT only on 74 and 943, d = 10 SAT nowhere, and
min alpha = 8 on 73 and on the five "7" spheres (so for those, 9 is excluded by F1 and only d = 8 is a solver result).

Sample check: `random.Random(222).sample(range(3540), 300)` (identical to `random.seed(222); random.sample(...)`)
contains 943 and neither 73 nor 74; the key set of `out/p222_nogp_nolink_sample.json` minus {73, 74, 943} equals the
sample minus {943}; the values on the 299 other spheres are 8 on 294 and 7 on 5, in the file's own order matching the
sample order. The corrected statement is right.

Verdict F4: CONFIRMED.

## 6. The readings

**"At V = 10 the cap floor(V(V-3)/8) needs no oriented-matroid relation."** Justified by F3 + F5 in this precise sense:
the system {one sign per 4-set, M_4(v) = d for all v, |d - M_0(v)| <= 4 for all v} is UNSAT at d = 9 on all 3,540
neighbourly 10-spheres (and at d >= 10 by F1), so the proof of the cap 8 uses no Grassmann-Pluecker relation. Three
qualifications belong next to the sentence:

1. It is a statement about proofs of the cap, not about maps: it does not say GP relations are irrelevant to the true
   maximum (the full relaxation gives <= 6 on 2,896 spheres, the fold system never gives below 7).
2. The proof is not relation-free. On 383 spheres it uses the link bound |w_v| <= 4, which is the n = 3 theorem on
   2-spheres imported from earlier work; on 6 of them (74, 890, 915, 943, 2400, 2879) the link bound is necessary (pure
   fold reaches 9). Whether that theorem's own proof uses oriented-matroid relations I cannot tell from this package;
   if it does, the sentence is only true at the level of the 3-dimensional encoding.
3. On 3,157 spheres the cap is F1 alone (min alpha = 8). The honest summary is: "F1 gives the cap on 89 % of the
   spheres; F1 + the link bound (as a SAT run) gives it on the rest; no GP relation is used."

**F6.** Nothing is overstated numerically. Two wording points: "largest SAT d" presumes monotonicity (closed for V <= 12
by the referee's extra runs and the alpha bound, see item 3); and the comparison line "true max degree on C(V,4) ...
6, 6, 10, 10, 15" is an input from earlier reviewed work, not something this package supports. The pattern of the
fold-only values (7 at V = 10 below the cap 8; 13 at V = 12 above the true 10; 15 vs cap 16 at V = 13) is interesting
but F6 draws no conclusion from it, which is correct. SAT values prove nothing about real maps, as the file says.

**F7.** See the table and item 7.

## 7. Other points

- **F7 is not reproducible from the package.** There is no code for N_G, for "same-sign", for the mean, or for counting
  violated GP relations, and the solver model is not stored. A SAT model is one of many; "extremal pure-fold models are
  same-sign" is a fact about the model Glucose happened to return, not about the set of extremal models. State it as
  such or add the extraction code. The identity sum_G s_G N_G = V deg is correct (sum over v of M_4(v) = deg). For a
  model with all s_G = +1 on a neighbourly sphere, deg <= V(V-3)/8 is exactly mean_G N_G <= V/4 (no O(1) needed beyond
  the floor). The three means quoted are 80/35 = 2.286, 110/44 = 2.5, 156/54 = 2.889, i.e. V deg / #facets, which is the
  mean of s_G N_G; with "one exception" (a facet with s_G = -1) at V = 12 the mean of N_G would be larger unless that
  facet has N_G = 0. Clarify which mean is meant.
- **`out/p223_cyclic_fold.json` is stale for V = 13**: it records `fold: [15, None, [16]]`, i.e. 17 UNSAT is not in the
  file although the claims rely on it. Add it (with the solver and time).
- **The census file omits the d at which the search stopped** (`fold.py F3` prints `unsat_at`, the JSON drops it), which
  is why the gap in item 4 is invisible from the file. Keep that column.
- **Monotonicity** (the recurring point): every "largest SAT d" in F3, F4, F6 was obtained by stopping at the first
  UNSAT. Either prove that d SAT implies d - 1 SAT in the fold system, or always report the full set of d tested. The
  referee's runs close the gap for all three claims at the stated V, so no result changes.
- **F1 is stronger than used.** Since M_4(v) <= alpha(D_v) holds for every chirotope model, the "link bound" wmax
  enters only through M_0; a sharper per-vertex bound in the same spirit (independent sets of counted +1 facets and of
  counted -1 facets, in the ball K - st(v)) is deg <= alpha and -deg <= alpha, nothing more. The real content of F3 is
  therefore the interaction of ten simultaneous independent sets plus the M_0 window, which the file does not say.
- Timing here (2 cores, both busy): 0.08 s per sphere for d = 9 + d = 10 + alpha; 0.57 s per sphere when the full max
  search of `fold.py F3` is added, in line with the claimed 0.5 s.
- Minor: F2 lists one number per vertex although the heading says "(max M_4(v), alpha)"; it is fine because they are
  equal, but say so.

## Commands and logs (all in `referee-fold-2026-12-06.zip`)

```
logs/F2.log, logs/F5.log                     python fold.py F2 ; python fold.py F5
logs/F6.log, logs/F6_extra.log               run_F6.sh (V = 7..12 at max, max+1; V = 13 d = 17 and d = 15 with cadical;
                                             extra d = 12, 13 at V = 11 and d = 15, 16 at V = 12)
logs/F3_all_w0.jsonl, logs/F3_all_w1.jsonl   python3 ref_F3_all.py <pkg> logs/F3_all_w$w.jsonl $w 2 1 300   (w = 0, 1)
logs/F3_compare.log                          python3 compare_F3.py <pkg>
logs/F4_fold_py.log, logs/F4_referee.jsonl   python fold.py F4 ... ; python3 ref_F4.py <pkg> ...
logs/purefold_alpha9.log                     python3 ref_purefold_alpha9.py <pkg>
logs/encoding_test.log                       python3 ref_encoding_test.py <pkg> 15 7
logs/alpha_cyclic.log                        alpha(D_v) and facet counts of C(V,4), V = 7..13
```
`<pkg>` is the unpacked `p222pkg` directory; the referee scripts import `fold.py` and `wsat.py` from `<pkg>/code`
unchanged.
