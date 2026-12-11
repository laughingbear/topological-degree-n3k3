# Cold review of batch 2 (P325–P336), package `batch2-review-2026-12-10-pkg.zip`

Referee: independent session, 2026-12-10. Package SHA256 verified (`7869a9c9…4ab7b43`). Every number below was recomputed with my own code
(`referee-scripts.zip`, written from the definitions, with my own facet orientation — tested for coherence, not copied). The package's code
was run only to compare cell sets (`compare_v2.py`) and read logs. Compute: cloud container (2 cores) + Bear's PC (4-core VM) for the climbs.

## Verdict table

| Item | Verdict | Key numbers |
|---|---|---|
| A1 corrected lever 1 | **CONFIRMED** (theorem, given Theorem M steps 1–4, 6 reviewed earlier) | counts V−2 / 3 / 4 verified at V=5,6,7,9,11; 0 violations on 471 maps; old bound fails on 6 |
| A2 SAT frontiers | **CONFIRMED WITH FIXES** | V=9, 10 reproduced exactly; V=11: Q=23 gives 5, not 6 (record interpolated); L(12)=19 reproduced |
| A3 reading | **CONFIRMED WITH FIXES** (wording) | q=o(V²) gives deg ≤ V²/8 + o(V²), not +O(V) |
| B1 one-sphere identity | **CONFIRMED** | 4400 (map, n) pairs, 0 failures; sign rule s=ρ·c holds on 210/210 crossings |
| B2 scale invariance | **CONFIRMED** | ε = 0.01, 0.3, 7 on 220 maps |
| B3 per-edge count = V−4 | **CONFIRMED** | own climbs: 5, 7, 9 at V = 9, 11, 13 |
| C1 pairing bound | **CONFIRMED WITH FIXES** | odd V: the offset-1 pairing leaves TWO unpaired columns; E_e must be min(E⁽⁰⁾, E⁽¹⁾+½) |
| C2 scale family / flat limit | **CONFIRMED WITH FIXES** | same offset fix in the limit: N_e = min(s0, s1+1) for odd V; D1 (N′) unaffected |
| C3 exact excess formula | **CONFIRMED** | identity on 40 unanimous 5-sets (the five cones partition S³: Σμ = 1.0000) |
| C4 "near-zigzag ⇒ o(F)" | **REFUTED as a theorem; replaced** | Theorem C's good-offset pairs have μ+μ′ = 0.25–0.46, NOT → ½; sufficient condition (H) stated below |
| C5 per-pair sup ≈ 1 | **CONFIRMED** | own sup 0.991 (100k samples) |
| D1 free-matching bound | **CONFIRMED** (theorem) — but "N′ ≤ N" is **REFUTED** for the package's N | cell with N=0, N′=1 exists (Npadv2_V13_s13); N′ ≤ N_fix holds |
| D2 exact minimiser | **CONFIRMED** on every claim about minima; "(c) complete" **CONFIRMED WITH FIXES** | 502,736 cells (not 502,732): v2/v3 miss thin cells; minima unaffected |
| D3 estimators as upper bounds | **CONFIRMED** | |
| D4 definition of A(V), genericity | **CONFIRMED WITH FIXES** | use sup; the bound that is proved is with N′ (or N_fix), not with the package's N |
| E1 excess 0.1–0.2 at σ_min ≈ 1 | **CONFIRMED** | σ_min = 1.02, 1.02, 0.99 at excess 0.06, 0.10, 0.21 (regular simplex 1.118); one cone 0.445 |
| E2 row sup inside polygons | **CONFIRMED** | |
| F1 Conjecture R data | **CONFIRMED WITH FIXES** (data beaten, conjecture open) | X = 2.26, 2.14, 2.58 at V = 9, 11, 13 (record 0.99, 1.65, 1.95); two or three rows above h/2, two above h/2+1 at V = 11, 13; X > h not reached |
| F2 Conjecture P data | **CONFIRMED WITH FIXES** (data beaten, conjecture open) | disjoint pair sums h+2.09, h+2.14, h+2.58 (record h+1.1, h+1.2, h+0.5); h+2 beaten at V = 9, 11, 13 |
| F3 sanity | **CONFIRMED WITH FIXES** | Theorem C: R_e⁺ = h/2 − (V−3)/(4V) → h/2 − ¼ (not h/2 − O(1/V)); X = 0; single row 0.9h reproduced |

(Full details, with every reproduced number, follow. "Fix" items are stated precisely in each section.)

---

## A. P325

### A1 — CONFIRMED (as a theorem, conditional on Theorem M's steps 1–4, 6 of the n4-bounds record, which are not in this package and were
reviewed earlier)
Incidence counts, by my own facet list (Gale evenness, `check_A1_B1.py`), V = 5, 6, 7, 9, 11: every polygon edge lies in exactly V−2 facets,
every cross edge at cyclic distance 2 in exactly 3, every cross edge at distance ≥ 3 in exactly 4 (none exist at V = 5); the V consecutive-four
facets have (3 polygon, 3 cross) edges, all other facets (2, 4); Σ_e (incidence) = 6F; all C(V,2) edges occur (C(V,4) is neighbourly).
Proof of the corrected step 5 checked line by line: Σ_poly ⌊(p_e−1)/2⌋ ≤ (Σ_poly p_e − V)/2 = (2p + p_c − V)/2 (each positive facet has two
polygon edges, the positive consecutive-four ones three); cross edges have m_e ≤ 4, so ⌊(p_e−1)/2⌋ ≤ [p_e ≥ 3] ≤ 1 (and = −1 at p_e = 0, which
only helps), hence Σ_cross ≤ F. With 4deg = Σ_e w_e − (p − q) − X + Y, w_e ≤ ⌊(p_e−1)/2⌋, X ≥ 0 (> 0 at q = 0), Y < q/2 (q > 0), the p's cancel
and 4deg < F + (p_c − V)/2 + 3q/2 ≤ F + 3q/2. Consistency: at q = 0, p_c = V the bound is 4deg < F, the published same-sign bound; on Theorem C
the slack is F − 4D(V) = (V−3)/2 exactly (verified numerically at V = 9, 11, 13: min slack 3.0 at V = 9). The old 16:25 form
deg < (V²−4V)/8 + 3q/8 is refuted at q = 0: 5.625 < 6 = D(9), 9.625 < 10 = D(11); numerically it fails on 6 of 471 maps (`check_A1_numeric.py`),
the corrected one on none.

### A2 — CONFIRMED WITH FIXES
Own encoder (`sat_frontier.py`: chirotope variables on 4-subsets, 3-term Grassmann–Plücker condition on every 6-subset and every pair, facet
sign = χ of (i,i+1,j,j+1), −C_0 ∈ cone(G) by the Cramer sign pattern χ(abcd) = −χ(0bcd) = χ(0acd) = −χ(0abd) = χ(0abc), totaliser cardinalities,
CaDiCaL). Reproduced exactly:
- V = 9: 0:6 | 1–5:5 | 6–12:4 | 13–15:3 | 16–19:2 | 20–23:1 | 24–26:0 (all 27 breakpoints checked, 4 s).
- V = 10: 0–13:6 | 14–16:5 | 17–20:4 | 21–24:3 | 25–27:2 | 28–31:1 | 32–34:0 (every Q from 0 to 34, 91 s). L(10) = 13.
- V = 11 (breakpoints): 0:10, 1:9, 5:9, 6:8, 13:8, 14:7, 19:7, 20:6, 22:6, **23:5**, 24:5, 30:4.
- V = 12: Q = 19 → 10, Q = 20 → 9, Q = 21 → 9, i.e. L(12) = 19 exactly.
**Fix:** the record's V = 11 line "20–23:6" is wrong at Q = 23: max deg = 5 (the package logs only ran Q = 20, 22, 24; 23 was interpolated).
Correct line: 0:10 | 1–5:9 | 6–13:8 | 14–19:7 | 20–22:6 | 23–24:5 | 30:4. The empirical law is unaffected: max(4deg + q) = 28 = F+1 (V=9),
37 = F+2 (V=10), 47 = F+3 at (7,19) (V=11), so c(9) = 1, c(10) = 2, c(11) ≥ 3 stand.

### A3 — CONFIRMED WITH FIXES (wording)
A1 gives deg < V(V−3)/8 + 3q/8, so q = o(V²) gives deg ≤ V²/8 + o(V²): the leading constant 1/8, not the project's target form V²/8 + O(V)
(that needs q = O(V)). "1/8 holds for q = o(V²)" is right about the constant and overstates if read in the O(V)-error form. Also, for deg < 0
the statement applies after reversing the orientation (q counts the facets of the minority sign), as in Theorem M.

## B. P326

### B1 — CONFIRMED
2·deg = Σ_{t ∈ W_n} s_t: deg(n) + deg(−n), and n or −n lies in cone(t) iff the projected quadruple has a positive linear dependence
(Σλ_v C_v = (Σλ_v h_v) n), never both (a simplicial cone is in an open half-space). Numerically (`check_A1_B1.py`): 220 random maps (V = 6…13)
× 20 directions = 4400 cases, 0 failures; W_n ⇔ positive dependence of p_t: 2700 facets, 0 mismatches. Sign rule (`check_signrule.py`, my own
orientation: n^⊥ oriented by (B, n), tangents toward the arc ends): s_t·ρ_t·c_t = +1 on all 210 antipodal crossings of 60 maps, where
ρ_t = [n ∈ cone(t)] = [Γ above −Γ at the crossing] and c_t the planar crossing sign — so s = ρ·c with one global sign fixed by the convention.

### B2 — CONFIRMED (dets homogeneous of degree 1 in h; checked on 220 maps at ε = 0.01, 0.3, 7).

### B3 — CONFIRMED
Own climb (`climb_B3.py`, maps and directions): max_{e,n} A_n(e) = 5, 7, 9 at V = 9, 11, 13 = V−4 (the a-priori maximum is V−3). Identity
Σ_e A_n(e) = 4·deg asserted at every optimum.

## C. P328 / P329

### C1 — CONFIRMED WITH FIXES
Every inequality checked: deg = Σ_t s_t μ(t) ≤ Σ_{t pos} μ(t) = ½ Σ_e R_e⁺; different signs ⇒ contribution = μ of the positive one < ½;
both negative ⇒ 0; both positive ⇒ μ+μ′ = ½ + (μ+μ′−½) ≤ ½ + ex by definition of ex; "same sign ⇒ disjoint interiors": with t = (a,b,c,d),
t′ = (a,b,d,e), s_t = s_{t′} means det(a,b,d,c) and det(a,b,d,e) have opposite signs, so c and e lie on opposite sides of span(a,b,d), the common
face, and the two cones have disjoint interiors (verified; the facet order is consistent in both rows of a facet because (a,b,c,d) ↦ (c,d,a,b)
is even, also for the wrap-around facets). Leftover column for even V: < ½, giving V/8.
**The error:** for ODD V the V−3 columns of a row are an even number, so offset 0 pairs all of them, but offset 1 pairs columns 1…V−4 only and
leaves TWO unpaired columns (0 and V−4), each contributing < ½. The record ("a leftover column (V even)…") only accounts for the even case.
Correct statement for odd V: E_e := min(E_e⁽⁰⁾, E_e⁽¹⁾ + ½) (or simply use offset 0). For even V both offsets leave exactly one column and
E_e = min(E⁽⁰⁾, E⁽¹⁾) is right. All package code (`p328_pairing.py`, `p329_scale.py`, `p331_exact*.py`) uses min over the two offsets without the
+½ (+1 in the flat-limit count). Consequence: the stated bound with E_e = min(E⁽⁰⁾,E⁽¹⁾) is **not proved** for odd V. I could not refute the
inequality itself at V ≤ 13 — there every map has deg ≤ D(V) < F/4 so no counterexample can exist at these sizes — but the proof is wrong. With the
+½ the bound holds for all V. Theorem C is unaffected: its offset-0 pairs (the perfect matching) are unanimous 5-sets whose pair sums are
0.45/0.436/0.45 (V=9), 0.465…0.464 (V=11), 0.473…0.473 (V=13), 0.479…0.479 (V=15) — all below ½, so E_e⁽⁰⁾ = 0 and the record's
"E_e = 0, bound F/4 with slack b/4" stands (through offset 0, not offset 1). Note these offset-0 sums tend to ½ from below as V grows, so
Theorem C's zero excess is only barely zero in the matching that counts.

### C2 — CONFIRMED WITH FIXES
Scale family: correct (B2 + the bound for every ε). Limit: for generic n and t ∈ W_n the set {λ ≥ 0 : Σλ_v p_v = y} is a half-line, so the
height s = ε Σλ_v h_v sweeps a half-line and cone_ε(t) → a half-space, μ_ε → ½; for t ∉ W_n the λ-set is bounded, the cone lies in a slab of
relative thickness O(ε) around n^⊥, μ_ε → 0. Checked. Pairs of different signs: the pair bound is max(μ,μ′) < ½ at every ε and → ½, while the
pair's contribution to R⁺ is ½[positive one ∈ W] ≤ ½, so no excess arises — consistent with N counting only positive–positive pairs. The
limit of the (correct) pairing bound is deg ≤ F/4 + [V even]V/8 + ¼ Σ_e N_e(n) with **N_e = min(s0, s1 + 1) for odd V** (s0, s1 the pair counts
in the two offsets) and N_e = min(s0, s1) for even V — not min(s0, s1) throughout. I call the corrected count **N_fix**; the package's count
is **N**. Both are evaluated below on every map. The free-matching form deg ≤ ½ min_n |W_n ∩ P| is correct and needs no limit at all (it is B1).

### C3 — CONFIRMED (`check_C5_E1.py`: on unanimous 5-sets the five cones S∖x partition S³ — Σμ = 1.0000 on the common sample — and
ex = max(0, ½ − μ(bcde) − μ(acde) − μ(abce)) agrees with the direct value to 4 decimals on 40 random unanimous 5-sets).

### C4 — REFUTED as written; correct statement given
"Near-zigzag" is never defined, and the mechanism claimed ("in the zigzag limit the two cones are exactly complementary, μ+μ′ → ½ for every
adjacent pair") is not what happens on Theorem C: in the good offset (offset 1 at every V) the pair sums are μ+μ′ = 0.254, 0.254 (V = 9);
0.367, 0.215, 0.368 (V = 11); 0.414, 0.291, 0.292, 0.417 (V = 13); 0.437…0.276…0.438 (V = 15); 0.461…0.346…0.462 (V = 21) — far below ½, not
complementary (`check_C4.py`). (Offset 0, the perfect matching, has the unanimous 5-sets with sums 0.44–0.48 → ½ from below; that is the "complementary cones" picture,
and it gives E = 0 only because the sums stay below ½, which no stated hypothesis guarantees.) The argument as written proves nothing beyond
the tautology "Σ_e E_e = o(F) ⇒ 1/8". What IS a theorem:
**(H)** if every row has an offset in which every adjacent pair's 5-set {a, b, c_k, c_{k+1}, c_{k+2}} lies in a closed half-space (no positive
circuit), then every E_e⁽offset⁾ = 0 in that offset and, with the C1 fix, deg ≤ F/4 + [V even]V/8 + ¼·#{rows whose only good offset is offset 1 (odd V)}; with offset 0 good in every row the bound is exactly F/4 + [V even]V/8. (H) holds for Theorem C at
V = 9, 11, 13, 15, 21 (offset 1 in every row) and for most equivariant polygons, but it is fragile (fails for 8/10 perturbations of size 0.05 at
V = 13) and is not a "zigzag" property (it holds for 12/20 random 9-gons). Equivariant maps at V = 11, 13: Σ E_e = 0 on all (MC, reproduced),
but several of them violate (H) (e.g. (3,4) at V = 11), so for those E = 0 is a measurement, not a proof.

### C5 — CONFIRMED: own sup of μ(t)+μ(t′) over same-sign 5-configurations: 0.991 (5 restarts × 600 steps, 100k samples), both cones ≈ ½.
The optimal geometry is not unique (|a·b| from 0.38 to 0.84 at the top); the sup is 1. Per-row sup and the 0.62 adversary not reproduced
(not asked; consistent with E2 below).

## D. P330–P336 — the main computational item

### Method (`exact_enum.py`, `exact_min_stream.py`)
All coordinates of the .npy are read as exact dyadic rationals and scaled to integers, so the computation is EXACT for the map as shipped
(no rounding of the map). Hyperplane normals = generalised cross products; rays = null vectors of all rank-3 triples (357,760 at V = 13),
deduplicated by canonical integer form; ray/hyperplane incidence by a float prefilter (relative margin 1e-9; the smallest float-decided value
over all runs was 1.1e-9…2.9e-8, far above double precision) with exact integer dot products for everything closer; at every ray the local
rank-3 arrangement is enumerated through its own rays (the 2-flats through v, identified exactly by their hyperplane sets) and exact angular
sectors (orientation by det(·,·,v,u)); every cell is a pointed cone, hence incident to a ray, hence found. **Completeness certificate:**
Zaslavsky's theorem, #regions = Σ_flats |μ(0̂,X)|, evaluated from the exact flat data (hyperplanes, 2-flats with multiplicities, rays with
their 2-flats), and per ray #local regions = 1 + k_v + Σ_L(k_L−1) + |μ_v|. In every run the number of distinct sign vectors enumerated equals
the Zaslavsky count and every per-ray check passes. Realisability: at V = 9 all 27,972 cells were LP-feasible (18 of them with width ~1e-7);
at V = 13/15 all minimal cells were LP-verified and a max-margin direction was recomputed directly from cone tests (`lp_witness.py`).
Facet signs and face patterns were recomputed exactly and agree with the float ones. N, N_fix, N′ are then combinatorial functions of the
exact sign vectors.

### D2 results (each line: cells = Zaslavsky count; "pkg" = the record's number)
| map | cells (pkg) | deg, q | min N (cells) [pkg] | min N_fix (cells) | min N′ (cells) [pkg] |
|---|---|---|---|---|---|
| p328/adv_V9_s2 | 27,972 (27,968) | 1, 13 | 0 (13,274) [0, 13,270] | 0 (3,636) | 0 (13,778) |
| coreadv_V9_s12 | 27,972 | 4, 7 | 0 (3,152) [3,152] | 0 (8) | 0 (19,840) |
| coreadv_V11_s11 | 141,306 (141,302) | 6, 13 | 0 (6,588) [6,588] | 0 (150) | 0 (20,838) |
| coreadv2_V11_s61 | 141,306 | 4, 20 | 0 (2,036) [2,036] | 0 (1,494) | 0 (67,194) |
| coreadv_V13_s13 | 502,736 (502,736) | 6, 27 | 0 (5,104) [5,104] | 0 (4,930) | 0 (248,960) |
| meanadv_V13_s1 | 502,736 | 6, 23 | 0 (3,208) | 0 (1,796) | 0 (358,290) |
| coreadv2_V13_s33 | 502,736 | 6, 26 | 0 (4,146) | 1 (3,432) | 0 (42,240) |
| **coreadv2_V13_s31** | **502,736** (502,732) | 8, 20 | **1 (254)** [1, 254] | **3 (118)** | **0 (353,914)** [0, 353,910] |
| coreadv2_V13_s32 | 502,736 | 7, 26 | 1 (7,238) [1, 7,238] | 1 (34) | 0 (104,538) [104,538] |
| Npadv2_V13_s13 | 502,736 | 4, 27 | 0 (36,520) [0] | 0 (7,454) | 0 (27,904) [27,910] |
| coreadv2_V15_s41 | 1,426,710 (1,426,710) | 6, 37 | 0 (1,786) [0, 1,786] | 1 (120) | 0 (291,240) |
| **coreadv3_V15_s22** | **1,426,710** (1,426,708) | 9, 36 | **1 (2)** [1, 2] | 4 (128) | 0 (802,414) [802,412] |
| coreadv2_V15_s42 | 1,426,710 | 9, 36 | 1 (16) [1, 16] | 3 (22) | 0 (791,752) [791,748] |
| coreadv3_V17_s73 (streaming) | 3,459,228 | 9, 55 | 1 [1] | 2 | 0 [0] |
| meanadv_V17_s3 (streaming) | 3,459,228 | 11, 50 | 1 [1] | 2 | 0 |
| coreadv3_V19_s82 (streaming) | 7,470,002 (58.6M cell-incidences; pkg 25.5M) | 13, 66 | **3** [3] (8,464 incidences) | 7 | 0 |

**Statement (iii).** For `coreadv2_V13_s31.npy` (V = 13, 130 spheres, deg 8, q 20) no direction with N(n) = 0 exists: all 502,736 cells of the
arrangement (certified complete by the Zaslavsky count, exact arithmetic on the shipped coordinates) have N ≥ 1; exactly 254 have N = 1
(all 254 LP-realisable, each re-verified at an interior max-margin direction by direct cone tests). Histogram of N over cells:
{1: 254, 2: 16,140, 3: 43,872, 4: 90,190, 5: 118,990, 6: 97,520, 7: 64,996, 8: 45,542, 9: 15,308, 10: 7,156, 11: 2,768}. A direction attaining N = 1:
n = (0.57977, 0.20581, −0.64364, 0.45523) (also −n; 254 such cells, e.g. (0.58816, 0.21148, −0.62881, 0.46254)). With the corrected count:
min N_fix = 3 (118 cells; n = (0.53971, 0.12365, −0.74382, 0.37437)). Free matching: min N′ = 0 in 353,914 cells (70.4%; e.g.
n = (0.71157, 0.37760, −0.00849, 0.59247)), histogram {0: 353,914, 1: 136,810, 2: 10,040, 3: 1,834, 4: 138}. My own descent estimator also reads
1 / 3 / 0 (2000 starts). So the claims (a) min N = 1 and (b) min N′ = 0 are CONFIRMED on this map, and the same holds for coreadv2_V13_s32
(1 in 7,238 cells; N′ = 0 in 104,538), coreadv2_V15_s42 (1 in 16), coreadv3_V15_s22 (1 in exactly 2 cells of 1,426,710 — both LP-verified,
n = ±(0.14892, 0.46475, 0.71255, −0.50408), a thin cell of margin 1.3e-5), coreadv3_V17_s73 (1, streaming exact), and Npadv2_V13_s13 (0).
The exact row of best-known minima, N: V = 9: 0, 11: 0, 13: 1, 15: 1, 17: 1, 19: 3 — all reproduced (V = 17, 19 by the streaming exact minimiser, 11 and 28 minutes; 3,459,228 and 7,470,002 cells).

**D2(c), completeness of the package's enumerator — CONFIRMED WITH FIXES.** The package's v2/v3 cell sets are NOT complete: on
p328/adv_V9_s2 my exact enumeration has 27,972 cells (= Zaslavsky, all LP-feasible) against their 27,968; the 4 missing cells (two antipodal
pairs) are real, LP-feasible, thin (width ≈ 1e-7) and have N = 0 (so their zero-cell count 13,270 should be 13,274). The same loss recurs:
502,732 vs 502,736 on coreadv2_V13_s31 (the 4 missing cells have N′ = 0, N ≥ 2), 1,426,708 vs 1,426,710 on coreadv3_V15_s22, 791,748 vs
791,752 N′-zero cells on V15_s42, 141,302 vs 141,306 on coreadv_V11_s11. Cause: tolerance/rounding in v2/v3 (canonical forms rounded to 1e-7,
triples discarded below σ = 1e-7, TOL = 1e-9 incidence) merges or drops very thin cells. On all maps checked the dropped cells never carried
the minimum, so every reported minimum is right, but "every cell is visited" is false as stated and a thin minimal cell could in principle be
missed by v2/v3/v4 (the random-direction control cannot see cells of width 1e-7). Interesting side fact: the cell count is the same for every
generic 13-gon tested (502,736; 1,426,710 at V = 15; 3,459,228 at V = 17; 27,972 at V = 9; 141,306 at V = 11): the intersection lattice is
combinatorially rigid apart from the forced degeneracies (every vertex on 3V−9 spheres, every secant 2-flat on exactly 4).

### D1 — CONFIRMED as a theorem; "N′ ≤ N" REFUTED for the package's N
deg ≤ ½|W_n ∩ P| = ¼ Σ_e W_e⁺(n) ≤ ¼ Σ_e (h + (W_e⁺ − h)⁺) = ¼Vh + ¼N′(n), and ¼Vh = F/4 for odd V, F/4 + V/8 for even V (h = (V−2)/2).
This is immediate from B1 and needs neither the pairing nor the ε-limit. Odd V: the free matching is offset 0; even V: one leftover column
bounded by ½ (that is the V/8). **But N′ ≤ N fails** for the package's N at odd V: with W⁺ = {0, V−4} ∪ {1, 3, …} in a row one gets s1 = 0 while
W⁺ − h = 1. This happens on real cells: Npadv2_V13_s13 has cells with (N, N_fix, N′) = (0, 1, 1) (witness n = (0.642337, −0.045174, 0.739018,
−0.198029)). What holds is N′ ≤ N_fix ≤ N + [V odd] (pigeonhole on the pairs). Consequently the inequality "deg ≤ F/4 + [V even]V/8 + ¼ min_n N(n)"
with the package's N is NOT proved by the chain (it may still be true — at V ≤ 14 every map has deg ≤ D(V) < F/4 — but the record's §0 presents
it as rigorous). The rigorous chain is: deg ≤ F/4 + [V even]V/8 + ¼ min_n N′(n) ≤ … + ¼ min_n N_fix(n).

### D3 — CONFIRMED. The record (§3, and the prereg P333 outcome) uses descent/surrogate values only as "estimate of one map's minimum"
and derives A(V) ≥ … only from exact runs. (My own descent at V = 19 reads 3 for N, 7 for N_fix, 0 for N′ from 3000 starts, i.e. no direction
with N ≤ 2 was found; the exact value is 3, see the table: no direction with N ≤ 2 exists on coreadv3_V19_s82; witness for N = 3: n = (0.054514, 0.208747, −0.623199, 0.751716).)

### D4 — CONFIRMED WITH FIXES
A(V) should be a sup (not max) over polygons with all facet determinants nonzero; min over generic n is attained in an open cell, so "generic"
is harmless on the direction side, and the bound deg ≤ F/4 + [V even]V/8 + A′(V)/4 holds with the sup. Degenerate directions (on a sphere) are
simply excluded; nothing is lost because the bound holds for every generic n. The fix is which quantity: the proved bound is with A′ (free
matching) or with A_fix; "A(V) = O(V) ⇒ 1/8" is only proved for A_fix or A′, not for the package's A. Conjecture Z ("some direction has N = 0
for every polygon") is indeed false from V = 13 for N and for N_fix (min N_fix = 3 on s31, 1 on s32, 1 already on coreadv2_V13_s33 where
N has zero cells); for N′ nothing contradicts "min N′ = 0 for every polygon" (A′(V) = 0 ⇔ the full 1/8 bound): it held exactly on all 13
maps enumerated here and in descent at V = 17, 19.

## E. P330

### E1 — CONFIRMED (`check_C5_E1.py`). Maximising σ_min of the 5×4 matrix subject to excess ≥ δ: δ = 0.05 → σ_min = 1.023 (excess 0.061),
δ = 0.1 → 1.016, δ = 0.2 → 0.993 (regular simplex 1.118), while δ = 0.3 → 0.725. Mechanism confirmed: at δ = 0.2 the five cones of the 5-set
are (0.131, 0.081, 0.445, 0.079, 0.263): one cone near a half-space, the other four thin; the points are far from any hyperplane.

### E2 — CONFIRMED. The columns of row (a,b) are (a,b,c_k,c_{k+1}) with c_0…c_{V−3} the remaining vertices in cyclic order, so "a row with
free columns" is literally a polygon with the same V; P329 §1's sup (free points) is attained inside polygons; the other rows are then not free.

## F. P335 / P336 — my climbs (`climb_F.py`, Monte-Carlo cone measures with 20,000 common samples during the climb, re-measured with
200,000 samples at the end; noise ≈ 0.004 per cone, ≈ 0.01 per row)
Two rounds: 47 climbs of 2,500 steps (random, perturbed-Theorem-C and the package's own adversary maps as starts; objectives X, disjoint pair
sum, disjoint min(R, R′), and a 3-row objective) and 16 continuation climbs of 4,000 steps from the best maps. The six best maps are shipped
(`maps/*.npy`, `maps/best_maps.json`) and were re-measured here with two independent samples of 1,000,000 directions (agreement ≤ 0.002).

| V (h, h/2) | record max X | **my max X** | rows above h/2 at my max | record max pair sum | **my max disjoint pair sum** | min(R,R′) | 3 rows > h/2? |
|---|---|---|---|---|---|---|---|
| 9 (3, 1.5) | 0.99 | **2.264** (`F_top3_V9_s12`) | 2.45, 2.40, 1.91 | 4.14 = h+1.14 | **5.090 = h + 2.09** (`F_pair_V9_s11`; rows 2.633, 2.457) | 2.46 (rec. 1.48) | yes |
| 11 (4, 2) | 1.65 | **2.139** (`F_tworows_V11_s11`) | 3.073, 3.067 | 5.23 = h+1.23 | **6.139 = h + 2.14** (same map) | 3.07 (rec. 2.15) | yes (2.90, 2.44, 2.44) |
| 13 (5, 2.5) | 1.95 | **2.575** (`F_X_V13_s11`) | 3.807, 3.768 | 5.51 = h+0.51 | **7.575 = h + 2.58** (same map) | 3.77 (rec. 2.50) | yes (3.13, 2.85, 2.55) |

- The record's "in EVERY climb exactly one row exceeds h/2" (P335 outcome, §5) is an artefact of climbing X from random starts (my X-climbs
  from random starts also stall in that basin, X ≈ 1.3–1.5 with a single row at 0.9h): climbing the disjoint-pair sum finds a different basin
  with two rows at ≈ 0.75h each, and the 3-row objective gives three rows above h/2 at V = 9, 11, 13. "Two disjoint rows cannot both be bad"
  (max min(R,R′) = 1.48, 2.15, 2.50 ≈ h/2) is refuted: 2.46, 3.07, 3.77 ≈ 0.75–0.82·h.
- Requested targets: two rows above h/2 + 1 — reached at V = 11 (3.07, 3.07 > 3) and V = 13 (3.81, 3.77 > 3.5), marginal at V = 9 (2.63, 2.46
  vs 2.5). X > h — NOT reached (2.26 < 3, 2.14 < 4, 2.58 < 5). Pair sum > h + 2 — reached at all three V (5.09, 6.14, 7.58; the excess over h is
  2.09, 2.14, 2.58, slowly increasing; the ratio to h is 1.70, 1.53, 1.52).
- Verdicts. **F1 (Conjecture R):** the conjecture X = O(V) is not refuted (my X ≈ h/2 + O(1) at V ≤ 13), but the record's data and the
  "one-bad-row" picture it is built on are superseded; X ≥ h/2 is attainable with two or three bad rows. **F2 (Conjecture P):** not refuted,
  but C ≥ 2.6 (not 1.5) and the slow growth 2.09 → 2.14 → 2.58 leaves open whether C is a constant; the data no longer supports "tight at
  h + 1.5". The logic "P ⇒ Σ_e R_e⁺ ≤ Vh/2 + O(V) ⇒ deg ≤ F/4 + O(V)" is correct: even V has a perfect matching of the V rows into disjoint
  (cyclically opposite) pairs; odd V leaves one row, bounded by its own sup ≤ (V−3)/2, which is O(V). Likewise "R ⇒ 1/8": Σ_e R_e⁺ ≤ Vh/2 + X.
  Both implications are proved given the conjecture; the conjectures themselves rest only on climbs.
- **F3:** on Theorem C every row has R_e⁺ = 2deg/V = h/2 − (V−3)/(4V), i.e. **h/2 − ¼ + O(1/V)**, not h/2 − O(1/V) (measured 1.334, 1.818,
  2.308, 2.80 at V = 9…15 against h/2 = 1.5, 2, 2.5, 3; X = 0 exactly, Σμ = deg to 3 decimals). A single row reaches 0.94h, 0.87h, 0.93h
  (2.81, 3.49/3.66, 4.64) — reproduced. So both conjectures are tight up to an additive constant, as claimed, but the constant is ≥ 2.6 for P.

## G. Logic and scope (items A3, C4, D3, D4, E2 and the chains)
- "P ⇒ R ⇒ 1/8" (CLAIMS F2): P ⇒ Σ_e R_e⁺ ≤ V(h + C)/2 ⇒ deg ≤ ½ΣR⁺ ≤ Vh/4 + VC/4 = F/4 + [V even]V/8 + O(V). Correct (odd V: one unmatched
  row, ≤ (V−3)/2). P does not literally imply R (R is about Σ(R_e⁺ − h/2)⁺, a different quantity), but both imply the target.
- "A(V) = O(V) ⇒ 1/8" (D4): correct for A′ and A_fix (D1); for the package's A the implication is unproved because N′ ≤ N fails.
- What is proved in this package: A1; B1, B2; C1 with the odd-V fix; C2 with the same fix; C3; D1 (with N′, also with N_fix); the exact
  facts A(13), A(15), A(17) ≥ 1, A(19) ≥ 3 for the package's N and A_fix(13) ≥ 3, A_fix(15) ≥ 4, A_fix(17) ≥ 2, A_fix(19) ≥ 7 (all exact, this
  review); min N′ = 0 on every map ever enumerated (13 maps here, V = 9…19).
- What is conjectured: R, P, A′(V) = 0 (or O(V)); "near-zigzag ⇒ o(F)" is not a theorem.
- Overstatements found: P328 §2 (zigzag theorem, "first proof for mixed signs on that family" — E = 0 on the equivariant family is a
  measurement except where (H) holds); P330–P336 §0 ("rigorous chain … ≤ ¼ min_n N(n)" — not rigorous for the package's N at odd V; and
  "N′ ≤ N" — false); P335 outcome ("in every climb exactly one row exceeds h/2" — climb artefact); P325 §3 V = 11 line (Q = 23); the
  "complete enumeration" claim (thin cells missed); F3's "h/2 − O(1/V)".

## H. Residual risk
- D2: the only non-exact steps are the float prefilter (all float-decided incidences have relative size ≥ 1.1e-9 ≫ 1e-16) and the N evaluation
  code path shared with the witness recomputation (two different implementations agree on every witness). The exact witnesses were re-derived
  from cone tests, not from sign vectors. I did not run a second independent enumeration algorithm; the Zaslavsky count is the certificate.
- Monte-Carlo quantities (C5, E1, F) carry ±0.005 noise; every headline number was re-measured with ≥ 2 × 10⁵ (F: 2 × 10⁶) samples. Exact solid
  angles were not computed.
- The climbs are local; the F numbers are lower bounds on the true maxima of X and of the pair sum.
- SAT: my encoder reproduces every logged value; Q = 23 at V = 11 is a single run (UNSAT for deg ≥ 6 in ~7 min).

## I. The four explicit statements
**(i)** A1 stands as a theorem: 4·deg < F + (p_c − V)/2 + 3q/2 ≤ F + 3q/2 for every vertex map of C(V,4), given Theorem M's steps 1–4, 6 (reviewed
earlier, not in this package). The incidence counts V−2 / 3 / 4 and the (3,3)/(2,4) edge types are verified.
**(ii)** D1 stands as a theorem (deg ≤ F/4 + [V even]V/8 + ¼ min_n N′(n); it follows from B1 alone). C1 stands for even V as stated and for odd V
only with the correction E_e := min(E_e⁽⁰⁾, E_e⁽¹⁾ + ½) (offset 1 leaves two unpaired columns); the flat-limit count must be corrected the same
way (N_fix = min(s0, s1 + 1) at odd V), and the package's bound with min_n N(n) is not proved.
**(iii)** By my own method (exact-arithmetic cell enumeration of all 502,736 cells, completeness certified by Zaslavsky's count, every minimal
cell LP-realisable and re-verified by direct cone tests), **no direction with N(n) = 0 exists for `coreadv2_V13_s31.npy`**; the minimum is 1,
attained in 254 cells, e.g. n = (0.57977, 0.20581, −0.64364, 0.45523). (Corrected count: min N_fix = 3; free matching: min N′ = 0.)
**(iv)** Largest X produced: 2.264 (V = 9), 2.139 (V = 11), 2.575 (V = 13). Largest disjoint pair sum R_e⁺ + R_e′⁺: 5.090 = h + 2.09 (V = 9),
6.139 = h + 2.14 (V = 11), 7.575 = h + 2.58 (V = 13); maps shipped.

## J. Files
`referee-scripts.zip`: `reflib.py` (conventions), `check_A1_B1.py`, `check_A1_numeric.py`, `check_signrule.py`, `sat_frontier.py`,
`check_C5_E1.py`, `check_C4.py`, `exact_enum.py` (exact enumerator + Zaslavsky certificate), `exact_min_stream.py` (V ≥ 17), `compare_v2.py`,
`lp_thin.py`, `lp_witness.py`, `descent.py`, `mc.py`, `climb_F.py`, `climb_B3.py`; `logs/` (every run quoted above); `maps/` (the six F maps).
Run from the zip's folder with `python3 -I <script> …` (scipy for `compare_v2.py`, `lp_*.py`; python-sat for `sat_frontier.py`).
