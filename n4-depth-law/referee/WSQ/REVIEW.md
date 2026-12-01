# Referee report on `review-WSQ-2026-11-30.zip` (Lemma W, Theorem S, statement (Q))

Referee: independent session, 2026-11-30. All programs in `referee-code/` were written from the definitions in
`CLAIMS.md` §0 (and the public repository `laughingbear/topological-degree-n3k3`, folders `n4-neighbourly/`,
`n4-linking/`, `n4-two-removal/`, `n4-bounds/`) **before** the claimant's `code/` was read or run; the claimant's code
was run afterwards only to compare outputs (§6). Exact integer arithmetic everywhere except where stated.

## 0. Verdict table

| Claim | Verdict | How checked |
|---|---|---|
| (F1) n_k independent of u; n_0 = n_4, n_1 = n_3 | CONFIRMED | proof re-derived (wall-crossing argument of n4-neighbourly Lemma 1); exact check on 1500 random maps V = 7..16 at two u each, and on the ten stored maps at five u each |
| (F2) w_v(u) independent of u, = degree of the link map | CONFIRMED | re-derived (§2.1); exact check as above |
| (F3) Σ_v w_v = 4 n_0 + n_1 | CONFIRMED | one-line proof re-derived (§2.1); exact check on all test maps |
| M_4(v) = deg, M_0(v) = deg − w_v | CONFIRMED | exact check on all 1500 + 10 maps (published in n4-neighbourly §3, §4.3) |
| Facet list at a vertex (A_j, B_j; 2V − 6 facets) | CONFIRMED | re-derived from Gale evenness (§2.2) |
| **Lemma W**: \|w_v\| ≤ b = ⌊(V−3)/2⌋ | **CONFIRMED** (proof correct; valid for every V ≥ 5) | line-by-line reading (§2.2); every step of the proof tested exactly on 1500 random maps (`w_random.py`): at u = −K·C_1 + g no counted facet contains 1, adjacent counted B_j have opposite signs; bound never exceeded, attained at every V = 7..16; hill-climb on w_0 |
| Corollary W1: 4 deg + X ≤ V·b ≤ F | CONFIRMED (read as \|4deg + X\|) | arithmetic from F3 + W |
| **S1**: same-sign ⇒ X ≥ V − 3 − w_v | **CONFIRMED** | proof re-derived (§2.3); exact check on 9,824 same-sign maps V = 7..16 |
| **S2 (Theorem S)**: same-sign ⇒ 4 deg ≤ (V+1)b − (V−3) | **CONFIRMED** | proof re-derived; 9,824 same-sign maps incl. hill-climbing to maximise deg; also the same-sign *chirotope relaxation* (SAT, §4.4) is UNSAT one above the bound for V = 8..13 and shows the even-V bound is **not** attained (see below) |
| S3 (odd V: deg ≤ D(V), attained; even V: ⌊(V²−5V+2)/8⌋) | CONFIRMED WITH CORRECTION | arithmetic ok; "known maxima 15, 21 at V = 14, 16" is an overstatement (§3, E3). New: for even V ≤ 18 the same-sign maximum is exactly (V−2)(V−4)/8 (SAT, §4.4), so S2 is not sharp at even V |
| S4 (186 same-sign maps, no violation) | CONFIRMED | `ss.py` re-run reproduces `same_sign.txt` exactly; my own tests are larger and exact |
| S5 (novelty) | NOT REFUTED — nothing found (§7) | web + alphaXiv searches |
| **Section P** (ten profiles) | **CONFIRMED** | recomputed exactly with my own code at five random u each; all ten lines identical to `profiles.txt`; all stated identities hold (`p_profiles.py`) |
| **Q1**: (Q_V) UNSAT above ⌊(V−3)²/4⌋, SAT at it, V = 7..14 | **CONFIRMED** (relaxation statement) | own encoder (different aux-variable scheme), CaDiCaL 1.5.3 **and** Glucose 4 for V ≤ 14 (both solvers agree on all 16 queries); SAT models decoded and re-checked (GP on all 6-subsets, objective recomputed); positive controls with fixed real chirotopes |
| Q2 (controls) | CONFIRMED | all 32 control queries reproduced with my encoder (`q_controls_V7-10.log`) |
| Q3 (arithmetic consequence) | CONFIRMED | re-derived (§2.4) |
| Q4 (unsigned analogue false: 5, 8, 13, 18) | CONFIRMED, and strengthened | own rank-3 encoder gives 5, 8, 13, 18; in addition real integer point sets in R³ reach 5, 7, 10, 18 (> bound in all four cases), so it fails for real maps too |
| Q5 / (Q_15): sum ≥ 37 at V = 15 | **UNSAT (CaDiCaL 1042 s, Glucose 4 2475 s)** — (Q_15) holds in the relaxation; hence max deg on C(15,4) = 21 (new) | own encoder, two solvers; sum ≥ 36 SAT (§4.3) |

Nothing was refuted. The mathematics of Lemma W and Theorem S is correct. The weaknesses are in the wording (§3).

## 1. What was done (summary)

- `core.py`: facets of C(V,4), facet signs in the cyclic-order convention, coordinates by Cramer's rule, n_k, w_v, M_4, M_0,
  all in Python integers.
- `p_profiles.py`: Section P (also computes removal costs c_v = deg − deg(C∖v) to compare with w_v).
- `w_random.py`: Lemma W + F1–F3 + M identities + the individual proof steps of Lemma W, 150 maps per V, V = 7..16, three
  families (uniform random, perturbed torus curves, perturbed cyclic maps).
- `ss_search.py`: same-sign maps: all torus curves (cos pt, sin pt, cos qt, sin qt), 1 ≤ p ≤ q < V, unperturbed and two
  perturbation sizes, then hill-climbing inside the same-sign set to push deg up; checks S1, S2, Lemma W, F3 on each.
  9,824 same-sign maps, V = 7..16, 0 violations; S2 equality only at odd V (torus (p,q) = ((V−1)/2, (V−3)/2) or its mirror).
- `q_enc.py`: own SAT encoder for (Q) (modes sum / m4 / diff; options: GP relations through 0 only, same-sign restriction,
  fix a real chirotope as positive control, end-chain experiments). Model decoding and re-verification.
- `n3_enc.py`: Q4 (rank-3 chirotopes on V−1 points) plus a real-point hill-climb.
- `q_structure.py`, `chain_real.py`, `q_real_max.py`, `alternating_chirotope.log`: experiments for §8.
- Logs: `referee-code/logs/`. Claimant's code re-run: `referee-code/logs/claimant_rerun/`.

## 2. Pen-and-paper checks

### 2.1 (F1)–(F3), M_4, M_0
(F1) is n4-neighbourly Lemma 1 (wall-crossing: crossing the hyperplane of a triangle τ changes k by one on the two facets
containing τ; coherence makes the contributions cancel or swap). (F2): write u = t·C_v + Σ_{x∈τ} α_x C_x for G = v ∪ τ;
the α_x are the coordinates of ū = u mod C_v in the basis of the projected C̄_x, so w_v(u) is the n = 3 count of the
vertex map τ ↦ C̄_τ on the 2-sphere lk(v) at the direction ū. The sign fits: with the link oriented by putting v first,
o_lk(τ)·sign det_3(C̄_τ) = (−1)^p o_G · (−1)^p sign det(C_G) = s_G (p = number of vertices of τ smaller than v), which
is the same convention as n4-bounds (`note/n4bounds.tex`, "Links"). The n = 3 wall-crossing argument then gives
independence of ū, hence of u. (F3): a facet with k(u,G) = 0 is counted at its four vertices, one with k = 1 exactly at
the vertex carrying the negative coordinate, others never: Σ_v w_v = 4n_0 + n_1. All three hold exactly in every test.

### 2.2 Lemma W — line by line
- Facets through 0: F_ij ∋ 0 iff i = 0 (edge {0,1}, partner {j,j+1} with 2 ≤ j ≤ V−2: V−3 facets A_j) or i = V−1
  (edge {V−1,0}, partner 1 ≤ j ≤ V−3: V−3 facets B_j); disjoint lists for V ≥ 5; total 2V − 6. Correct.
- The facets containing 1 are all A_j and B_1. Correct. At u = −C_1 + εg (generic for generic g and small ε: −C_1 lies
  on the hyperplanes spanned by triples containing 1, and g is off them) the 1-coordinate is −1 + O(ε) < 0, so these are
  not counted, whatever the 0-coordinate is. Correct.
- B_j ∩ B_{j+1} = {V−1, 0, j+1}. Correct. The determinant identity det(C_{V−1}, C_0, C_{j+1}, u) = c·det(C_{V−1},C_0,C_{j+1},C_j)
  = d′·det(C_{V−1},C_0,C_{j+1},C_{j+2}) is correct (the other terms vanish); det(C_{V−1},C_0,C_{j+1},C_j) = −D_{B_j} and
  det(C_{V−1},C_0,C_{j+1},C_{j+2}) = +D_{B_{j+1}}, so c·D_{B_j} = −d′·D_{B_{j+1}} with c, d′ > 0: opposite signs. Correct, and the
  sign convention used (B_j written (V−1, 0, j, j+1)) is the one of §0 / Lemma B.
- Counting: the counted facets with sign +1 form an independent set in the path B_2 … B_{V−3} (V−4 vertices), hence at most
  ⌈(V−4)/2⌉ = ⌊(V−3)/2⌋ = b of them, and Σ s ≤ #(+1) ≤ b; symmetric from below. Correct.
- Hypotheses actually used: V ≥ 5 (so the facet list is as stated and the chain is non-empty); all facet minors nonzero
  and u generic — both covered by "all 4×4 minors nonzero". Nothing is missing. The lemma is tight: |w_v| = b occurs at
  every V = 7..16 in random maps and for every vertex of the cyclic maps.
- Numerically the proof's two intermediate statements were verified exactly on 1500 maps (`w_random.log`:
  "proof-step violations: 0").
- Relation to the published Lemma A of n4-two-removal (|deg − deg(C∖v)| ≤ b): the quantities differ. On the ten stored
  maps c_v = deg − deg(C∖v) equals w_v for six maps and differs for four (e.g. `V12_d7`: w = 3 everywhere, c_v ∈ {1,2,3}),
  see `p_profiles.log`. So Lemma W is a new statement with the same alternation idea. It also improves, on C(V,4), the
  published general link bound 4|w_v| ≤ max(p_v,q_v) + (V−1) − 4 ≤ 3V − 11 of n4-bounds (Gauss–Bonnet).

### 2.3 Theorem S — line by line
S1: u_± = C_v ± εg. In the basis of G = v ∪ τ, u_± = (1 ± ε g_v)C_v ± ε Σ g_x C_x, so k(u_±,G) = number of negative g_x
(x ∈ τ) resp. of positive ones: κ_− = 3 − κ_+. Since every s_G = +1, n_1(u_+) = #{G : k = 1} ≥ #{G ∋ v : κ_+ = 1} and
n_1(u_−) ≥ #{G ∋ v : κ_+ = 2}; #{κ_+ = 0} = w_v(g) = w_v and #{κ_+ = 3} = #{κ_− = 0} = w_v(−g) = w_v by (F2). The four
classes partition the 2V−6 facets at v, so 2X ≥ 2V − 6 − 2w_v. Correct. (The inequality uses "all +1" only to drop the
facets not containing v and those with κ ∈ {1,2} of the other type; a general version would carry a correction by the
negative facets with k = 1.)
S2: 4deg = Σ_v w_v − X ≤ Σ_v w_v + min_v w_v − (V−3) ≤ (V+1)b − (V−3). Correct (deg ≥ 0 after the reflection).
S3: odd V: (V+1)(V−3)/2 − (V−3) = (V−1)(V−3)/2, so deg ≤ (V−1)(V−3)/8 = D(V). Even V: (V+1)(V−4)/2 − (V−3) = (V²−5V+2)/2.
Values 3, 6, 10, 16, 22 at V = 8..16: correct. Equality in S2 at even V would need 4deg = (V²−5V+2)/2; at V = 8, 10, 12 this
is not divisible by 4, so equality is impossible there (consistent with "equality only on cyclic-type maps"); at V = 14, 16
it would mean deg = 16, 22 — excluded in the relaxation by my SAT runs (§4.4).

### 2.4 Section Q arithmetic
2deg = M_4 + M_0 + w_v follows from M_4 = deg and M_0 = deg − w_v. With (Q_V): 2deg ≤ ⌊(V−3)²/4⌋ + b; odd V:
(V−3)²/4 + (V−3)/2 = (V−1)(V−3)/4 ⇒ deg ≤ D(V); even V: (V−2)(V−4)/4 + (V−4)/2 = V(V−4)/4 ⇒ deg ≤ V(V−4)/8 (= 17.5 → 17
at V = 14). With +1 on the right at odd V: deg ≤ D(V) + 1/2 ⇒ deg ≤ D(V). All correct. Note (Q_V) is, for real maps,
equivalent to w_v ≥ 2deg − ⌊(V−3)²/4⌋ at every vertex; at odd V with deg = D(V) this forces w_v = b for all v, and then
X = Vb − 4D(V) = b (consistent with the cyclic maps: X = b in `same_sign.txt`).

## 3. Errors, missing hypotheses, overstatements, unclear sentences

E1. §0 "V ≥ 7": Lemma W and S1–S3 are valid for V ≥ 5 (V = 6 needs a choice of the cyclic order, as in n4-linking).
Not an error, but the least V should be stated per statement.

E2. §0: "the closing edge written (V−1, 0)" — fine, but the text should say explicitly that this is the convention under
which s_G = sign det (Lemma B) and that the normalisation is o = +1 on {0,1,2,3}; otherwise deg is only defined up to sign.

E3. S3: "the known maxima there are 3, 6, 10, 15, 21" (V = 8..16). Only 3, 6, 10 are known maxima (n4-neighbourly for
V ≤ 10, n4-two-removal Theorem T for V ≤ 13). For V = 14 and 16 the values 15 and 21 are the best known constructions;
Theorem T is open for V ≥ 14. Replace by "the best known values". The same remark applies to Q3 "(known: 15)".

E4. Corollary W1 is stated as "4·deg + X ≤ V·b"; since deg can be negative it should read |4·deg + X| ≤ V·b (what is proved).

E5. S4 says "equality in S2 only on the cyclic-type maps": true in the sample, but at even V equality is arithmetically
impossible for V = 8, 10, 12 and (by §4.4) impossible in the relaxation for V = 14, 16; the sentence should say that
equality is only observed/possible at odd V.

E6. S4 is floating point (`profile(C, exact=False)`); `ss.py` also silently handles degenerate torus configurations
(38 of the 202 unperturbed (p,q) curves have exactly-zero facet minors, e.g. V even with p, q odd gives C_{i+V/2} = −C_i;
numpy then warns "divide by zero"). I verified that none of the 186 maps it reports as tested is degenerate, so the log
is sound, but the script should reject maps with a zero minor explicitly. My own same-sign test is exact.

E7. Q1: "the alternating chirotope attains it at odd V" (asked in item 3 of the request): true **up to reorientation and
relabelling**. The chirotope of the cyclic maps is the alternating chirotope up to reorientation (checked for V = 9, 11, 13,
`alternating_chirotope.log`); the plain moment curve (1, t, t², t³) in natural order has deg = 0 and M_4 + M_0 = 0 (all
points in a half-space). The sentence should say "the chirotope of the cyclic maps (alternating up to reorientation)".

E8. (Q_V) "is tight at odd V" is right. At even V the bound ⌊(V−3)²/4⌋ = 2D(V) is attained in the *relaxation* (SAT
models with M_4 = M_0 = D(V) at V = 8..14) but no real map attaining it is exhibited; the cyclic even maps give only
2D(V) − b (e.g. 25 at V = 14). The text should not suggest tightness at even V.

E9. Q3: the conclusion "deg ≤ D(V)" from (Q_V) + Lemma W needs Lemma W for *real* maps (it is not encoded in the
relaxation); this is fine but should be said: the SAT result alone bounds M_4 + M_0, and the step to deg uses the real
identity 2deg = M_4 + M_0 + w_v.

E10. Q1: "One encoder, one solver, no proof files" — now two encoders and two solvers (§4), still no checked DRAT proofs
(I could not run a proof checker in this environment, see §4.5).

E11. Unclear: in (F2) "the v-coordinate may have any sign" should be placed in the definition of w_v(u), not in the
parenthesis; and "map on a 2-sphere into R⁴/R·C_v" should say "into (R⁴/R·C_v) ∖ 0, degree of the induced map to S²".

E12. Q4's statement is about rank-3 chirotopes; it should say that the same holds for real maps (it does: §4.2), otherwise
a reader may think the failure is an artefact of non-realizable chirotopes.

E13. S5 "we know no source" — see §7; I found none either, but note the published self-prior-art: n4-bounds already
defines w_v and bounds it by Gauss–Bonnet (weaker), and n4-two-removal Lemma A proves the same bound b for a different
quantity (c_v) by the same alternation argument; Lemma W should cite both.

## 4. Computations for (Q)

### 4.1 Encoder (own)
Variables x_S for sorted 4-subsets (chirotope sign), 3-term Grassmann–Plücker relations for every 6-subset and every
2-subset σ of it (15 per 6-subset, 16 six-literal clauses each: the three terms are not all equal). Objective over the
(V−3)(V−4)/2 cells G = (i,i+1,j,j+1) ⊂ {1..V−1}: y_t = χ(G with g_t → 0); term = χ(G)·[y_0 = y_1 = y_2 = y_3]. One-sided
auxiliaries: p_G → (x_G ∧ all y) ∨ (x_G ∧ all ¬y), and (¬x_G ∧ all y equal) → m_G; totalizer for Σp + Σ¬m ≥ K + #cells.
This is sound in both directions (UNSAT ⇒ no chirotope with sum ≥ K; every SAT model is decoded and its objective and all
GP relations recomputed directly — always consistent). Positive controls: fixing the chirotope of the stored maps
`V12_d10_57`, `V12_d9_5cheap`, `V11_d8` gives SAT exactly at their exact M_4(0)+M_0(0) = 17, 15, 12 and UNSAT one above,
and m4 exactly at their degree (`q_positive_controls.log`). The claimant's `q.py` uses two-sided ANDs/XNORs and a
totalizer; clause counts agree up to the auxiliary scheme (e.g. V = 14: 728,183 vs 722,810).

### 4.2 Results (CaDiCaL 1.5.3 via python-sat 1.9; second solver Glucose 4)

| V | bound B = ⌊(V−3)²/4⌋ | sum ≥ B | sum ≥ B+1 (CaDiCaL) | sum ≥ B+1 (Glucose 4) | claimant |
|---|---|---|---|---|---|
| 7 | 4 | SAT | UNSAT 0.0 s | — | same |
| 8 | 6 | SAT | UNSAT 0.0 s | — | same |
| 9 | 9 | SAT | UNSAT 0.0 s | — | same |
| 10 | 12 | SAT | UNSAT 0.1 s | — | same |
| 11 | 16 | SAT | UNSAT 0.4 s | UNSAT 0.6 s | same (12 s) |
| 12 | 20 | SAT | UNSAT 4.5 s | UNSAT 5.3 s | same (63 s) |
| 13 | 25 | SAT (14 s) | UNSAT 28 s | UNSAT 22 s | same (233 s) |
| 14 | 30 | SAT (41 s) | UNSAT 261 s | UNSAT 511 s | same (874 s) |
| 15 | 36 | SAT (241 s) | UNSAT 1042 s | UNSAT 2475 s | not run |

Controls Q2 (max M_4 = 3, 3, 6, 6; max M_4 − M_0 = 2, 2, 3, 3 at V = 7..10): all 32 queries reproduced
(`q_controls_V7-10.log`; the claimant's "V=10 diff≥4 UNSAT 72 s" takes 0.9 s with my encoding).
Q4 (`n3_unsigned.log`): max N = 5, 8, 13, 18 at V = 7..10 with my rank-3 encoder; real integer points in R³ found by
hill-climbing reach 5, 7, 10, 18, all above ⌊(V−3)²/4⌋ = 4, 6, 9, 12.

### 4.3 V = 15
`sum ≥ 37` at V = 15 with my encoder (1,211,331 clauses + cardinality, 75,075 GP relations, 66 cells) and CaDiCaL 1.5.3:
**UNSAT with CaDiCaL 1.5.3 in 1042 s and, independently, UNSAT with Glucose 4 in 2475 s** (`q_sum_V13-15_cadical.log`,
`q_sum_V15_glucose.log`); "sum ≥ 36" is SAT (241 s; the cyclic map attains 36, so the bound is tight at V = 15 too).
So (Q_15) holds in the chirotope relaxation. Consequence (Q3 + Lemma W): deg ≤ (36 + 6)/2 = 21 = D(15) for **every** map on
C(15,4), so the maximal degree on C(15,4) is exactly 21. This is new (Theorem T of n4-two-removal, the previous route to
the maximum, is open for V ≥ 14; V = 14 is still open: Q1 gives only ≤ 17 there). As with the claimant's results it rests on
unchecked UNSAT answers (two solvers, one encoder of mine, one of the claimant's for V ≤ 14).
A V = 16 run ("sum ≥ 43", CaDiCaL) was started; it had not finished when this report was packed (see
`q_sum_V16_cadical.log`; empty = still running at packing time). From the growth factor (≈ 7–10 per step: 4.5, 28, 261,
1042 s) I expect 2–4 hours for V = 16 and a day for V = 17 on this 2-core machine with the plain encoding.
Encoding advice for larger V: (i) the one-sided
auxiliaries above (already 10–15× faster than the two-sided ones at equal solver); (ii) restricting the GP relations to the
6-subsets containing 0 (a weaker relaxation, C(V−1,5)·15 instead of C(V,6)·15 relations, i.e. a fraction 6/V of them) keeps
soundness of UNSAT — but I did not test whether it stays UNSAT; (iii) one symmetry can be broken: reorienting element 0
leaves the objective invariant, so x_{0123} = true may be added (option `sym=1`); (iv) cube-and-conquer on the signs of
the cells' χ(G) is natural since the objective depends on them directly; (v) DRAT logging via `with_proof=True` is
available in python-sat for CaDiCaL if certificates are wanted.

### 4.4 Same-sign relaxation (new, cheap, and informative for Theorem S)
Adding the unit clauses χ(F_ij) = +1 for all V(V−3)/2 facets (option `ss=1`) and asking M_4(0) ≥ K:

| V | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| S2 bound | 3 | 6 | 6 | 10 | 10 | 15 | 16 | 21 | 22 | 28 | 29 | 36 |
| max M_4 in the same-sign relaxation | 3 | 6 | 6 | 10 | 10 | 15 | **15** | 21 | **21** | 28 | **28** | 36 |
| cyclic construction D(V) | 3 | 6 | 6 | 10 | 10 | 15 | 15 | 21 | 21 | 28 | 28 | 36 |

(all queries ≤ 20 s; `q_samesign_m4*.log`). So for same-sign maps the maximal degree on C(V,4) is exactly D(V) for
every V ≤ 19, odd and even: Theorem S is sharp at odd V and off by one at even V ≥ 14. This also confirms S2 (and hence
Lemma W + S1 as a package) by a completely different method for V ≤ 19.

### 4.5 Not done
No DRAT proofs were checked (a proof checker could not be run in this session). Nothing for (Q) beyond V = 15.

## 5. Section P
`p_profiles.log` reproduces all ten lines of `profiles.txt` exactly (p, q, n_0..n_4 at five random u, w_v, Σw, b), and
verifies n_0 = n_4, n_1 = n_3, Σw = 4n_0 + n_1, |w_v| ≤ b, M_4(v) = deg, M_0(v) = deg − w_v and (Q) at every vertex for all ten.
The claim about the high-degree non-cyclic maps holds: V11_d8, V12_d9_5cheap, V12_d9_S, V12_d10_57, V14_d15_86, V14_d15_84
have q = 13, 15, 15, 15, 17, 20 negative facets and X = 1, 1, 1, 2, 2, 1. (V12_d8_w4, degree 8, has X = 0 and q = 19; it is
not in the claim's list.) Additional data (M_4 + M_0 per vertex, removal costs c_v) are in the log.

## 6. Claimant's code, run afterwards
- `prof.py maps.json`: output identical to `logs/profiles.txt`.
- `ss.py`: output identical to `logs/same_sign.txt` (plus two numpy divide-by-zero warnings, see E6).
- `n3.py 7..10`: identical to `logs/rank3_unsigned.txt`.
- `q.py`: read, not re-run (my runs cover all its queries; its encoding is sound: GP as 16 clauses per relation, cells
  1 ≤ i ≤ V−4 < j+1 ≤ V−1 complete, 'diff' = P4 + N0 vs N4 + P0 correct).
Independence: my `core.py`/`q_enc.py` were written before reading `code/`; the facet convention (B_j may appear as
(j, j+1, V−1, 0), an even permutation) and the Cramer sign rule agree.

## 7. Prior art (searched 2026-11-30)
Searched (web search + alphaXiv discovery + reading arXiv:2611.34336 and 2610.29808): "linking number polygon antipodal
image bound edges", "weaving patterns oriented matroids rank 4", "multi-fans vertex map cyclic polytope link degree",
"maximum linking number two polygons m n edges", "Mikhalkin Orevkov maximally writhed links", and the alphaXiv query
"topological degree fewnomial cyclic polytope linking number vertex map oriented matroid".
- Bihan 2611.34336: Theorem 1 (|deg| ≤ ½·#sign-change facets), Theorem 2 (|deg| < ½ M(n,N)), and for n = 2 the remark
  that a same-sign linear combination forces deg = 0. No statement about same-sign facet orientations for n ≥ 3, no link
  bound, nothing like (Q).
- Pach–Pollack–Welzl (weaving patterns): perfect weavings of ≥ 4 lines are not realizable; related in spirit (over/under
  alternation along a line) but no bound of the (Q) type.
- Mikhalkin–Orevkov (maximally writhed links), J. Viro (self-linking in RP³), DeTurck–Gluck (linking integrals in Sⁿ):
  already cited in n4-linking; none contains a bound on lk(Γ,−Γ) by the number of sticks or a vertex-link bound.
- Intersections of two polygons (Ackerman–Keszegh–Rote; Günther): unsigned planar crossing counts, not applicable.
- Within the claimant's own repository: n4-bounds defines w_v and bounds it by Gauss–Bonnet (weaker than W);
  n4-two-removal Lemma A proves |deg − deg(C∖v)| ≤ b with the same alternation argument (different quantity, see §2.2).
I found no source for Lemma W, Theorem S or (Q). Abstract-level search only; not exhaustive.

## 8. Toward a proof of (Q), and possible reasons for failure
1. Reformulation. In the contraction at 0 (vectors mod C_0, on S²) the path π̄ = (C̄_1, …, C̄_{V−1}) has V−2 geodesic
   edges; a cell G = (i,i+1,j,j+1) has ±C_0 in its cone iff arc a_i meets the antipode −a_j, and then s_G = χ(G) =
   ε_G·o_G with ε_G = ± according to whether +C_0 or −C_0 is in the cone (over/under in the direction C_0) and
   o_G = χ̄(i,i+1,j+1) the planar orientation of the crossing. So M_4 + M_0 = Σ_{antipodal crossings} ε_G o_G is the signed
   crossing count of the path with its own antipode in the projection from the vertex x_0 of Γ — a "degenerate diagram"
   of the link Γ ∪ −Γ (the two edges at C_0 collapse to points) — and (Q) says it is at most ⌊(V−3)²/4⌋.
   Pure-chirotope form: M_4 + M_0 = Σ_G χ(G)·[χ(0bcd) = χ(a0cd) = χ(ab0d) = χ(abc0)] (a<b<c<d = G), M_4 − M_0 = w_0 =
   −Σ_G χ(0bcd)·[same] (the common value).
2. The extremal pattern is a checkerboard (`q_structure.log`): for the cyclic maps a cell (i,j) crosses iff i ≡ j (mod 2),
   all with s = +1, odd i under (M_4) and even i over (M_0); the count is C(m+1,2) + C(m,2) = m², m = (V−3)/2. So the bound
   is "two cliques on the parity classes of the edges", not a Turán-type bipartite bound, and the unsigned count can be
   almost everything (Q4: 18 of 21 cells at V = 10). Any proof must use the signs.
3. The obvious induction fails. Removing the end vertex V−1 removes the chain of V−4 cells {i,i+1,V−2,V−1} and lowers the
   bound by exactly b, so (Q_{V−1}) ⇒ (Q_V) would follow if the chain contributed ≤ b. For M_4 alone this is Lemma W's
   argument (adjacent crossing cells with the same ε have opposite s). But with ε alternating along the chain the signs
   can all agree: the algebra gives s_G s_{G′} = −ε_G ε_{G′} for adjacent crossing cells. SAT shows the chain can be full
   (V−4 = 2b or 2b−1 > b) at V = 8..12, even both end chains simultaneously (`q_chain_experiment.log`), and a real map at
   V = 9 has chain sum 4 > b = 3 (`chain_real.log`). Removing an interior vertex is no better (the published Lemma A
   bounds the change of M_4, not of M_4 + M_0). So (Q) needs a global argument, or a stronger inductive hypothesis.
4. What a proof might look like. (Q) is equivalent to lk(Γ,−Γ) ≤ ⌊(V−3)²/4⌋ + w_0; by n4-two-removal §6, M_4(0) = ℓ(π)
   counts the crossings where π passes under −π; the statement is symmetric in over/under only after adding w_0. A
   Gauss–Bonnet-type identity for the link map (n4-bounds Step 4: 4w_v = 2Σ_{e∋v} w_e − (p_v − q_v)) expresses w_0 through
   edge windings; combining it with 2deg = M_4 + M_0 + w_0 might turn (Q) into a statement about the edge windings w_e at 0,
   which are bounded (|w_e| ≤ (m_e − 1)/2-type bounds). I did not carry this through.
5. Why it might fail for larger V. (Q) is strictly stronger than deg ≤ D(V): it forces w_v ≥ 2deg − ⌊(V−3)²/4⌋ at every
   vertex. Several natural strengthenings of the two-removal statement held for all small V and failed at the next size
   (n4-two-removal §4). The relaxation being tight at every V ≤ 14 (SAT models at the bound exist, with M_4 = M_0 = D(V) at
   even V, which no known real map achieves — my hill-climb only reaches 5, 8 at V = 8, 10 against bounds 6, 12) means the
   constraint is active in the chirotope world; whether real maps ever reach it at even V is open and would be a good
   test: a real map with M_4 + M_0 = 6 at V = 8 (deg 3, w_v = 0, or deg 4 which is impossible) would settle it.
6. Side result worth stating: in the same-sign relaxation the maximal M_4(0) equals D(V) for all V ≤ 19, so the same-sign
   maximal degree on C(V,4) is (V−1)(V−3)/8 (odd) and (V−2)(V−4)/8 (even) up to V = 19, with Theorem S giving the odd case
   for all V. A proof of the even case for all V would need one more unit than S2 gives; parity of X or of Σ w_v might do it.

## 9. Files delivered
`REPORT.md`; `referee-code/*.py`; `referee-code/logs/*` (own logs), `referee-code/logs/claimant_rerun/*`;
`referee-code/maps_claimant.json` (copy of the claimant's maps, needed by the scripts). Run everything with
`python3 -I <script> …` from `referee-code/` (python-sat ≥ 1.8 needed for `q_enc.py`, `n3_enc.py`).
