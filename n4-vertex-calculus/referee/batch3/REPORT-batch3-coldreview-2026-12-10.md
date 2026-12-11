# Cold review of batch 3 (P337–P346, 2026-12-10) — referee report

Package: `batch3-review-2026-12-10-pkg.zip`, SHA256 `9c98ed65…787b` (verified). Read in the README order. Everything below was checked with my own code (`referee-scripts-batch3.zip`: `mylib.py`, `mylocal.py`, `t0`–`t9`); the batch-2 enumerator was used only as the exact oracle, and its witnesses were re-verified with my own exact rational code. Conventions: facets = disjoint edge pairs, s_t = sign det with both edges in cyclic direction (same as the oracle's), deg = Σ s_t[u ∈ cone], h = ⌈(V−3)/2⌉, k = (V−3)/2 for odd V.

## Summary verdicts

| item | verdict | one line |
|---|---|---|
| H1 | CONFIRMED | lk(Γ,−Γ) = ±2·deg; reproduced by an independent linking-number computation (stereographic projection + planar crossing count), never via Theorem L |
| H2 | CONFIRMED | Laplace factorisation and sweep sign are correct |
| H3 | CONFIRMED WITH FIXES | alternation bound correct (and W_e⁺ = p + m with *equality*); the stated chart criterion for −n ∈ T_k has the wrong sign |
| H4 | CONFIRMED WITH FIXES | identity correct; the [V even] term must be V/2, not V |
| F1 | CONFIRMED | control reproduced: M⁺ = 13.567, 16.130, 17.521, 17.848, 17.982 → 18 |
| L1 | CONFIRMED (PROVED) | 0 failures on 1192 random vertices (V = 7…15, even V included) and all 246 package vertices |
| L2 | CONFIRMED (PROVED) | \|w_v\| ≤ k, 0 violations; \|crossing count\| = \|w_v\| at 1438/1438 vertices; tight on Theorem C; even-V version \|w_v\| ≤ (V−4)/2 |
| L3 | CONFIRMED (PROVED) | 0 violations on 116 random maps + 18 package maps; Σ_e σ⁻_e = 2·deg everywhere |
| R1 | CONFIRMED WITH FIXES | "⇐" proved; "⇒" needs w_v = k; factor-2 slip; the "4k²" line is wrong (should be 2k²; the conclusion 1/4 survives) |
| N1 | CONFIRMED | all six rows of the P339 table reproduced from the shipped maps (incl. X and the pair column); own annealer finds exactly 13/23/36 at V = 9/11/13 and nothing better |
| N2 | CONFIRMED | fx = [1,1,1,1,2,1,2,2,2,1,1], min N′ near C_v = [1,1,1,1,2,1,2,2,3,1,1], margins 3.10e−4 / 2.52e−5, exact min N′ = 0 in 28,918 / 141,306 cells |
| N3 | CONFIRMED | lune excess +1/+3/+3/+4/+5 at V = 13/15/17/19/17; Theorem C equality pattern at V = 9…17 |
| N4 | CONFIRMED | argmin maxrow 14, argmax cos 12, argmin fixP+fixQ 7, argmax w_v 6, argmin fixQ 5 (of 17) |
| E1 | CONFIRMED (maps) / NOT CHECKED (controls) | v2_V13: 34,014 zero cells; v3_V11: 16,296; v3_V13: 54,246; control maps not in package |
| E2 | CONFIRMED | V = 13: 187,998 / 502,736; V = 15 (streamed by me): 3,826,136 / 11,027,940 = 34.7 %, min N_fix = 4; V = 17 NOT CHECKED |
| E3 | NOT CHECKED (maps absent) — but see the new maps below | |
| E4 | CONFIRMED | per-vertex vector reproduced; two witnesses (near C₁, C₃) verified in exact rational arithmetic, N′ = 0 |
| E5 | CONFIRMED | all eight fx vectors identical to the table; min fx = 1 on s607, s608 |
| E6 | CONFIRMED | Theorem C structure at V = 9…17; survey columns (vertices 0 on 13 / 1 on 4; edge midpoints 0 on 15, 1 and 2 on s607/s606) |
| S1 | see §S | several overstatements, listed |
| S2 | CONFIRMED (as an implication between conjectures) | but the premise "(V1′) with c = 1" is now REFUTED at V = 13 and V = 15 (below) |
| S3 | CONFIRMED | vertex form checked at 946/946 vertices (odd and even V) |

**New result of this review (counter-evidence, verified):** the statement "(V1′) with c = 1 survives at V = 11–17" (P342 §3, §6; P346 §6) is **false at V = 13 and V = 15**. My annealer (surrogate Σ_v (2 − fx(v))⁺, degree floor deg ≥ D − (k−1) as in P343/P344) found near-extremal maps with fx(v) ≥ 2 at **every** vertex: `v1p_near_V13_or.npy` (deg 11, q 17, fx = [2,4,3,2,2,2,2,3,4,5,4,2,7]) and `v1p_near_V15_th2_or.npy` (deg 16, q 25, fx = [3,3,2,4,4,4,3,6,4,2,2,2,2,2,2]). Since N′ in any cell adjacent to ±C_v is ≥ fx(v), no vertex cell has N′ ≤ 1 on these maps (my prober confirms min N′ near C_v = fx(v) at every vertex). Margins: min |λ| = 2.2e−3 / 1.2e−4, min |det| = 1.5e−3 / 3.8e−4, fx stable under 10⁻⁷ perturbations. The exact enumeration of the V = 13 map gives **min N′ = 0 in 7,426 / 502,736 cells (1.5 %)**: A″ survives, but this is by far the lowest zero share of any map enumerated so far (the authors' hardest V = 13 map had 20.6 %). Edge midpoints still have an N′ = 0 cell on both maps. At V = 11 (300 s) and for fx ≥ 3 at V = 13 (240 s) my attack did not succeed (best min fx = 1 and 2 respectively).

---

## 1. Hand proofs

### H1 — CONFIRMED
∂F_n = −Γ: the [n, −C_v] edges cancel pairwise. Arc g = (c,d) meets Δ(n,−a,−b) iff n = λ_a a + λ_b b + λ_c c + λ_d d with all λ > 0 (the intersection point is λ_c c + λ_d d); the sign is sign det(n,−a,−b,d−c) = (λ_c+λ_d)·det(a,b,c,d) (I recomputed the two permutation signs). Adjacent/equal edges need n in a 3-dimensional span — excluded by genericity. Each unordered facet appears twice in Γ·F_n, so Γ·F_n = 2·Σ_t [n ∈ T_t] s_t = 2·deg (Theorem L). Γ ∩ −Γ = ∅ generically, H₂(S³) = 0, so lk is well defined and equals Γ·F_n. **Independent numerical check:** I sampled both polygons (80 points per arc), stereographically projected from a random point, and counted signed crossings in a random planar projection: |lk| = 2|deg| in every case (random V = 6…11, the P339 V = 11 maximiser: lk = −14 vs 2deg = 14, Theorem C V = 9: lk = −12 vs 12). My conventions give lk = −2·deg uniformly — a global orientation convention, as the record says. *Not checked:* the literature claim "the polygon-linking conjecture lk(A,B) ≤ mn/4 / proved mn/2" (no reference given).

### H2 — CONFIRMED
det(a,b,c,d) = det(a,b,c′,d′) (column operations), block-diagonal in an adapted orthonormal basis, so det = det_U(a,b)·det_{U⊥}(c′,d′) with the stated orientation. The U⊥-component of the arc point (1−s)c + sd is (1−s)c′ + sd′, sweeping the angle from c′ to d′ monotonically, of size < π unless c′ ∥ −d′ (non-generic). ✓

### H3 — CONFIRMED WITH FIXES
Derivation: n ∈ T_k ⟺ n − λ_a a − λ_b b = z ∈ f_k; z ∈ Σ_{θ_n}, north, chart(z) = P_n − (λ_a a + λ_b b)/sin φ_n ∈ P_n − S_e ✓ (numerically 253/253 north crossings). For −n: z = −n − λ_a a − λ_b b lies in the **south** and, with the chart as defined (x ↦ Π_U(x)/|⟨x,w_θ⟩|), chart(z) = −P_n − (λ_a a+λ_b b)/sin φ_n. **Correct criterion: −n ∈ T_k ⟺ θ_n + π ∈ I_k and Q_k ∈ −(P_n + S_e)** (equivalently −Q_k ∈ P_n + S_e). The record's "Q_k ∈ P_n + S_e" is wrong: numerically right in 161/302 southern crossings (chance), the corrected one in 302/302. The three limits in the record do not distinguish the two versions, which is presumably how the slip survived. The **alternation bound is correct**: north/south positive crossings are up/down crossings, W_e⁺(n) = p + m holds with **equality** (3000/3000 rows; a pointed cone cannot contain both n and −n), p, m ≤ ⌈r_e/2⌉ ≤ h, hence (W_e⁺ − h)⁺ ≤ min(p,m) (0 violations).

### H4 — CONFIRMED WITH FIXES
N′ = Σ_e (W_e⁺ − h) + deficit, Σ_e W_e⁺ = 2|W∩P| = 4·deg + 2|W∩Q| (B1): N′ = 2|W∩Q| + deficit − (Vh − 4·deg) ✓ (checked on 240 random (map, n) pairs, V = 6…13). **Fix:** Vh = F for odd V but Vh = F + V/2 for even V (V = 8: Vh = 24 = F + 4, not F + 8). So **slack = Vh − 4·deg = F + [V even]·V/2 − 4·deg**; the record's "F + [V even]·V" is wrong on 120/120 even-V samples and contradicts D1's V/8 term. P339 §1 repeats the slip inside an O(V), harmless there. The consequences (i)–(iii) of §4 are correct; I also verified the "antipodal-or-self-crossing, never both" argument (two short arcs on S² cannot meet each other and each other's antipode).

### F1 — CONFIRMED
(a) det is linear in the n-coordinate column, so det(Γ^ε_t) = ε·det(Γ_t): signs unchanged; the cone coefficients of n scale by 1/ε, so W_n is unchanged ✓ (verified at ε = 1, 10⁻¹, …, 10⁻⁴). (b) Cleaner than the record's "half-space" heuristic: (p,h) ∈ cone(C^ε_t) ⟺ (p, h/ε) ∈ cone(C_t), so for h > 0 the indicator tends to [n ∈ cone(C_t)] and for h < 0 to [−n ∈ cone(C_t)]; by dominated convergence μ_t → ½[t ∈ W_n] (n generic, not on ∂cone). (c) μ_t = ½ E_u[t ∈ W_u], so M⁺ = ½ E_u|W_u ∩ P| exactly. Hence sup_Γ M⁺ = ½ sup_{Γ,n}|W_n ∩ P| (a supremum: the flat maps approach it). **Control reproduced** on `flat_V13_random_s5_or` (|W_{e₄}| = 50, |W_{e₄} ∩ P| = 36, deg 11, q 20): MC M⁺ (400k directions) = 13.567, 16.130, 17.521, 17.848 at ε = 1, 0.1, 0.01, 0.001 (record: 13.57, 16.13, 17.52, 17.85) and 17.982 at ε = 10⁻⁴; M⁺ − M⁻ = 11.000 throughout.

## 2. Vertex lemmas (the reviewable core)

### L1 — CONFIRMED, PROVED
Proof checked line by line: for t ∌ v membership is δ-independent by genericity; for t ∋ v, projecting C_v + εδ = Σλ to C_v^⊥ gives (λ_a,λ_b,λ_c) = ε·(coordinates of δ in the projected basis) and λ_v = 1 − O(ε) > 0; −n ∈ cone(C_t) forces λ_v ≈ −1 < 0. B1 at n gives 2·deg = fixP − fixQ + w_v; δ-independence of w_v follows. **Numbers:** 0 failures at 1192 vertices of 116 random maps (V = 7, 8, 9, 10, 11, 12, 13, 15) and at all 246 vertices of the 18 package maps (the record's "227" is the count without `adv_V19`; note `p344/V11_s603_fromCE.npy` is byte-identical to the P343 counterexample). Corollary P⁺ − Q⁺ = deg − w_v: 0 failures. δ-independence: 8 random δ per vertex, always equal. *Wording fix:* the corollary comes from Theorem L at u = −C_v + εδ (giving P⁻ − Q⁻ = deg), not "u = C_v"; at u = C_v + εδ one gets deg = P⁺ − Q⁺ + w_v directly.

### L2 — CONFIRMED, PROVED (with the even-V version)
Checked: 4k link triangles for odd V (2(V−3)); δ = −B is at positive distance from every B-cone (a nonneg. dependence of B, x, y would contradict independence), so the perturbed δ sees no B-triangle; −B ∈ cone(A,x,y) ⟺ arc xy meets J = short arc (−B, −A); I recomputed the sign: with z ∈ J the crossing point, det(A,x,y) = norm·(G-coordinate of z perpendicular to A, on B's side), which is < 0 on J, so sign det(A,x,y) = −(crossing direction) — one fixed sign per fan, as claimed; the first base edge starts at B ∈ G and meets G nowhere else; the remaining path has V−4 edges, each meeting G at most once; consecutive transversal crossings of a great circle alternate. Hence |w_v| ≤ ⌈(V−4)/2⌉, i.e. **|w_v| ≤ k for odd V and |w_v| ≤ (V−4)/2 = h − 1 for even V**. The identification w_v = degree of the vertex-link map S² → S² (induced orientation) is correct: s_t = sign det(C_v, induced order of t∖v) up to the fixed sign of the basis. **Numbers:** |w_v| ≤ bound at all 1438 vertices examined (max |w_v| seen on random maps: V = 7: 2, 9: 1, 11: 2, 13: 2, 15: 2; even V = 8: 1, 10: 2, 12: 3 ≤ (V−4)/2 ✓); |crossing count| = |w_v| at 1438/1438; alternation never failed; Theorem C has w_v = k at every vertex for V = 9, 11, 13, 15, 17. *Discrepancy:* max |w_v| = k on **6** of the 17 adversary maps by my count (v3_V13, s604, s605, s606, s607, s608), not 9; tightness is established by Theorem C anyway.

**Is L2 "the n = 3 analogue of the 1/8 statement for the vertex-link sphere"?** As a statement about these particular 2-spheres, yes: the link of v is a double fan over a path with T = 4k triangles, w_v is the degree of the link map with the induced orientation, and L2 reads |deg(link)| ≤ T/4 with equality attainable (Theorem C). It is *not* a statement about ∂C(V,3) or about general triangulated 2-spheres, and nothing in the package addresses those; "settled for these spheres" is accurate, "the three-dimensional analogue of the 1/8 conjecture" should be read as an analogy and worded so.

### L3 — CONFIRMED, PROVED
−C_v ∈ cone(e ∪ f) ⟺ f meets T⁻ = Δ(−C_v,−C_a,−C_{a+1}) ⊂ S_{e,v} (same computation as H1/H3); S_{e,v} is the pencil sphere Σ_θ of e at the pencil angle of C_v, T⁻ lies in its "south", so by H3 positive facets of row e with −C_v in their cone are down-crossings of S_{e,v}; the two arcs at v = c_i touch S_{e,v} only at C_v; the sub-paths have i−1 and 2k−1−i arcs; alternation gives ≤ ⌈(i−1)/2⌉ + ⌈(2k−1−i)/2⌉ = k (i even) / k−1 (i odd), including the boundary cases i = 0, 2k. Same for T⁺. **Numbers:** 0 violations of σ⁻_e(v) ≤ bound and σ⁺_e(v) ≤ bound over every (row, vertex) pair of 116 random maps and 18 package maps; Σ_{e∌v} σ⁻_e(v) = 2·deg at every vertex; Σ_e bound_e = 2k² ✓.

### R1 — CONFIRMED WITH FIXES
(i) *Factor 2:* Σ_e (σ⁺_e + σ⁻_e) = **2**(fixP − fixQ) = 2(2·deg − w_v); the record's "fixP − fixQ = Σ_e(σ⁺_e + σ⁻_e)" drops the 2 (the right-hand "= 2(2deg − w_v)" is right for the sum).
(ii) *Direction of the equivalence.* From L1, fixP(v) − fixQ(v) = 2·deg − w_v.
 **⇐ (proved):** if fixP(v) − fixQ(v) ≤ k² at ONE vertex, then 2·deg ≤ k² + w_v ≤ k² + k = 2D by L2, so deg ≤ D.
 **⇒ (not proved):** deg ≤ D gives only fixP(v) − fixQ(v) ≤ k² + (k − w_v); it gives ≤ k² iff w_v ≥ 2·deg − k², e.g. iff w_v = k when deg = D. And since fixP − fixQ = 2deg − w_v varies with v, "for one (equivalently every) vertex" is false as written.
 **Exact restatement (pure algebra from L1):** deg ≤ D ⟺ fixP(v) − fixQ(v) + w_v ≤ k² + k for one (equivalently every) vertex v. The record's one-sided form "fixP(v) − fixQ(v) ≤ k² for every v" is a **strictly stronger conjecture (call it R1\*)**, equivalent to 2·deg ≤ k² + min_v w_v.
 *Evidence on R1\*:* I searched for maps with deg ≤ D and fixP − fixQ > k² (climbs at V = 7, 9, 11; random walks of 8009/1889/528 accepted moves inside the deg = D set and 15463/5796/1640 inside deg = D−1): none. In the deg = D set w_v = k at **every** vertex in all 56,063 / 17,001 / 5,808 vertex samples (V = 7/9/11); at deg = D−1 the smallest w_v was k−2, k−2, k−1. All 18 package maps satisfy max_v(fixP − fixQ) ≤ k² (e.g. 24 ≤ 25 on v3_V13, 53 ≤ 64 on adv_V19). So R1\* (and the lemma "deg = D ⇒ w_v = k ∀v") is consistent with everything I can generate, but it is a conjecture, not the record's "pure algebra".
(iii) *The 1/4 line.* L3 gives Σ_e (σ⁺_e + σ⁻_e) ≤ 2·Σ_e bound_e = 4k², hence **fixP − fixQ ≤ 2k²** (not 4k²), 2·deg ≤ 2k² + k, **deg ≤ k² + k/2 = F/2 − k** (CLAIMS' "2k² + k/2 = F/2 − k" is arithmetically inconsistent; F/2 − k is right). With the record's 4k² one would get deg ≲ 2k² ≈ V²/2, i.e. the constant 1/2, not 1/4 — the conclusion "trivial 1/4" is right only after the fix. (Directly: Theorem L at −C_v, 2·deg = Σ_e σ⁻_e ≤ 2k², gives deg ≤ k², also constant 1/4.)

## 3. Refutations and negative results

### N1 — CONFIRMED (as evidence)
From the shipped oriented maps at n = e₄ (all counts stable under 20 random 10⁻⁶ perturbations of n):

| V | k | deg | q | |W| | 2k² | |W∩P| | (3k²−k+2)/2 | P − F/2 | M⁺−F/4 | M⁺−D | X = N′(e₄)/2 | max row pair − h |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 9 | 3 | 4 | 8 | 18 | 18 | 13 | 13 | −0.5 | −0.25 | +0.5 | 2 | +1.5 |
| 11 | 4 | 7 | 13 | 32 | 32 | 23 | 23 | +1 | +0.5 | +1.5 | 2 | +1 |
| 13 | 5 | 11 | 20 | 50 | 50 | 36 | 36 | +3.5 | +1.75 | +3 | 5 | +2 |
| 15 | 6 | 16 | 28 | 72 | 72 | 52 | 52 | +7 | +3.5 | +5 | 9 | +2.5 |
| 17 | 7 | 22 | 38 | 98 | 98 | 71 | 71 | +11.5 | +5.75 | +7.5 | 14 | +3.5 |
| 19 | 8 | 28 | 46 | 128 | 128 | 92 | 93 | +16 | +8 | +10 | 19.5 | +4 |

Identical to the record's table (the "max pair" column matches my reading: max over pairs of rows of (W_e⁺ + W_{e′}⁺)/2 − h; the package gives no definition of Conjecture P's "pair", so take that column as reproduced under this reading). Every V ≤ 13 seed in the package attains the same value (13, 23, 36); Theorem-C starts stay same-sign (12, 20 = 2D). **Own search:** simulated annealing with my own count function (6 restarts × 25 s at V = 9, 6 × 40 s at V = 11, 5 × 75 s at V = 13; ≈0.25–0.75 M evaluations per restart; moves on all coordinates and height-only moves): best 13, 23, 36 — every restart at V = 9, 11 and 2 of 5 at V = 13, always with |W| = 2k², deg = 4, 7, 11. I could not beat the package maxima. **Status of the refutation:** the six exact data points give polygons (the flattened maps) with M⁺ − F/4 = −0.25, 0.5, 1.75, 3.5, 5.75, 8 at V = 9…19, fitting (k² − 4k + 2)/4 and predicted in advance at V = 15, 17. This is strong evidence that sup M⁺ − F/4 is not O(V); it is not a theorem (no construction for infinitely many V), and the maps are *numerically found*, not an "explicit family" — the record's own status line says so, the title and §2 heading should too. The visible structure (rows that are full alternating zigzags +−+−, rows that are solid + blocks, one nearly empty row; see `t6_structure.py`) is the natural starting point for an explicit construction. Note X ≥ 2(M⁺ − F/4) for odd V (drop the positive part), so R fails whenever M does.

### N2 — CONFIRMED
`V11_nearext_p339_or`: deg 7, q 11; **fx = [1,1,1,1,2,1,2,2,2,1,1]** (own code); **min N′ over cells adjacent to C_v = [1,1,1,1,2,1,2,2,3,1,1]** with my own prober (which probes the midpoint of every sector at every arrangement vertex of the circle arrangement on the δ-sphere, plus random directions — see the remark under S1 about the authors' 16-direction probing); margins min |λ| = 3.10e−4, min |det| = 2.52e−5; fx unchanged under 10⁻⁸ perturbations. Oracle: 141,306 cells = Zaslavsky, 0 mismatches, **min N′ = 0 in 28,918 cells**, min N_fix = 2, hist N′ {0: 28918, 1: 47734, 2: 29220, 3: 18826, 4: 11164, 5: 4020, 6: 1046, 7: 328, 8: 44, 9: 6}. (V1) is false; A″ holds here.

### N3 — CONFIRMED
Lune excess max_e (σ⁺_e + σ⁻_e − bound_e) over all vertices: V13 maximiser +1 (15 rows over), V15 +3 (15), V17 +3 (27), V19 +4 (43), V17_s608 +5 (47), and ≥ +1 on every non-Theorem-C package map (V9: +2, V11 maps: +1/+2, v3_V13: +1, v2_V13: +3, s604/5: +3, s606/7: +4, adv_V19: +4). Theorem C V = 9…17: equality in every row with the stated parity pattern (even position: σ⁻ = k, σ⁺ = 0, W^{fix,+} = k; odd: σ⁺ = k−1, σ⁻ = 0, k−1).

### N4 — CONFIRMED
Rules on the 17 maps (= my 18 minus adv_V19, s603 counted as in the record), success = every tied pick has fx ≤ 1: argmin maxrow 14, argmax cos(C_{v−1},C_{v+1}) 12, argmin fixP+fixQ 7, argmax w_v 6, argmin fixQ 5 — exactly the record's numbers. (With ties resolved favourably the first two reach 17 and 14.) A negative observation, as labelled.

## 4. Evidence

- **E1:** controls on coreadv_* maps NOT CHECKED (maps absent); the oracle itself was adopted in batch 2. Package maps: `v2_V13_s12_thmc`: 502,736 cells = Zaslavsky, deg 4, q 24, min N′ = 0 in **34,014**, hist {0: 34014, 1: 91826, 2: 176722, 3: 167968, 4: 32206}, min N = 0 (46,878), min N_fix = 0 (6,638) ✓. `v3_V11_s21_dmin9`: min N′ = 0 in **16,296**, min N_fix = 1, hist ✓. `v3_V13_s31_dmin14`: **54,246**, min N_fix = 1, hist ✓. Also `climb_V11_s1_random`: 9,844 zero cells, hist ✓ (P337 "v1 surrogate fooled").
- **E2:** `flat_V13_random_s5_or`: **187,998 / 502,736**, min N_fix = 2 ✓. `flat_V15_anneal_s24_or` (exact_min_stream, 343 s): 1,426,710 cells = Zaslavsky, 11,027,940 incidences, **min N′ = 0 in 3,826,136 (34.7 %)**, min N_fix = 4 ✓ (record: 35 %, 4). V = 17: NOT CHECKED.
- **E3:** NOT CHECKED (P340 maps absent). The trend question is however answered more sharply by my own degree-constrained attack: the V = 13 map `v1p_near_V13_or.npy` (deg 11, q 17) has zero share **1.5 %** (7,426 cells), below P340's 20.6 %, and A″ still holds; P340's "A″ holds on every map ever enumerated" remains literally true (now including this one).
- **E4:** `adv_V19_s504` (deg 28, q 44): min N′ near C_v = [2,0,1,0,4,0,0,5,4,0,1,7,2,1,5,2,2,1,1], zeros at C₁, C₃, C₅, C₆, C₉ ✓. Witness directions near C₁ (n = [0.511448005, 0.006715123, 0.621801242, 0.593075931]) and near C₃ verified with exact rational arithmetic (every Cramer coefficient's sign exact): **N′ = 0**, |W| = 58 / 62, |W∩P| − |W∩Q| = 56 = 2·deg ✓ (files `witness_V19_C1.npy`, `witness_V19_C3.npy`).
- **E5:** fx on the eight P344 maps identical to the table (s601 [2,3,0,0,1,1,2,1,1,2,1], …, s607 min 1, s608 min 1; Σfx = 14, 14, 15, 36, 35, 67, 70, 89) ✓.
- **E6:** Theorem C V = 9…17: w_v = k, fixQ = 0, fx = 0, deficit′ = k, parity split, fixP − fixQ = k² ✓. Survey (17 maps): vertices — min N′ = 0 on 13, 1 on 4 ✓; edge midpoints — 0 on 15, 1 on s607, 2 on s606 ✓; union covers all ✓. P342 table: min N′ near C_v = fx(v) at **107 of 110** vertices of the eight maps (not "122 of 125" — those eight maps have 110 vertices), = fx + 1 at exactly the three vertices named (V17 v = 6; v3_V13 v = 1, 7) ✓; the zero-vertex sets of all eight rows match.

## 5. Logic and scope

### S1 — overstatements and errors to correct
1. **(V1′) with c = 1 "survives at V = 11–17" (P342 §3, §6; P346 §6): refuted at V = 13 and 15** (maps and verification above; counterexamples are in the zip). The vertex route needs c ≥ 2 already at V = 13, and nothing suggests c stays bounded. The P344 caveat ("3-minute climbs … weak evidence") was right.
2. R1's "⟺" and "for one (equivalently every) vertex" (see R1). 
3. R1's "4k²" and CLAIMS' "2k² + k/2 = F/2 − k" (see R1 (iii)).
4. H4's [V even]·V (should be V/2); H3's southern criterion sign.
5. P339: "explicit family" → numerically found maximisers fitting a quadratic; "the cone-measure route is capped at 3/16" is conditional on the trend continuing (it is a lower bound on sup M⁺ at six values of V, so "cannot beat 3/16" is "cannot beat 3/16 if the trend persists").
6. P342 §0 / P346 §0: "16 directions at radius 10⁻⁵ around every pairwise circle intersection visits every cell adjacent to ±C_v" is not guaranteed (a sector narrower than 22.5° at every one of its vertices can be missed; e.g. a thin digon between two nearly coincident circles). My prober takes the midpoint of every sector and found the same minima everywhere, so no number is affected, but the completeness claim should be replaced by the sector construction (or by an exact local enumeration).
7. Counts: "122 of 125" → 107 of 110; "max |w_v| = k on 9 of 17" → 6 of 17; "17 maps" includes a byte-identical duplicate (s603 = the P343 counterexample) and excludes adv_V19.
8. P346 Remark on n = 3: accurate for the link spheres; should not be read as a statement about ∂C(V,3) or general 2-spheres; "whether this is in the literature was not checked" should stay.
9. A′ record §1's polygon-linking literature claim: unreferenced, NOT CHECKED.
10. P340 "A″ holds on every map ever enumerated": true, but the sample is small and the adversaries plateau; my 1.5 % map shows how fast the zero share can be driven down.

### S2 — CONFIRMED as an implication, premise now false
If some vertex v has a cell adjacent to C_v with N′ ≤ c + c′, then min_n N′ ≤ c + c′ and D1 gives deg ≤ F/4 + [V even]V/8 + (c + c′)/4 ✓. The decomposition N′(C_v + εδ) = Σ_e (W_e^{fix,+}(v) + L_e(δ) − h)⁺ with L_e(δ) = positive link facets of row e containing δ (P340 §2) is correct, and N′ ≥ fx(v) in every vertex cell. But "(V1′) with c = 1" is false (V = 13, 15), and c′ ("its link adds at most c′") is never defined precisely in the records. The clean statement the route needs is simply **(V1″): there is a constant c″ with min_v min_{cells adjacent to ±C_v} N′ ≤ c″ for every (near-extremal) generic polygon** — fx(v) is a lower bound for the inner min, so my maps show c″ ≥ 2.

### S3 — CONFIRMED
fx(v) = Σ_{e∌v}(W_e^{fix,+} − h)⁺ = 2·fixP − (V−2)h + deficit′(v); the two rows through v contain only facets containing v, hence no fixed facets ✓; Σ_e W_e^{fix,+} = 2·fixP (each fixed facet lies in two rows, neither through v) ✓; with L1, fixP = 2·deg − w_v + fixQ, so fx = 2·fixQ − 2·w_v + 2h − (Vh − 4·deg) + deficit′ ✓ — for odd V, h = k and slack = F − 4·deg; for even V the same formula holds with h and slack = Vh − 4·deg = F + V/2 − 4·deg. Verified at 946/946 vertices (odd and even V, random + P344 maps).

## 6. The four statements

**(a) Proved after this check, citable:** H1, H2, F1 (as stated); H3 with the corrected −n criterion (the alternation bound itself needs no correction); H4 with slack = F + [V even]·V/2 − 4·deg; **L1, L2 (including |w_v| ≤ (V−4)/2 for even V), L3**; and the "⇐" half of R1: *fixP(v) − fixQ(v) ≤ k² at some vertex ⇒ deg ≤ D*, together with the exact algebraic equivalence *deg ≤ D ⟺ fixP(v) − fixQ(v) + w_v ≤ k² + k (any v)*. Not proved: R1's "⇒" (equivalently R1\*: fixP − fixQ ≤ k² at every vertex, or "deg = D ⇒ w_v = k ∀v"), which the evidence supports.

**(b) Refutation of M and R:** stands **on the evidence**: six exact, perturbation-stable data points at V = 9…19 (two predicted in advance) give polygons with M⁺ − F/4 ≈ (k² − 4k + 2)/4, and F1 (proved) makes the flat counts genuine M⁺ values; my independent search confirms the V ≤ 13 maxima. It is not a theorem. To make it one: an explicit family Γ_V with a direction n and a *proved* count |W_n ∩ P| ≥ F/2 + cV² for infinitely many V (then F1 gives M⁺ − F/4 ≥ cV²/2 − o(1), and X ≥ 2(M⁺ − F/4) kills R too). The maximisers' row pattern is the place to look; alternatively a lower-dimensional construction lifted along e₄ (the flat limit is a problem about V points in R³ with heights).

**(c) (V1′):** it is correctly placed as a conjecture without a proof mechanism, but it is **not correctly stated**: c′ is undefined, "for one (equivalently every)"-type sloppiness aside, and with c = 1 it is **false at V = 13 and V = 15** (near-extremal, deg = D − (k−1)). What survives is the weaker (V1″) with some c″ ≥ 2, for which there is no mechanism and, after this review, less reason to expect a bounded constant: Σ_v fx grows fast (the records' own observation) and a 4-minute annealer pushes min_v fx from 1 to 2 as soon as V ≥ 13. Counterexample strategy (which is what I did, and what to continue): optimise the smooth surrogate Σ_v (c − fx(v))⁺ under the degree floor, starting from Theorem C and the P337/P339 maps; at V = 17–19 longer runs with threshold 3 are the next test. A mechanism, if any, has to couple the rows' spheres S_{e,v} (P346 §7) — the vertex form fx = 2fixQ − 2w_v + 2k − slack + deficit′ shows that fx(v) ≥ 2 at all v only needs every vertex to see a few negative facets in its double cone, which the adversary achieves easily. Meanwhile the edge-midpoint and generic cells still give N′ = 0 on both counterexamples (A″ survives, zero share 1.5 % at V = 13).

**(d) Not to be published in its current form:** (1) the sentence "(V1′) with c = 1 survives at V = 11–17" and the §6 conclusion built on it (P342) and P346 §6's "cleanest local statement standing"; (2) R1 as an "⟺" and its 4k² / "trivial 1/4" derivation (P346 §4) and CLAIMS' arithmetic; (3) H4's even-V slack and H3's −n criterion (A′ record §3–§4); (4) the completeness claim for 16-direction probing (P342 §0); (5) "explicit family" and the unconditional "capped at 3/16" (P339 title/§2); (6) the unreferenced polygon-linking literature claim (A′ §1); (7) the counts 122/125 and 9/17. Everything else in the records (all exact enumerations, the F1 control, the fx tables, the Theorem C structure, N1–N4 numbers) reproduces exactly.

## Files in `referee-scripts-batch3.zip`
`mylib.py` (own library), `mylocal.py` (own vertex-cell prober, exact rational N′), `t0_sanity.py`, `t1_hand.py` (H1 independent lk, H3, H4, F1), `t2_vertex.py` (L1–L3, N3, E5, E6), `t2b_r1_search.py`, `t2c_wv_at_D.py` (R1\* evidence), `t3_n1_family.py`, `t3b_n1_search.py` (+ `n1_V*.log`), `t4_local.py` (N2, E4, P342 table, survey), `t5_rules.py` (N4), `t6_structure.py`, `t7_v1prime_attack.py` (+ logs), `t8_verify_counterexample.py`, `t9_s3.py`; oracle logs (`oracle/*.log`, incl. `stream_V15_flat.log` and `v1p_near_V13_or.log`); the new maps `v1p_near_V13_or.npy`, `v1p_near_V15_th2_or.npy`, `own_flat_V{9,11,13}.npy`, witnesses `witness_V19_C{1,3}.npy`. Run everything with `python3 -I`.
