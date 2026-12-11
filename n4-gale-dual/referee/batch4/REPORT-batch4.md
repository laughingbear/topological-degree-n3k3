# Batch-4 cold review (2026-12-10): P347–P351, insertion calculus, Lemma Y, open-path 2D model

**Referee:** Claude Fable 5.1, fresh context, package `batch4-review-2026-12-10-package.zip`, SHA256 `419d20c5…101f7e` (verified). All numbers below come from my own numpy code (`referee-scripts/ref4lib.py` and the `check_*.py` scripts; only `scan.py`, `parity.py`, `ucount.py` were additionally rerun as shipped). The previous referee's `mylib/mylocal` were not needed: I wrote my own exact cell enumeration and exact-rational sign checks.

## 0. Verdict table

| Item | Verdict | One line |
|---|---|---|
| E1 (P347) | **CONFIRMED** | logs sum to the quoted counts; the three run1 maps recompute to (deg, q, max x) = (5,5,9), (9,5,16), (15,0,25); L1 holds everywhere |
| E2 (P348) | **CONFIRMED WITH FIXES** | fx vector exact; exact min N′ ≥ 4 next to every vertex ⇒ (V1″) false for c″ ≤ 3 at V = 17. Fixes: at v = 7 the cell minimum is 5 (fx = 4); zero share 0.99 % (MC); "4,329,685 states" includes the two TH = 2 control runs |
| E3 (P349a) | **CONFIRMED** | 3,609,268 perturbed states (9 start states excluded), 30,960 deg = D states all with min w = 6, levels {18:34, 19:35, 20:36, 21:36} |
| E4 (P349b) | **CONFIRMED** | 2,624,611 states with q ≥ 1, top degree D − 1 in all six runs, max excess 0 (V = 9, 13) |
| I1 | **CONFIRMED** | derived below from n4-bounds + m₁ = m₂; holds on 182 random maps (V = 7–15) and all 60 package maps (714 vertices). The "V = 13, q = 16: −11" example map is not in the package (unverifiable); the phenomenon is confirmed (down to −11 at V = 17, −14 on p350redo_V13) |
| I2 (i)–(iv) | **CONFIRMED** | derived below from Theorem L alone; checked on every vertex of every map; the fan labelling in `p350redo.py` agrees with mine |
| I3 (Lemma Y) | **CONFIRMED (strengthened)** | redo maps: y₀ = −5, −5, −8 exactly; my own minimiser reaches the absolute floor −(2k−1) = −5, −7, −9 at V = 9, 11, 13, with deg = 1 |
| I4 | **CONFIRMED WITH FIXES** | both directions hold; the (⇒) direction needs the one-line remark that the open-path bound is really |X| ≤ k², whose lower half follows from L2. Hemisphere signs made explicit. "fixP + fixQ ≤ 2k²" is true but vacuous |
| P1 | **CONFIRMED WITH FIXES** | table reproduced; the quoted r = 2k maxima "6, 12, 19, 28, 41" are wrong at V = 9, 11 (true: 7, 15); k² is also attained at r = 2k − 1 (V = 9, 11) |
| P2 | **CONFIRMED and PROVED** | proof for all odd V below (§4); brute-force to V = 31 |
| P3 | **CONFIRMED WITH FIXES** | every fact verified on 822 configurations; ι's sign convention made explicit; one garbled one-liner |
| P4 | **CONFIRMED (path/reverse order)**; the outside-in / even-first sentence is **REFUTED / unsupported** | outside-in attains k² on Theorem C's own planar data; the "routine" all-orders conjecture is not routine |
| P5 | **CONFIRMED WITH FIXES** | table reproduced exactly; the annealed maxima are the *exact* maxima (LP); exact max over heights ≤ k² at all 108 vertices of the V = 9 maps |

No claim of the batch is false in a way that changes a conclusion, with one exception: record 4 §4's "outside-in and even-first give k² − k + 1" (see §5.3).

---

## 1. Conventions used (own)

Map = V-gon of unit vectors in general position; facets (a, a+1, c, c+1), a < c, disjoint edges; s_t = sign det(C_a, C_{a+1}, C_c, C_{c+1}); u ∈ cone(C_t) iff u = Σ λ_m C_m with all λ_m > 0; deg(u) = Σ_t s_t [u ∈ cone(C_t)], tested at several u. No orientation convention inside the library; callers reflect to deg ≥ 0 where the claim needs it. x_v, fix⁺(v) := Σ_{t∌v} s_t [C_v ∈ cone], fix⁻(v) likewise with −C_v, w_v (link degree via the projected 3-cones, tested at several δ), q, the fan (v−1, v+1, j, j+1) with j = v+2 … v−3 and sign det(C_{v−1}, C_{v+1}, C_j, C_{j+1}), M₁(v), n_κ(u). Path labelling: p_l = C_{v+1+l}, arcs e_i = (p_{i−1}, p_i), i = 1..n = V − 2; facet (p_{i−1}, p_i, p_{j−1}, p_j) ↔ pair (i, j), j > i + 1.

---

## 2. I1, I2 — derivations and checks (item 1; statement (b))

### 2.1 A direct proof of L1 and of I2 from Theorem L
Take u = C_v + εδ, δ ⊥ C_v generic, ε → 0. For t ∌ v, u ∈ cone(C_t) iff C_v ∈ cone(C_t). For t ∋ v, write u = λ_v C_v + Σ_{m≠v} λ_m C_m; projecting to C_v^⊥, εδ = Σ λ_m P_m (P_m the projections), so u ∈ cone(C_t) iff δ lies in the projected 3-cone, and λ_v → 1 > 0. Hence

  deg = fix⁺(v) + w_v.   (1)

Take u = −C_v + εδ. For t ∌ v: iff −C_v ∈ cone. For t ∋ v: −C_v + εδ = λ_v C_v + Σ λ_m C_m with all λ > 0 forces (project) λ_m → 0 for m ≠ v and then ⟨·, C_v⟩ gives −1 = λ_v > 0, impossible. Hence

  deg = fix⁻(v).   (2)

Adding, x_v = fix⁺ + fix⁻ = 2 deg − w_v (L1). Both halves (1), (2) were checked separately on every vertex of every map.

**I2.** Γ′ = Γ∖v has V − 1 vertices; its facets are the facets of Γ not containing v together with the fan {(v−1, v+1, j, j+1)} (2k − 1 facets; the edge (v−1, v+1) is new). Apply (1), (2) and P326 to Γ′ at the directions ±C_v (generic for Γ′):
- P326 at n = C_v: 2 deg(Γ′) = Σ_{t′ ∈ W_{C_v}} s_{t′} = x_v + deg_B(C_v) + deg_B(−C_v) = x_v + y_v. **(i)** ✓
- Theorem L for Γ′ at u = −C_v (generic for Γ′, which has no vertex at C_v): deg(Γ′) = fix⁻(v) + deg_B(−C_v) = deg(Γ) + deg_B(−C_v) by (2). **(ii)** ✓
- Theorem L for Γ′ at u = +C_v: deg(Γ′) = fix⁺(v) + deg_B(C_v) = deg(Γ) − w_v + deg_B(C_v) by (1); with (ii): w_v = deg_B(C_v) − deg_B(−C_v). **(iii)** ✓
- **(iv)** M ∈ cone(A, B, C_j, C_{j+1}) iff the arc C_j → C_{j+1} meets the flat triangle Δ(M, −A, −B) ⊂ span(A, B, M). The 2k − 1 arcs of the path C_{v+2} → … → C_{v−2} cross the great 2-sphere S = span(A, B, M) ∩ S³ at most once each and in alternating directions; the crossings of the triangle are a *subsequence* of these, with the same signs (s_j is the crossing direction). A subsequence of an alternating ±1 sequence of length ≤ 2k − 1 has |sum| ≤ ⌈(2k−1)/2⌉ = k. So |deg_B(±M)| ≤ k. ✓ (This is the correct form of the "alternation" argument; a subsequence of an alternating sequence is not itself alternating, which is exactly why the bound is ⌈m/2⌉ and not 1.)

Checks: (i)–(iii) hold as integer identities on all 2,716 vertices examined (182 random maps V = 7–15 incl. even V, 60 package maps); (iv) never violated. The side claims of record 3 §2 hold: on every deg = D map (6 Theorem C's, flat_V9_thmc, flat_V11_thmc, best_V13_atD) every vertex has deg(Γ′) = D′ and (deg_B(C_v), deg_B(−C_v)) = (0, −k); the tight vertices of the two maxex maps have (D′, −k).

### 2.2 I1
With κ_t(u) = number of negative coordinates of u in basis C_t and n_κ(u) = Σ_t s_t [κ_t(u) = κ]: Theorem L and P326 give n₀ = n₄ = deg, n₁ = n₃ (u ↦ −u), and Σ_κ n_κ = Σ_t s_t = F − 2q. At u = C_v + εδ: n₁(u) = M₁(v) + m₁(v), where m₁(v) = Σ_{t∋v} s_t [δ has exactly one negative projected coordinate]. For the link: m₀ = m₃ = w_v, m₁ = m₂ (inherited), Σ_{t∋v} s_t = 4k − 2q_v, so m₁(v) = 2k − q_v − w_v = k + Δ_v − q_v. With X = n₁ (constant in u, inherited): M₁(v) − q_v = X − m₁(v) − q_v = X − k − Δ_v ✓. Then 2(k² − x_v) = 2k² − 4 deg + 2w_v = 2k² − (Σ_{v′} w_{v′} − X) + 2w_v = 2k² − (2k² + 3k) + Σ_{v′}Δ_{v′} + X + 2k − 2Δ_v = Σ_{v′≠v} Δ_{v′} + (X − k − Δ_v) ✓.

Checked (both forms) on every odd-V vertex; X = n₁(u) was recomputed at three random u per map and found constant; n₀ = n₄ = deg and n₁ = n₃ at every u.

Consequences: R1*(v) ⟺ Δ_v ≤ 2(D − deg) is algebra (2D = k² + k) ✓; Theorem S (X ≥ 2k − w_v on same-sign maps) gives k² − x_v ≥ ½(2k − w_v − k − k + w_v) = 0 ✓, so **R1\* holds for same-sign maps** given the inherited Theorem S. "M₁(v) ≥ q_v is false on mixed maps": confirmed (minimum over the package: −14 on p350redo_V13, −11 on p339_flat_V17_resume (q = 38), −10 on p344_V17_s608, −4 to −9 on every near-extremal mixed map); the specific "V = 13, q = 16, −11" map is not in the package.

---

## 3. I3 (Lemma Y) — item 2

P350-redo maps at v = 0, deg ≥ 0 orientation, float with margins ≥ 10⁻² and exact rational re-check of every sign entering y₀, x₀, deg:

| map | V | deg | q | x₀ | w₀ | deg_B(C₀) | deg_B(−C₀) | y₀ | deg(Γ∖0) | −k | −(2k−1) |
|---|---|---|---|---|---|---|---|---|---|---|---|
| p350redo_V9 | 9 | 1 | 12 | 1 | 1 | −2 | −3 | **−5** | −2 | −3 | −5 |
| p350redo_V11 | 11 | 0 | 23 | 1 | −1 | −3 | −2 | **−5** | −2 | −4 | −7 |
| p350redo_V13 | 13 | 0 | 35 | 0 | 0 | −4 | −4 | **−8** | −4 | −5 | −9 |

All three identities hold on each. **Caveat on the V = 11 and V = 13 redo maps:** deg = 0, so "the deg ≥ 0 orientation" does not fix the sign: the reflected maps have y₀ = +5, +8. The refutation still stands (there is an orientation with deg ≥ 0 and y₀ < −k), but a cleaner certificate has deg ≥ 1:

**Own minimiser (75 s per run, 3 × 10⁵ states):** min y₀ = **−5, −7, −9** at V = 9, 11, 13 — the absolute floor −(2k − 1) — reached at deg = 1 (V = 9: deg(Γ′) = −2, x₀ = 1; V = 11: deg = 1, deg(Γ′) = −3, x₀ = 1; V = 13: deg = 1, deg(Γ′) = −3, x₀ = 3 with deg ≥ 1 enforced). Maps in `referee-scripts/out/ownY_V*.npy`. So y_v ≥ −k fails by the maximal possible margin; record 3 §3's original numbers (−5, −7, −8) are consistent with this. Lemma Y is false: **proved by explicit certificate.**

---

## 4. P2 — Theorem C's crossing set, proved for all odd V (item 4; statement for CLAIMS §3 P2)

**Theorem.** Let V = 2k + 3 be odd, C_i = (−1)^i (cos t_i, sin t_i, cos 3t_i, sin 3t_i), t_i = πi/V. At every vertex v, the facets t ∌ v with ±C_v ∈ cone(C_t) are exactly the pairs of arcs at even index-distance, all with s_t = +1 (in the deg ≥ 0 orientation); their number is k², so x_v = k².

*Proof.* (A) Put Φ(s) = (cos s, sin s, cos 3s, sin 3s) and θ = π(V + 1)/V. Then (−1)^i Φ(t_i) = Φ(iθ) (because (−1)^i e^{i t_i} = e^{i(t_i + iπ)} and e^{3i(t_i + iπ)} = e^{3it_i} e^{iπ i}·e^{2πi·i} = (−1)^i e^{3it_i}), so C_i = Φ(iθ) and the map is invariant under the rotation Φ(s) ↦ Φ(s + θ) of R⁴ (det = +1); it suffices to treat v = 0.
(B) For four angles s₁..s₄: writing the real 4 × 4 determinant in the complex coordinates (z, z̄, z³, z̄³) with z = e^{is} gives, up to a non-zero real constant, ∏_l z_l^{−3} · det[z_l⁶, z_l⁴, z_l², 1] = ∏_l z_l^{−3} ∏_{l<m}(z_m² − z_l²) and z_m² − z_l² = 2i e^{i(s_l+s_m)} sin(s_m − s_l); the phases cancel exactly and
  det(Φ(s₁), …, Φ(s₄)) = c · ∏_{l<m} sin(s_m − s_l), c = 16 (checked numerically to 6 digits on random tuples).
(C) For 0 < m − l < V, sin((m − l)θ) = sin((m−l)π + (m−l)π/V) = (−1)^{m−l} sin((m−l)π/V), of sign (−1)^{m−l}. For the facet (a, a+1, c, c+1) the six pair-signs multiply to (−1)·(−1)·(−1)^{4(c−a)+2} = +1: **all facets have the same sign** (Theorem C is same-sign, so all s_t = +1 once deg = D > 0).
(D) The dependence among the five points Φ(u₀), …, Φ(u₄) with u = (0, aθ, (a+1)θ, cθ, (c+1)θ) has coefficients μ_r = (−1)^r det(Φ(u_l), l ≠ r), and by (B) μ_r = c′ P / ∏_{l≠r} sin(u_r − u_l) with c′P independent of r. ±C₀ ∈ cone(C_a, C_{a+1}, C_c, C_{c+1}) iff μ₁, …, μ₄ have one sign iff σ_r := ∏_{l≠r} sign sin(u_r − u_l) is the same for r = a, a+1, c, c+1. Using sign sin(u_m − u_l) = (−1)^{m−l} for m > l and antisymmetry: σ_a = σ_{a+1} = (−1)^{a+1}, σ_c = σ_{c+1} = (−1)^{c+1}. So ±C₀ ∈ cone iff c − a is even.
(E) In the path labelling at v = 0, a = i and c = j, so the crossing pairs are exactly {(i, j): j − i even, j ≥ i + 2}, whose number is Σ_{m=2}^{2k} ⌊m/2⌋ = k². ∎

Brute-force confirmation at every vertex for V = 7, 9, …, 31 (`check_thmC_parity.py`). The record's statement for V = 7..17 is therefore a theorem. (By-product: Theorem C is the (1,3)-trigonometric moment curve at the V-th roots of unity taken in the step-(V+1)/2 order; (B) is the exact determinant formula for that curve.)

---

## 5. P3 / P4 — the 2D model and the hierarchical theorem (item 3; statement (c))

### 5.1 Derivation of the sign formula
Coordinates: M = C_v, B an orthonormal basis of M^⊥ with det[B; M] = +1 (needed, otherwise every 4D sign flips — my first run failed on exactly this). A point C ≠ ±M is C ∝ g + hM, g ∈ S² ⊂ M^⊥, h = tan(latitude). Free heights: for any g₀..g_n, h₀..h_n the points unit(g_l + h_l M) form a geodesic path in S³ projecting onto the planar path γ (positive combinations of the endpoints project to positive combinations). Along an arc H is the linear functional a′h_{l−1} + b′h_l of the barycentric coordinates (a′, b′) of the projected point, hence changes sign at most once. Shear: h_l ↦ h_l + ⟨g_l, ν⟩ (ν ∈ M^⊥) is the unipotent linear map I + Mν^T of R⁴, which fixes M, has det 1 and preserves all cone memberships and signs — so the whole configuration is invariant (3 parameters). Degrees of freedom 4k + 1 and 2k − 1 ✓.

Crossing criterion: ±M ∈ cone(C_{i−1}, C_i, C_{j−1}, C_j) ⟺ Σ λ_l g_l = 0 with λ > 0 ⟺ the unique dependence of the four planar points a = g_{i−1}, b = g_i, c = g_{j−1}, d = g_j has coefficients of one sign; conversely such a dependence gives Σ λ_l C_l = (Σ λ_l h_l) M. With
  (A, B, G, Δ) := (det(b,c,d), −det(a,c,d), det(a,b,d), −det(a,b,c))  (a null vector of [a b c d]),
let σ = the common sign and (α, β, γ, δ) = σ(A, B, G, Δ) > 0. Then +M ∈ cone iff ℓ_ij(h) := αh_{i−1} + βh_i + γh_{j−1} + δh_j > 0, i.e. **η_ij = sign ℓ_ij(h)**.
Sign: expanding det(C_{i−1}, C_i, C_{j−1}, C_j) (rows (g_l, h_l)) along the h-column: det = −h_a det(b,c,d) + h_b det(a,c,d) − h_c det(a,b,d) + h_d det(a,b,c) = −(A h_a + B h_b + G h_c + Δ h_d) = −σ ℓ_ij(h). Hence

  **s_ij = ι_ij · η_ij with ι_ij = −σ = −sign det(g_i, g_{j−1}, g_j)** (= −sign det(g_{i−1}, g_i, g_j), symmetric in the two arcs).

Geometric meaning: sign⟨g_j, g_{i−1} × g_i⟩ = sign det(a,b,d) = σ is the direction in which arc j crosses the great circle of arc i (and equally the direction of arc i across the circle of arc j), so **ι_ij = −(planar crossing direction)**; equivalently it records which of the two intersection points ±(ν_i × ν_j) the crossing uses. The record leaves ι's sign convention implicit; this is the fix. (The one-liner "s_ij = sign((H_j − H_i)(ν_j × ν_i))" is not well-formed as written — a scalar times a vector — and should be dropped or rewritten.)

Row alternation: the sub-path of arcs i+2..n crosses the great circle of arc i alternately; crossing pairs (i, j) are a subsequence of these crossings with ι_ij = ∓ the direction, so |Σ_{j>i+1} ι_ij| ≤ ⌈(n−1−i)/2⌉ ✓ (same ⌈m/2⌉ argument as I2(iv)). Σ_all ι_ij = −w_M: Σι depends only on the planar data, and w_M is planar too (the link triangles' signs det(M, g_p, g_q, g_r) and projected cones involve no heights); with all heights negative every η = −1 and X = −Σι, while by (1)–(2) above fix⁺ = 0 so X = fix⁻ = deg = w_M. ✓ Sweep: h ↦ h + c·1 moves ℓ_ij by c(α+β+γ+δ) > 0, so each crossing pair flips once; X = w at c → −∞ and −w at c → +∞ ✓; X = w + 2Σ_{η=+} ι ✓.

**Hemisphere statement (I4), precise form:** all ⟨p_l, M⟩ > 0 ⇒ fix⁻ = 0 ⇒ deg(Γ) = 0 and X = −w_M; all ⟨p_l, M⟩ < 0 ⇒ fix⁺ = 0 ⇒ deg(Γ) = w_M and X = +w_M. In both, |X| ≤ k by L2.

Numerics (`check_model2d.py`): on every vertex of every package map (714 configurations, 30,151 pairs, 13,508 crossing pairs) and 108 random configurations: rebuild from (g, h) reproduces all pair data; crossing criterion, η = which of ±M, the sign formula, ι = −(direction) both ways, shear invariance, row bound, Σι = −w, both hemisphere statements (with deg), and the sweep (each crossing pair flips exactly once over c ∈ [−50, 50]; end values ±w) — zero failures.

### 5.2 P4 — exact statement and hypothesis
**Theorem (as proved).** Fix the planar data (so the crossing pairs and their ι_ij and positive coefficients (α,β,γ,δ)_ij are fixed) and suppose the heights are generic and satisfy, for every crossing pair (i, j),
  α_ij |h_{i−1}| > β_ij |h_i| + γ_ij |h_{j−1}| + δ_ij |h_j|   (dominance of the lowest index).
Then η_ij = sign h_{i−1} for every crossing pair, X = Σ_i sign(h_{i−1}) R_i with R_i := Σ_{j>i+1} ι_ij, and |X| ≤ Σ_{i=1}^{n−2} ⌈(n−1−i)/2⌉ = Σ_{m=1}^{2k−1} ⌈m/2⌉ = k(k−1) + k = **k²**. The mirror hypothesis (dominance of the highest index, column sums, ⌈(j−2)/2⌉) gives the same bound.

Remarks on the hypothesis: it is an open condition that is satisfiable for *every* planar path (geometric decay with ratio below min_pairs α/(β+γ+δ) works), but the required steepness depends on the planar data — there is no uniform ratio; "|h₀| ≫ … ≫ |h_n|" must be read as above. Only crossing pairs matter. The record's statement is correct with this reading. The sum identity Σ_{m=1}^{2k−1} ⌈m/2⌉ = k² is right (pairs (2r−1, 2r) give 2r for r < k, plus m = 2k−1 gives k).

Numerics: for random planar paths (V = 7..15, 1,080 paths) and for Theorem C's data, heights built to satisfy the hypothesis exactly were realised as genuine 4D maps and x_v recomputed from scratch: x_v = Σ_l |S_l| in all 4,560 realisations; path-order values never exceeded k². Theorem C's planar data give exactly k² for the path order (and U = k²).

### 5.3 The outside-in / even-first sentence — wrong
Define, for a dominance order σ, S_l^σ = Σ ι over crossing pairs whose σ-first vertex is l, and H(σ) = Σ_l |S_l^σ| (the hierarchical maximum over sign choices, realisable in 4D by steep heights).
- **Outside-in (0, n, 1, n−1, …):** on Theorem C's own planar data H = 4, 9, 16, 25 at V = 7, 9, 11, 13 — i.e. **k², not k² − k + 1**; annealing planar paths for this order also reaches 9 (V = 9) and 15, 24 (V = 11, 13, short runs). The bookkeeping itself gives k²: the processed vertices dominate a row or a column over a contiguous unprocessed sub-path of 2k−1, 2k−2, …, 1 arcs, and Σ⌈m/2⌉ = k² again.
- **Even-first (0, 2, 4, …, then the odd vertices):** vertex 2r dominates rows 2r and 2r+1 over the arcs beyond, giving the alternation bound k + Σ_{r=1}^{k−1} 2(k−r) = k², again not k² − k + 1. Numerically the best values I found are 3, 6, 9, 14 (V = 7..13) against k² − k + 1 = 3, 7, 13, 21, so a bound k² − k + 1 is *not contradicted* for even-first — but it does not follow from "the same bookkeeping", and is unproved.
- The conjecture "every dominance order gives ≤ k²" is **not routine**: in a general order a vertex can dominate crossing pairs from two rows and two columns at once, and the alternation count then exceeds k². It is implied by R1\* (every H(σ) is a genuine x_v), so it is an R1\*-sub-conjecture, not a lemma. Numerics: all 720 orders on 300 random V = 7 paths and on Theorem C (max 4 = k²), all 40,320 orders on Theorem C's V = 9 data (max 9), 1,500 random orders per path on 1,080 random paths, and a joint anneal over (path, order) at V = 7..13 (best 4, 9, 13, 21): never above k².

Corrected sentence for record 4 §4: "The outside-in order also gives the bound k² (attained on Theorem C's planar data). Whether every dominance order gives ≤ k² is open; it is implied by R1\*."

---

## 6. P1, P5 and the logs (items 4, 5)

### 6.1 Scripts rerun
`scan.py`, `parity.py`, `ucount.py` reproduce the shipped logs byte-for-byte (57 maps, 681 vertices). My own code reproduces every entry of the (V, r) table, the parity table, the tight-map splits (V = 11: 10 + 6; V = 9: 5 + 4) and the U maxima 4, 13, 18, 32, 48, 64.

### 6.2 Corrections to record 4 §1
- "never at the fully alternating r = 2k (maxima there 6, 12, 19, 28, 41 at V = 9…17)": the stored maxima **at r = 2k are 7, 15, 19, 28, 41**; 6 and 12 are the maxima at r = 2k + 1 (V = 9, 11; no stored vertex has r = 2k + 1 for V ≥ 13). "Fully alternating" is r = 2k + 1, not 2k. The qualitative point (k² not attained at r ≥ 2k on the data) stands.
- "the maximum k² is attained at r = 2k − 2 at every V": true, but k² is **also attained at r = 2k − 1** at V = 9 (maxex_V9, r = 5) and V = 11 (maxex_V11, r = 7) — the tight mixed maps. So r = 2k − 2 is not the only crossing count with X = k².
- "X ≤ k + r(k−1)/2 false at V = 9, r = 1 (X = 6 > 4, runs [3,5])" ✓.

### 6.3 P5 — height probes, now exact
max_h X for fixed planar data is a finite problem: a sign pattern η is realisable iff the LP {η_ij ℓ_ij(h) ≥ 1} is feasible, and max_h X = U − 2m* with m* the least number of pairs with η ≠ ι in a realisable pattern (`Phi_exact` in `check_p351_data.py`; every witness h was rebuilt in 4D and x_v recomputed). Results for the table rows:

| planar data | U | exact max_h X | record (annealed) | hier path / all orders |
|---|---|---|---|---|
| thmC9 v0 | 9 | 9 | 9 | 9 / 9 |
| maxex_V9 v0 / 3 / 5 | 7 / 8 / 8 | 7 / 8 / 8 | 7 / 8 / 8 | 7/7, 8/8, 6/8 |
| p339 flat_V9_s13 v0 / 4 | 9 / 5 | 7 / 5 | 7 / 5 | 3/5, 3/5 |
| p343 V9 nearext v5 | 13 | 7 | 7 | 5 / 7 (record: —) |
| thmC11 v0 | 16 | 16 | 16 | 16 / 16 |
| p339 flat_V11_s3 v9 | 13 | 11 | 11 | 7 / 7 (record: —) |
| maxex_V11 v0 / 2 / 7 (extra) | 14 / 15 / 15 | 14 / 15 / 14 | — | 14/14, 15/15, 14/14 |

Every annealed value in the table is the exact maximum; "6 of 9 cases max_h X = U" ✓; "hierarchical heights not extremal in general (7 vs 5)" ✓. Over all 108 vertices of the twelve V = 9 maps the exact maximum over heights is ≤ 9 = k² (equal to U at 75 of them), never above. The hprobe2 diagnostic bug is as the authors describe; nothing in the record depends on it.

### 6.4 E1–E4 maps and logs
- run1 maps (deg ≥ 0, own code): maxex_V9: deg 5, q 5, x = (…) max 9, min w 1; maxex_V11: deg 9, q 5, max x 16; best_V13_atD: deg 15, q 0, max x 25, min w 5. run2: p348_V17: deg 23, q 16, max x 42, min w 4; best_fx_V17_th3: deg 23, q 16. L1 and L2 hold on every row.
- run1/summary: 36 distinct (V, mode, start) runs; Σ nevals = 12,752,247 (Σ nvalid = 12,752,282 counts the start states); max excess 0 at V = 9, 11, 13; deg = D states 390,391 / 121,174 / 42,861, all with min w = k; max x by level exactly as in record 1 §2 (also V = 9 level 3: 9). Free mode reached x = k² only from Theorem C starts, as the record says. Three atD runs never reached the constraint, as stated.
- probe_q: deg = D states 9,854 / 2,797 / 1,060 all q = 0; D − 1 states q ∈ 1..5; tight D − 1 states at V = 9 have q = 5 (30 states) ✓.
- run2 fx: best min fx 2 / 2 / 4 at V = 13 / 15 / 17 (TH = 3); the V = 17 Theorem-C start passed 10,358 states with min fx ≥ 3 ✓; control TH = 2 Theorem-C start 38,448 hits, random start best 1 ✓. **Fix:** "4,329,685 states" is the total over all eleven fx runs including the two TH = 2 controls (TH = 3 alone: 3,373,394).
- run2 r1 (E3): 9 runs, Σ nevals = 3,609,268, Σ n_atD = 30,960 all with min w = 6, levels {18:34, 19:35, 20:36, 21:36}, three runs (atD/stored, atDsum/stored, atDsum/random) never reached deg = D ✓.
- run2 qtop (E4): Σ n_valid_q = 2,624,611; max degree with q ≥ 1 is D − 1 in all six runs; max excess 0 for V = 9 (both seeds) and V = 13 seed 349015, −1 otherwise ✓.

### 6.5 E2 — exact N′ next to every vertex of p348_V17_minfx4_deg23 (statement (e))
deg = 23 ≥ D − (k−1) = 22, q = 16. fx = **(7, 5, 7, 4, 10, 4, 7, 4, 7, 6, 4, 4, 4, 5, 4, 4, 4)**, exactly as claimed; unchanged under 50 perturbations of size 10⁻⁷; fixed part at the fx = 4 vertices re-derived in exact rational arithmetic (smallest Cramer coefficient 8·10⁻³). Own exact cell enumeration (42 great circles, 1,178 arrangement vertices, 5,320 probes per vertex, each face visited, 4D cross-check of 31 cells per vertex): min N′ over the cells adjacent to C_v = **(7, 5, 7, 4, 10, 4, 7, 5, 7, 6, 4, 4, 4, 5, 4, 4, 4)**. So min over vertices = 4 ≥ 4 and **(V1″) with c″ ≤ 3 is refuted at V = 17: CONFIRMED.** Fix: at v = 7, fx = 4 but the smallest adjacent cell has N′ = 5, so "min N′ = 4 next to the minimising vertices" holds at nine of the ten fx = 4 vertices, not all. Edge midpoints: N′ = 0 in cells next to C_v + C_{v+1} exactly for v = 6, 7, 16 ✓ (others: 4, 5, 4, 8, 9, 2, –, –, 4, 5, 1, 4, 3, 1, 7, 7, –). Random directions: zero share 0.99 % of 200,000 (record 1.02 %; Monte-Carlo agreement, 1,982 vs ≈ 2,040).

### 6.6 Own R1\* attacks (optional item)
- 4D anneal, deg ≥ D − 1, 50 s × 3 starts: V = 9 (1.2 M states) and V = 11 (0.9 M states): max excess 0; levels V = 9 {3:8, 4:8, 5:9, 6:9}, V = 11 {7:14, 8:15, 9:16, 10:16} — same picture as P347.
- Open-path form with *exact* maximisation over heights (anneal the planar path, LP for Φ): V = 7: Φ = 4 = k² on 4,356 of 31,659 paths, never 5 or 6 (so for V = 7 the "all six chords present" configuration of record 4 §7(b) never gives η = ι, in 31 k paths); V = 9: Φ = 9 = k² on 8,801 of 93,348 paths, never 10 or more. This is evidence of a new kind (exact in the heights), consistent with R1\*.

---

## 7. Logic and scope (item 6)

**Proved in this batch (may be quoted as theorems, with the stated hypotheses):**
1. I2 (i)–(iv) (from Theorem L alone) and the self-contained proof of L1 via fix⁻ = deg, fix⁺ = deg − w. 
2. I1 (given the inherited n4-bounds, m₁ = m₂, L2) and its consequences, including R1\* for same-sign maps given Theorem S.
3. Lemma Y is false (explicit certificates; y_v reaches −(2k−1) at V = 9, 11, 13 with deg = 1).
4. (V1″) is false for every c″ ≤ 3 at V = 17 (explicit certificate, exact).
5. The open-path reformulation I4 (with the |X| remark), the hemisphere statement in the precise form of §5.1.
6. P3: free heights, shear invariance, crossing criterion, the sign formula with ι = −sign det(g_i, g_{j−1}, g_j), the row bound, Σι = −w_M, the sweep.
7. P4 for the path order and its mirror, under the exact dominance hypothesis, with constant k².
8. **P2 for all odd V** (§4): Theorem C's crossing set at every vertex is the k² even-distance pairs, all +1; as a by-product, Theorem C = the (1,3)-trigonometric curve at V-th roots of unity in step-(V+1)/2 order, with det(Φ(s₁..s₄)) = 16 ∏ sin(s_m − s_l).

**Evidence (quote with scope):**
- R1\* survives: P347 (12.8 M states, V = 9–13), P349a (3.6 M, V = 15), my 4D runs (2.1 M, V = 9, 11), and the exact-in-heights open-path search (31 k planar paths at V = 7, 93 k at V = 9). Tight at deg = D (w_v = k) and at deg = D − 1 (mixed maps) — on the annealers' samples.
- "deg = D ⇒ q = 0" — observation on ~1.2 M deg = D states, V ≤ 15. Not a theorem.
- Hierarchical heights not extremal in general; U can exceed k² while max_h X stays ≤ k²; all-orders maximum ≤ k² — on the probed data.
- y_v = −k and deg(Γ′) = D′ at every vertex of every deg = D map and at the tight vertices of the D − 1 maps — on the stored maps.

**Must not be quoted as stated:**
- Record 4 §4: "outside-in and even-vertices-first dominance orders give k² − k + 1" (outside-in gives k²; even-first's k² − k + 1 is unproved) and "Conjecture (routine)" (not routine).
- Record 4 §1: the r = 2k maxima "6, 12, …" and "attained at r = 2k − 2 [only]".
- Record 3 §3's original numbers (−5, −7, −8 / −2, −3, −3): the files are lost; quote the redo numbers or mine.
- Record 3 §4: "alternation gives fixP + fixQ ≤ 2k²" is vacuous (the number of non-adjacent pairs is k(2k−1) = 2k² − k).
- Record 2 §1: "min N′ = 4 next to the minimising vertices" (one of them has 5); the 1.02 % is a Monte-Carlo figure.

Overstatement check: record 4's headline ("one regime PROVED with the exact constant k²") is accurate for the path order; §4's second sentence is not. Records 1–2 do not overstate. Record 3 correctly labels everything as unproved except the identities.

---

## 8. Requested statements

**(a) Wrong numbers, corrected.**
- Record 4 §1: maxima at r = 2k are 7, 15, 19, 28, 41 (not 6, 12, 19, 28, 41); 6 and 12 are the r = 2k + 1 maxima at V = 9, 11. k² is attained at r = 2k − 2 at every V and also at r = 2k − 1 at V = 9, 11.
- Record 4 §4: outside-in gives k² (not k² − k + 1), attained on Theorem C's planar data; even-first: k² − k + 1 unproved (observed ≤ 3, 6, 9, 14 at V = 7–13).
- Record 3 §3: y minima from the lost files (−5, −7, −8 with deg(Γ′) = −2, −3, −3) vs the redo (−5, −5, −8 / −2, −2, −4); my own minimiser: −5, −7, −9 with deg(Γ′) = −2, −3, −3 at deg = 1. Also, the redo's V = 11, 13 certificates have deg = 0 (orientation ambiguous).
- Record 2 §1: "4,329,685 states" includes the two TH = 2 control runs (TH = 3 alone 3,373,394); min N′ next to vertex 7 is 5, not 4; zero share 0.99–1.02 % (MC).
- Record 1 / CLAIMS E1, E3: 12,752,247 and 3,609,268 are perturbed states (start states excluded) — consistent, just a definition.
- Record 3 §1 "V = 13, q = 16: −11": the map is not in the package; replace by a packaged example (e.g. p339_flat_V17_resume: q = 38, min(M₁ − q_v) = −11, or p350redo_V13: −14).
- Record 4 §3 one-liner with (ν_j × ν_i): not well-formed; drop or rewrite as ι_ij = −sign det(g_i, g_{j−1}, g_j).
All other numbers in records 1–4 were reproduced.

**(b) I1 and I2 (i)–(iv) are correct as stated**; own derivations in §2 (I2 (i) from P326 applied to Γ′ at n = C_v: 2 deg(Γ′) = x_v + y_v because the facets of Γ′ are the facets of Γ avoiding v plus the fan).

**(c) The 2D sign formula is correct** with ι_ij = −sign det(g_i, g_{j−1}, g_j) = −(planar crossing direction), the crossing criterion "all four dependence coefficients of one sign" is correct, and **P4 is correct for the path order and its mirror** under the exact hypothesis: for every crossing pair, α_ij|h_{i−1}| > β_ij|h_i| + γ_ij|h_{j−1}| + δ_ij|h_j| (heights generic). The constant is k² = Σ_{m=1}^{2k−1} ⌈m/2⌉. The outside-in / even-first claim is wrong (outside-in attains k²).

**(d)** PROVED: items 1–8 of §7. EVIDENCE: as listed in §7 with scopes. NOT TO BE QUOTED: the five bullets in §7.

**(e) Yes.** With exact cell enumeration (every face of the local great-circle arrangement visited, 4D cross-checked, fixed parts exact-rational), the minimum of N′ over the cells adjacent to C_v is (7, 5, 7, 4, 10, 4, 7, 5, 7, 6, 4, 4, 4, 5, 4, 4, 4) for v = 0..16, so every vertex of this deg = 23 ≥ 22 map has min N′ ≥ 4: **E2 refutes (V1″) for every c″ ≤ 3 at V = 17.**

---

## 9. Suggested next path
1. Write up P2's proof (§4) and the determinant formula det(Φ(s₁..s₄)) = 16∏ sin(s_m − s_l) as a short lemma; it gives Theorem C's full combinatorics in closed form (every W-membership is a product of parities), which is the natural test bed for any local-maximality or rigidity statement about the extremal map.
2. Replace height annealing by the exact LP maximum Φ(γ) everywhere (it is cheap: a few hundred LPs per planar path at V ≤ 11). R1\* ⟺ Φ(γ) ≤ k² for every planar path; by Farkas, Φ(γ) < Σιη for a pattern η iff the signed forms {η_ij ℓ_ij} admit a positive dependence. A proof of R1\* in this language is a construction of that positive dependence whenever Σιη > k² — the V = 7 case (six forms in a 3-dimensional quotient) is small enough to do by hand with the exact coefficient vectors (A, B, G, Δ) above.
3. Fix record 4 §4 as in §5.3 before anything from it is quoted; treat "every dominance order gives ≤ k²" as an R1\*-sub-conjecture to test with the joint (path, order) anneal at V = 11–13 for longer than my 36 s.

Scripts and logs: `referee-batch4-scripts.zip` (ref4lib.py, maps4.py, model2d.py, check_identities.py, check_lemmaY.py, check_model2d.py, anneal_orders.py, check_thmC_parity.py, check_p351_data.py, check_logs.py, check_E2_V17.py, attack_r1star.py; out/*.log, out/*.npy certificates). Run from the zip's folder with `python3 -I <script>` after setting the package path in `maps4.py` (`PKG`).
