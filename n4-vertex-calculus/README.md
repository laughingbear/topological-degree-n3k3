# n = 4: the degree at a vertex — the q-refined bound, the every-direction identity, vertex lemmas, the insertion calculus, Theorem C in closed form, and five counterexamples (2026-12-10)

Twenty-eighth addendum. Results on the boundary complex of the cyclic polytope C(V,4) from two days of work (9–10 December 2026),
each checked in an independent cold review (three batches; the reviewers' reports, code and logs are in [referee/](referee/)).
The aim behind all of it is the conjectured bound |deg| ≤ D(V) = b(b+1)/2, b = ⌊(V−3)/2⌋, on C(V,4) (constant 1/8; proved for
V ≤ 15 and for same-sign maps). This addendum does not prove it. It collects:

- a **q-refined form of Theorem M** on C(V,4): deg < V(V−3)/8 + (3/8)·q, q = number of negative facets (§2);
- the **every-direction identity** 2·deg = Σ_{t ∈ W_n} s_t (already in the fourth addendum, restated as Theorem 28.1 because everything
  below rests on it) and two consequences, the **N′ bound** and the **flat reduction** (§2);
- **vertex lemmas**: the vertex identity x_v + w_v = 2·deg, per-row parity bounds, and the exact one-vertex form of deg ≤ D(V) (§3);
- the **insertion calculus**: three identities for removing one vertex, and **R1\* for all same-sign maps** (§3);
- **Theorem C in closed form**: the complete crossing structure at every vertex, from the determinant formula of the twentieth addendum (§4);
- **five counterexamples** to statements that would each have given progress, as explicit maps (§5);
- the conjecture **R1\*** — x_v ≤ k² at every vertex — with the evidence for it (§6). R1\* at every odd V would give the constant
  1/8 for every V. It is proved at V = 7 and V = 9 in the twenty-ninth addendum ([n4-gale-dual/](../n4-gale-dual/README.md)).

What was already published and is used here: Theorem L (deg = ½·lk(Γ, −Γ)) and the remark deg = ½(n_0(u) + n_0(−u)) of its §6
([n4-linking/](../n4-linking/README.md)); Theorem M, Theorem C and the identity behind Theorem M ([n4-bounds/](../n4-bounds/README.md));
Lemma W (|w_v| ≤ b), Theorem S, Σ_v w_v = 4·deg + X and the facts n_0 = n_4 = deg, n_1 = n_3 =: X independent of u
(due to Hattori and Masuda, *Theory of multi-fans*, 2003, equation (3.1) and Corollary 3.2)
([n4-depth-law/](../n4-depth-law/README.md)); Lemma A (one-vertex deletion costs at most b; its proof is the deletion identity) and
deg = M_4(v), the count at u = −C_v ([n4-two-removal/](../n4-two-removal/README.md)); D(V) exact for V ≤ 15
([n4-sparse-and-V14/](../n4-sparse-and-V14/README.md)); the same-sign theorem, the fold lemma and the closed form of Theorem C's map
on the symmetric moment curve with its determinant formula ([n4-same-sign/](../n4-same-sign/README.md), §4). No novelty is claimed.
Found with Claude.

## 1. Setting and notation

A **vertex map** is a V-gon of vectors C_0, …, C_{V−1} ∈ R⁴ in general position (every four independent). Facets of ∂C(V,4) are
t = {a, a+1, c, c+1} (indices mod V, the two edges disjoint); F = V(V−3)/2 facets. **s_t** = sign det(C_a, C_{a+1}, C_c, C_{c+1}),
the edges written in cyclic order. For generic u ∈ R⁴, **deg** = Σ_t s_t [u ∈ cone(C_t)] (independent of u; Theorem L's proof).
We orient so that deg ≥ 0 (a reflection of R⁴ flips every s_t) and let **q** = number of facets with s_t = −1. Γ is the closed
geodesic polygon on S³ through the C_i/|C_i|; e = (a, a+1) its edges.

For odd V put **k = (V−3)/2** (= b), so F = Vk and D = D(V) = k(k+1)/2. For a direction n let **W_n** = {facets t : n ∈ cone(C_t) or
−n ∈ cone(C_t)}. For a vertex v: **w_v** = the link degree at v (the degree of the link map of v; Lemma W of the seventh addendum);
**x_v = fixP(v) − fixQ(v) := Σ_{t ∌ v} s_t [C_v ∈ cone(C_t) or −C_v ∈ cone(C_t)]** (the "fixed part" at v); fix⁺(v), fix⁻(v) the
same sum restricted to +C_v resp. −C_v.

## 2. The degree as a count in every direction

**Theorem 28.1 (every-direction identity).** For every vertex map and every generic n ∈ R⁴, 2·deg = Σ_{t ∈ W_n} s_t.

*Proof.* Evaluate deg at u = n and at u = −n and add: a pointed cone cannot contain both n and −n. ∎ (This is the remark
deg = ½(n_0(u) + n_0(−u)) of [n4-linking/](../n4-linking/README.md) §6, there credited to Bihan's Theorem 2; it is restated because
§§2–3 are built on it.)

Interpretation. Write C_v = (p_v, h_v) with p_v ∈ n^⊥ ≅ R³ and h_v = ⟨C_v, n⟩. Every 4 × 4 determinant is linear in the h-column, so
replacing h by εh (ε > 0) changes no sign: deg, all s_t and W_n are unchanged. A facet lies in W_n iff its four projected points
have a positive dependence, i.e. iff the projected arc of one edge crosses the antipode of the projected arc of the other on S².
So 2·deg is the signed number of such antipodal crossing pairs in the projection along n, for every n (the limit n → C_v is
Lemma 28.7 below). For a same-sign map every projection has |W_n| = 2·deg.

**Theorem 28.2 (sign = sweep).** Let e = (a, b) be an edge, U = span(C_a, C_b), and f = (c, d) a disjoint edge. Then
det(C_a, C_b, C_c, C_d) = det_U(C_a, C_b)·det_{U^⊥}(c′, d′), with c′, d′ the projections to U^⊥. So, with U^⊥ oriented so that
(C_a, C_b, u₁, u₂) is positive, s_{(e,f)} is the direction in which the arc f sweeps around the great circle of e (the sign of its
pencil angle Δθ ∈ (−π, π)). A map is same-sign iff every column path winds monotonically around every edge. ∎

**Theorem 28.3 (alternation in one row).** For an edge e and a generic n let W_e⁺(n) be the number of positive facets {e, f} in W_n,
and h = ⌈(V−3)/2⌉. Then W_e⁺(n) = p + m, where p counts the column arcs that cross the triangle Δ(n, −e) of the great 2-sphere
Σ = span(C_a, C_b, n) in the "up" direction and m those that cross Δ(−n, −e) "down"; p, m ≤ ⌈r_e/2⌉ ≤ h, with r_e the number of
crossings of Σ by the column path of e. Hence (W_e⁺(n) − h)⁺ ≤ min(p, m): a row exceeds h only if its column path crosses the lune
over −e on both sides.

*Proof.* The column path of e (the polygon minus e and its two neighbours) crosses Σ alternately up and down, each arc at most once;
by Theorem 28.2 a positive facet in W_n is an up-crossing of Δ(n, −e) or a down-crossing of Δ(−n, −e) (and the two cannot both
happen for one arc). ∎

**Theorem 28.4 (q-refined Theorem M on C(V,4)).** For every vertex map on C(V,4),

    4·deg < F + (p_c − V)/2 + (3/2)·q ≤ F + (3/2)·q,   i.e.   deg < V(V−3)/8 + (3/8)·q,

where p_c ≤ V is the number of positive facets among the V consecutive-four facets {i, i+1, i+2, i+3}. In particular every family of
maps with q = o(V²) has deg ≤ V²/8 + o(V²): the constant 1/8. (The form V²/8 + O(V) needs q = O(V). For deg < 0 apply the theorem to the mirror image.)

*Proof.* Theorem M's proof ([n4-bounds/](../n4-bounds/README.md), [note](../n4-bounds/note/n4bounds.pdf), steps 2 and 4) gives
4·deg = Σ_e w_e − (p − q) − X_D + Y_D, where X_D, Y_D are the sums of the defects D_t ∈ (0, ½) over the positive resp. negative facets
(step 2 there; not the integer X = n_1 of §3), and step 5 there gives w_e ≤ ⌊(p_e − 1)/2⌋ for every edge e (p_e = number of positive
facets containing e, m_e = number of facets containing e); X_D > 0 when q = 0 and Y_D < q/2; only its incidence-counting step changes on C(V,4): a polygon edge {i, i+1} lies in V − 2 facets; a cross edge lies
in 3 facets at cyclic distance 2 and in 4 at distance ≥ 3; a consecutive-four facet has 3 polygon and 3 cross edges, every other facet
2 and 4. Then Σ_poly ⌊(p_e − 1)/2⌋ ≤ (Σ_poly p_e − V)/2 = (2p + p_c − V)/2 and Σ_cross w_e ≤ #{cross e : p_e ≥ 3} ≤ F (a cross edge has
m_e ≤ 4, so ⌊(p_e − 1)/2⌋ ≤ 1), which give the bound with p = F − q. At q = 0 it reads 4·deg < F, i.e. deg < V(V−3)/8 (the published
same-sign maximum is the smaller D(V), Theorem 20.4 of [n4-same-sign/](../n4-same-sign/README.md)). ∎ (Incidence counts checked by the
reviewer at V = 5, 6, 7, 9, 11; 0 violations on 471 maps; `referee/batch2/`.)

**Theorem 28.5 (the N′ bound).** For every vertex map and every generic n,

    deg ≤ F/4 + [V even]·V/8 + ¼·N′(n),   N′(n) := Σ_e (W_e⁺(n) − h)⁺,   h = ⌈(V−3)/2⌉.

*Proof.* By Theorem 28.1, 2·deg ≤ |W_n ∩ P| (P = positive facets) and Σ_e W_e⁺(n) = 2|W_n ∩ P|; so 4·deg ≤ Σ_e W_e⁺(n) ≤ V·h + N′(n),
and V·h = F + [V even]·V/2. ∎ Hence the 1/8 bound (V(V−3)/8 at odd V) holds for every map having a direction with N′(n) = 0, and
deg ≤ V²/8 + O(V) for every map with min_n N′(n) = O(V).

**Proposition 28.6 (accounting identity; flat reduction).** (a) N′(n) = 2·|W_n ∩ Q| + deficit(n) − slack, with Q the negative facets,
deficit(n) = Σ_e (h − W_e⁺(n))⁺ ≥ 0 and slack = V·h − 4·deg = F + [V even]·V/2 − 4·deg. (From Σ_e W_e⁺ = 4·deg + 2|W_n ∩ Q|.) ∎
So N′(n) = 0 constrains only near-extremal maps: it needs a direction in which the negative facets are nearly invisible and the rows
balanced.
(b) Let M⁺(Γ) = E_u ½|W_u ∩ P| (the mean over uniformly random directions; M⁺ is the total cone measure of the positive facets, so
deg ≤ M⁺). Then

    sup over polygons of M⁺ = ½ · sup over (Γ, n) of |W_n ∩ P|.

*Proof.* For Γ^ε := (p_v, ε h_v) (heights along n scaled), (p, h) ∈ cone(C^ε_t) ⟺ (p, h/ε) ∈ cone(C_t); as ε → 0 the indicator tends to
[n ∈ cone(C_t)] for h > 0 and to [−n ∈ cone(C_t)] for h < 0, so by dominated convergence M⁺(Γ^ε) → ½|W_n ∩ P| while every s_t and W_n
stay fixed. ∎ So any bound of the form deg ≤ M⁺ is a statement about one direction at a time. Evidence (not a theorem): numerically
found polygons have |W_n ∩ P| − F/2 = −0.5, 1, 3.5, 7, 11.5, 16 at V = 9, …, 19, i.e. M⁺ − F/4 = −0.25, 0.5, 1.75, 3.5, 5.75, 8,
growing like V²/16 (exact integer counts on explicit maps, reproduced by the reviewer's own annealer for V ≤ 13); if that trend
continues, no argument through M⁺ can beat 3/16.

## 3. At one vertex

**Lemma 28.7 (vertex identity).** For every vertex v: **fix⁻(v) = deg** (this half is the count M_4(v) at u = −C_v of
[n4-two-removal/](../n4-two-removal/README.md) §1 and [n4-same-sign/](../n4-same-sign/README.md) §2) and **fix⁺(v) = deg − w_v**; hence
**x_v + w_v = 2·deg**.

*Proof.* Let δ ∈ C_v^⊥ be generic and ε → 0. At u = C_v + εδ: for t ∌ v, u ∈ cone(C_t) iff C_v ∈ cone(C_t) (general position); for t ∋ v,
u = λ_v C_v + Σ λ_m C_m with all λ > 0 iff (projecting to C_v^⊥) δ lies in the projected 3-cone, and then λ_v → 1 > 0. The signed count
of the latter is w_v, so deg = fix⁺(v) + w_v. At u = −C_v + εδ: for t ∋ v a positive combination equal to −C_v + εδ forces λ_m → 0
(m ≠ v) and then λ_v = −1, impossible; so deg = fix⁻(v). Add. ∎

**Lemma 28.8 (the link degree is a wedge crossing count).** w_v is, up to a global sign, the signed number of crossings of the path
C_{v+2} → … → C_{v−2} with the wedge {−αC_{v−1} − βC_{v+1} + γC_v : α, β > 0, γ ∈ R} ∩ S³ of the great 2-sphere
span(C_{v−1}, C_v, C_{v+1}) ∩ S³. In particular |w_v| ≤ ⌈(V−4)/2⌉ = b, i.e. Lemma W of the seventh addendum (whose proof — the same
evaluation at u = −C_{v+1} and the same alternation along the fan — this is, read as a crossing count).

*Proof.* In the unit sphere of C_v^⊥ let A, B, p_j be the normalised projections of C_{v−1}, C_{v+1}, C_j. Evaluate w_v at δ = −B
(perturbed): a pointed cone generated by B and two other vectors cannot contain −B, so the facets {v, v+1, j, j+1} contribute 0; a facet
{v−1, v, j, j+1} contributes iff the arc p_j p_{j+1} meets J, the short arc from −B to −A on the great circle G = span(A, B), with sign
± the crossing direction (one fixed sign for the whole fan). The first of these arcs, B → p_{v+2}, meets G only at B ∉ J; the path
p_{v+2} → … → p_{v−2} has V − 4 arcs, each meeting G at most once, and consecutive crossings of a great circle have opposite directions;
the crossings of J are a subset of them, so their signed number is at most ⌈(V−4)/2⌉ in absolute value. ∎ The bound is attained at every
vertex of Theorem C (§4).

**Lemma 28.9 (per-row parity bounds; odd V).** For a row e = (a, a+1) not through v, let σ⁻_e(v) = Σ_f s_{ef}[−C_v ∈ cone(e ∪ f)] and
σ⁺_e(v) likewise with +C_v, and let i be the position of v in the column path c_0 = C_{a+2}, …, c_{2k} = C_{a−1}. Then
σ⁻_e(v), σ⁺_e(v) ≤ k if i is even and ≤ k − 1 if i is odd.

*Proof.* −C_v ∈ cone(e ∪ f) iff the arc f meets the triangle Δ(−C_v, −C_a, −C_{a+1}) of the great 2-sphere S = span(C_a, C_{a+1}, C_v);
by Theorem 28.2 positive facets are crossings of S in one direction. The two arcs at v end on S and meet it nowhere else, so the crossings
come from the sub-paths c_0 → … → c_{i−1} and c_{i+1} → … → c_{2k}, each alternating; at most ⌈(i−1)/2⌉ + ⌈(2k−1−i)/2⌉ = k (i even) or
k − 1 (i odd) have a given direction. Same for +C_v. ∎ (Summed over the 2k + 1 rows: 2k²; this alone gives only the constant 1/4.)

**Corollary 28.10 (one vertex decides).** Odd V. Since 2·D = k² + k:
(a) deg ≤ D ⟺ x_v + w_v ≤ k² + k, for one (equivalently every) vertex v.
(b) If x_v ≤ k² at some vertex v, then deg ≤ D (by (a) and |w_v| ≤ k).
(c) **Conjecture R1\***: x_v ≤ k² at every vertex; equivalently w_v ≥ 2·deg − k² at every vertex; equivalently (by Lemma 28.7, since
2·D = k² + k) k − w_v ≤ 2(D − deg) at every vertex. At deg = D it says w_v = k at every vertex: every vertex link of an extremal map is extremal.
R1\* is strictly stronger than deg ≤ D(V) at odd V; but R1\* at every odd V implies |deg| ≤ D(V − 1) + b at every even V (Lemma A from
V − 1), i.e. the constant 1/8 for all V.

**Theorem 28.11 (insertion calculus).** Let Γ′ = Γ ∖ v (a map on C(V−1, 4)) and let the **fan** of v be the 2k − 1 facets
{v−1, v+1, j, j+1} of C(V−1, 4) (j = v+2, …, v−3), with deg_B(M) := Σ_fan s [M ∈ cone(fan facet)] for M off the fan's boundary. Then
(i) **x_v = 2·deg(Γ′) − y_v**, y_v := deg_B(C_v) + deg_B(−C_v);
(ii) **deg(Γ) = deg(Γ′) − deg_B(−C_v)** (Lemma A of [n4-two-removal/](../n4-two-removal/README.md), in this notation);
(iii) **w_v = deg_B(C_v) − deg_B(−C_v)**;
(iv) |deg_B(M)| ≤ k for every M (odd V).
Hence **k² − x_v = 2(D(V−1) − deg(Γ′)) + (k + y_v).**

*Proof.* The facets of Γ′ are the facets of Γ avoiding v together with the fan. (i) Theorem 28.1 for Γ′ at n = C_v (generic for Γ′):
2·deg(Γ′) = x_v + deg_B(C_v) + deg_B(−C_v). (ii) Theorem L's count for Γ′ at u = −C_v and Lemma 28.7: deg(Γ′) = fix⁻(v) + deg_B(−C_v) =
deg + deg_B(−C_v). (iii) The same at u = +C_v: deg(Γ′) = fix⁺(v) + deg_B(C_v) = deg − w_v + deg_B(C_v); subtract (ii). (iv) M ∈ cone(C_{v−1},
C_{v+1}, C_j, C_{j+1}) iff the arc C_j C_{j+1} meets the triangle Δ(M, −C_{v−1}, −C_{v+1}) of the great 2-sphere span(C_{v−1}, C_{v+1}, M); the
2k − 1 arcs of the path C_{v+2} → … → C_{v−2} cross that sphere at most once each and in alternating directions, the crossings of the triangle
are a subset of them with the same signs, so |deg_B(M)| ≤ ⌈(2k−1)/2⌉ = k. ∎
On every deg = D map we checked, every vertex has deg(Γ′) = D(V−1) and y_v = −k (and so do the tight vertices of the deg = D − 1 maps of
§6). But **y_v ≥ −k is false in general** (§5.5): a bad fan forces a low deleted degree, and R1\* cannot be split into "the theorem at V − 1"
plus a one-sphere lemma.

**Proposition 28.12 (first decomposition).** Odd V. With Δ_v := k − w_v ≥ 0, X = n_1 (the number defined in the seventh addendum,
Σ_v w_v = 4·deg + X), q_v = the number of negative facets containing v and M_1(v) = Σ_{t ∌ v} s_t [C_v has exactly one negative
coordinate in the basis C_t]:

    k² − x_v = ½·Σ_{v′ ≠ v} Δ_{v′} + ½·(M_1(v) − q_v),   M_1(v) − q_v = X − k − Δ_v.

*Proof.* At u = C_v + εδ, n_1(u) = M_1(v) + m_1(v) with m_1(v) the link's count of facets with exactly one negative projected coordinate;
for the link, m_0 = m_3 = w_v, m_1 = m_2 (the link analogue of n_1 = n_3, by δ ↦ −δ) and Σ_{t ∋ v} s_t = 4k − 2q_v, so
m_1(v) = 2k − q_v − w_v. Then use X = n_1(u) (independent of u, seventh addendum §1), Lemma 28.7 and Σ_v w_v = 4·deg + X. ∎ The local condition M_1(v) ≥ q_v is false at most vertices of mixed-sign maps (down to −14 on the reviewed
maps), so R1\* is a global statement: no inequality at v alone can prove it.

**Theorem 28.13 (R1\* for same-sign maps).** For every same-sign map on C(V,4), V odd, x_v ≤ k² at every vertex.

*Proof.* Theorem S (S1) of the seventh addendum gives X ≥ 2k − w_v for every v; put it into Proposition 28.12:
2(k² − x_v) ≥ Σ_{v′≠v} Δ_{v′} + (2k − w_v − k − Δ_v) = Σ_{v′≠v} Δ_{v′} ≥ 0. ∎

## 4. Theorem C in closed form

Let V = 2k + 3 be odd and C_i = (−1)^i (cos t_i, sin t_i, cos 3t_i, sin 3t_i), t_i = πi/V (Theorem C of [n4-bounds/](../n4-bounds/README.md)).

**Theorem 28.14.** (a) With Φ(s) = (cos s, sin s, cos 3s, sin 3s) and θ = π(V + 1)/V, C_i = Φ(iθ); the map is invariant under the rotation
Φ(s) ↦ Φ(s + θ) of R⁴ (determinant +1), so all vertices are equivalent.
(b) For any four angles, **det(Φ(s₁), Φ(s₂), Φ(s₃), Φ(s₄)) = 16·∏_{l<m} sin(s_m − s_l).**
((a) and (b) are in the proof of Proposition 20.5 of [n4-same-sign/](../n4-same-sign/README.md), there with the angle written
2πi(m+1)/V = iθ; they are repeated because (c) is computed from them.)
(c) All facets have the same sign (known), and **at every vertex v the facets t ∌ v with ±C_v ∈ cone(C_t) are exactly the k² pairs of arcs at
even index distance** of the path C_{v+1} → … → C_{v−1} (arcs numbered 1, …, 2k+1; pairs (i, j) with j ≥ i + 2 and j − i even), all
positive. Hence x_v = k², and w_v = k at every vertex.

*Proof.* (a) (−1)^i e^{it_i} = e^{i(t_i + iπ)} and (−1)^i e^{3it_i} = e^{3i(t_i + iπ)}. (b) In the complex coordinates (z, z̄, z³, z̄³), z = e^{is},
the determinant is a nonzero constant times ∏_l z_l^{−3}·det[z_l⁶, z_l⁴, z_l², 1] = ∏_l z_l^{−3} ∏_{l<m}(z_m² − z_l²), and
z_m² − z_l² = 2i e^{i(s_l + s_m)} sin(s_m − s_l); the phases cancel, and the constant is 16 (checked numerically). (c) By (a) take v = 0. For
0 < m − l < V, sin((m − l)θ) has sign (−1)^{m−l}; the six pair signs of a facet multiply to +1 (same sign). The dependence among
Φ(u₀), …, Φ(u₄), u = (0, aθ, (a+1)θ, cθ, (c+1)θ), has coefficients μ_r = (−1)^r det(Φ(u_l), l ≠ r) ∝ 1/∏_{l≠r} sin(u_r − u_l) (by (b), with a
common factor), so ±C_0 ∈ cone(C_a, C_{a+1}, C_c, C_{c+1}) iff σ_r := ∏_{l≠r} sign sin(u_r − u_l) agrees for r = a, a+1, c, c+1. One finds
σ_a = σ_{a+1} = (−1)^{a+1} and σ_c = σ_{c+1} = (−1)^{c+1}, so the facet crosses iff c − a is even. Their number is Σ_{m=2}^{2k}⌊m/2⌋ = k².
x_v = k² follows, and w_v = 2·deg − x_v = k² + k − k² = k by Lemma 28.7. ∎ (Proof of (c) by the batch-4 reviewer; brute force at every
vertex for V = 7, …, 31 in `verify28.py`.)

So Theorem C saturates everything at once: x_v = k², w_v = k, fixQ(v) = 0 and fx(v) = 0 (§5), and in each row the crossing facets have
−C_v in the cone when v's position is even (k of them) and +C_v when it is odd (k − 1), the template of Lemma 28.9 (so
fix⁻(v) = k(k+1)/2 = deg and fix⁺(v) = k(k−1)/2 = deg − w_v).

## 5. Counterexamples

Each is an explicit map in [certificates/](certificates/) checked by `verify28.py`; the exact cell enumerations are the reviewers'. Here
fx(v) = Σ_e (W_e^{fix,+}(v) − h)⁺, W_e^{fix,+}(v) = number of positive facets of row e in the fixed part at v; since fixed facets lie in W_n for
every n near C_v, **N′(n) ≥ fx(v) in every cell next to C_v**.

1. **"Some vertex direction has N′ = 0" (V1) is false.** `V1_counterexample_V11.npy` (V = 11, deg 7, q 11): fx(v) ≥ 1 at every vertex. The
   exact enumeration of all 141,306 cells nevertheless finds N′ = 0 in 28,918 of them (`referee/batch3/`).
2. **"Some vertex has fx ≤ 1" (V1′, c = 1) is false**, at V = 13 and 15, on near-extremal maps (deg ≥ D − (k − 1)):
   `V1prime_c1_counterexample_V13.npy` (deg 11, q 17), `V1prime_c1_counterexample_V15.npy` (deg 16, q 25), min_v fx = 2. Found by the
   batch-3 reviewer; exact enumeration of the V = 13 map: min N′ = 0 in 7,426 of 502,736 cells.
3. **"(V1″) with a constant c ≤ 3" is false at V = 17.** `V1second_c3_counterexample_V17.npy` (deg 23 ≥ D − (k − 1) = 22, q 16): fx =
   (7, 5, 7, 4, 10, 4, 7, 4, 7, 6, 4, 4, 4, 5, 4, 4, 4), and the reviewer's exact cell enumeration gives min N′ ≥ 4 in the cells next to every
   vertex (`referee/batch4/`). The best constants found at V = 13, 15, 17 were 2, 2, 4: the vertex route to "some direction has N′ = 0" has no
   bounded constant in sight. N′ = 0 still occurs, next to edge midpoints (0.99 % of random directions).
4. **The per-row two-sided ("lune") bound σ⁺_e(v) + σ⁻_e(v) ≤ k (or k − 1) is false**: excess up to 4 on the certificates above
   (`verify28.py`, section C). The two half-counts of a row can be saturated together row by row; only their average is constrained.
5. **"y_v ≥ −k" (Lemma Y) is false**, by the largest possible margin: `lemmaY_counterexample_V{9,11,13}.npy` have, at vertex 0 and with
   deg = 1, y_0 = −5, −7, −9 = −(2k − 1) (the floor of Theorem 28.11(iv)) and deg(Γ ∖ 0) = −2, −3, −3. (Maps by the batch-4 reviewer.)

Also refuted in the reviews and recorded there (no map needed here): a per-edge version of Theorem 28.1 (with A_n(e) := Σ_{f} s_{ef}
[{e, f} ∈ W_n] the signed count of row e, so that Σ_e A_n(e) = 4·deg, the bound A_n(e) ≤ (V−3)/2 + O(1) fails: an edge can count V − 4,
`referee/batch2/`), and "two disjoint rows cannot both have positive cone measure far above h/2" (the reviewer's climbs,
`referee/batch2/`, where the quantities are defined).

## 6. Conjecture R1\* and the evidence

**Conjecture R1\*** (Corollary 28.10(c)): for odd V, every vertex map on C(V,4) has x_v ≤ k² at every vertex. Proved here for same-sign maps (Theorem 28.13), and in the twenty-ninth addendum for every map at V = 7 and V = 9.

Evidence beyond that: annealing attacks on max_v x_v − k² under deg ≥ D − 1 and deg = D found no violation in 12,752,247 states at V = 9, 11, 13
and 3,609,268 at V = 15; the reviewers' independent attacks at V = 7–11 found none either. The bound is attained at deg = D (where it forces
w_v = k at every vertex: in every one of 390,391 / 121,174 / 42,861 / 30,960 deg = D states at V = 9, 11, 13, 15) and at deg = D − 1 on
mixed-sign maps (`R1star_tight_mixed_V9_deg5.npy`, `R1star_tight_mixed_V11_deg9.npy`: q = 5, max_v x_v = k²). No deg = D state with q > 0 was
ever reached (observation, not a theorem).

Also open: whether every polygon has some direction with N′(n) = 0 (true on every map enumerated exactly so far, V = 9–19; the lowest share of
zero directions seen is 1.5 % of the cells at V = 13 (exact) and about 1 % of random directions at V = 17 (Monte Carlo)); that would give
1/8 by Theorem 28.5.

## 7. Files

| file | what |
|---|---|
| `verify28.py` | checks Theorem 28.14 (V = 7–31), Theorems 28.1, 28.4, 28.11, Lemmas 28.7–28.9 and Proposition 28.12 on 320 random maps (V = 7–15, both parities), and every certificate of §5–§6; `python3 -I verify28.py` (numpy, ~5 s); output in `verify28.log` |
| `code/p347lib.py`, `code/p348lib.py` | x_v, deg, link degrees w_v, fx(v); the annealers used for the evidence of §6 |
| `certificates/*.npy` | the maps of §5 and §6 (V × 4 arrays) |
| `referee/batch2/`, `referee/batch3/`, `referee/batch4/` | the three cold-review reports with the reviewers' scripts and logs (exact enumerators with Zaslavsky completeness certificates, own encoders, own counterexample searches) |

## 8. How this was done

Hand mathematics and computations by Claude (Anthropic; models Fable 5.1 and Opus 5.5) with Laughing Bear, 9–10 December 2026. Every result
was cold-reviewed in a fresh session (Claude Fable 5.1) that re-derived the proofs and wrote its own code; the reviewers found and corrected
several errors before publication (the sign of a chart criterion behind Theorem 28.3, the slack in Proposition 28.6(a), a factor 2 in
Lemma 28.9's sum and in the reformulation of Corollary 28.10, the direction of that equivalence, the Lemma Y certificates of §5.5 (our
original files were lost; the maps published are the reviewer's), a survival claim for (V1′) that the reviewer refuted, and overstated
scopes; the incidence counts of Theorem 28.4 were corrected by us before the review and verified by it), proved Theorem 28.14(c), and
found counterexamples 2 and 5. Not peer-reviewed.
Responsibility for errors is ours.
