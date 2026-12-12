# Referee report — batch 8 (P361–P365), 2026-12-11

Package: `batch8-review-2026-12-11-package.zip`, SHA256 `06e2efe51d28c8686d42d7215d5963dbd47a9f3ef0fa6dde0760fcd2fa8b1bc2` (verified).
I read the files in the README order: README, CLAIMS.md, then records 3, 1 and 2. I used no other context, except the batch-6 report, which I consulted only to identify the reviewed 241-complex set and its conventions. I wrote my own code for every item marked OWN (`reflib8.py` and the scripts in `referee-batch8-2026-12-11.zip`; standard library + numpy + scipy, no project library). The authors' scripts were run only as oracles, from my unpacked copy; their reruns are in `logs/oracle/`.

**Result in one paragraph.** The central claims hold. **Theorem A is proved:** for every k ≥ 2, F5(Z_k) ≤ k² − k + 1. I checked the hand proof line by line and found only cosmetic gaps. My own integer code also confirms A1–A4, the partition and the certificate for k = 2…20. Together with the reviewed batch-5 dictionary and batch-6 Fact, this gives R1\* on the whole family Z_k. **F\* is refuted** for every k ≥ 6. The hand argument for k ≥ 13 is correct, and my own exact checker accepts all seven integral primal solutions for k = 6…12. **Lemma G is correct.** Its proof has one incomplete sentence, but the conclusion is right (brute force, N = 8…20). **The V = 9 parity certificates are correct:** 241/241 accepted, using only T(1,4), T(3,6), T(1,6). They are clean packings, LP-optimal, and cover exactly the reviewed 241 complexes. So Conjecture P (and its integral form P′) holds at V = 9. The V = 11 certificates check exactly (165/165), and every stored coordinate set reproduces its facet list. L1–L4 are correct. I found **two substantive errors**, neither in a proved claim. (E1) The §3.6 count of locally "free" three-crossing faces uses a currency notion that ignores the grid boundary. Counted with Lemma G's own sharing rule, such faces are not rare: they occur in most near-tight walk states, all on the boundary row s = 1 or column t = k. (E2) The last sentence of L5 (record 1) has its parity backwards. It fails on all 166,224 tested edge pairs, and the corrected version holds on all of them.

---

## 1. Verdicts

| Claim | Verdict | Basis |
|---|---|---|
| 1a Lemma Z1 | **CONFIRMED** | case analysis checked line by line; own exact check k = 2…20 (all pairs), U = 2k² − 2k + 1 |
| 1b Lemma Z2 | **CONFIRMED** (wording fix E5) | one-line proof correct; uncovered-by-F\* = free pairs checked for k = 3…30 |
| 1c F\* false for k ≥ 6 | **CONFIRMED** | k ≥ 13 by hand: U_free = (k−4)(2k−7) > k² ⇔ k ≥ 13. k = 6…12: own exact check of `Zprimal_N14..26.json` (complex = own Gale complex; all F\* relations satisfied; objective 37, 55, 77, 103, 133, 167, 205 > k²). Own LP: F\*(Z_k) = 2k² − 8k + 13 for k = 3…10 |
| 1d L1 | **CONFIRMED** | proof checked; exact Gale-dual hull test on 43,012 faces of 2,817 random paths, 0 failures |
| 1d L2 | **CONFIRMED** | proof checked (computation in §4.6); numerics, 0 failures |
| 1d L3 | **CONFIRMED** (given L2 and ι = ±σ) | proof checked; 32,325 block faces (every gap ≥ 4) and 10,687 windows, 0 failures |
| 1d L4 | **CONFIRMED** | proof checked; 6,918 instances, 0 failures |
| 1d L5 | **CONFIRMED WITH FIXES** | the first part ("three consecutive cross edges", the half-unit) is correct (1,101 instances). **The last sentence is false: the parity is reversed** (E2) |
| 1e V = 9 units, packings, greedy, Z_k tables | EVIDENCE ONLY | Z_k tables reproduced by own LP (k ≤ 10) and an oracle rerun of `zk_table.py 16`; the rest not rerun |
| 2a `f5lib` = sphere LP | **CONFIRMED** | own LP (exact crossing tests, own cycles) = `f5lib.phi` on Z_3…Z_8 and 300 random paths, F5 and F\*: 0 mismatches. Oracle rerun of `validate.py`: identical output (328 comparisons) |
| 2b Z_k certificate | **CONFIRMED** (now proved for all k by 4a) | own exact check k = 2…20 (same objects as Theorem A) |
| 2c F5 stress tests | EVIDENCE ONLY | totals reproduced from the walk files (67,644; control 12,345 with 329 violations); all 12 stored best configurations recomputed with own LP, equal |
| 3a parity tiling | **CONFIRMED** | elementary proof (§4.7); own check k = 2…12 |
| 3b odd tails nominal | **CONFIRMED** | own Gale evenness, N = 8…16, every odd tail: every tile nominal, U = k² |
| 4a Theorem A | **CONFIRMED — PROVED for every k** | line-by-line check of (O), A1–A4, the partition and the counting (§4.1); own exact check k = 2…20 with negative controls; own LP: F5(Z_k) = parity LP(Z_k) = k² − k + 1 for k ≤ 10 |
| 4b Lemma G | **CONFIRMED WITH FIXES** | conclusion and edge positions correct (brute force N = 8…20); the uniqueness sentence skips the window case (E3) |
| 4c V = 9 parity certificates | **CONFIRMED** | own checker: 241/241, 241 complexes = the reviewed set, faces T(1,4) 166, T(3,6) 177, T(1,6) 167, all weights 1, clean, cost = own parity LP on all 241 |
| 4d evidence for P | EVIDENCE ONLY | totals and maxima reproduced; 3,968 stored states recomputed (0 mismatches). **§3.6 rarity statement wrong** (E1) |
| 5a V = 11 certificates | **CONFIRMED (as evidence)** | own checker: 165/165, parity faces only, cost = own parity LP on all 165; stored g reproduces the facets on 165/165 |

---

## 2. What is PROVED now

**(P1) Theorem A (all k, no assumptions).** For every k ≥ 2, the F5 LP of Z_k is ≤ k² − k + 1. So is the parity LP, since every face used is a parity face. The proof uses only elementary geometry of points on a circle, the definition of the LP, and the fact that the facets around a face with 6-label complement form one cycle (batch 5, reviewed).
  **Consequence (assumes the batch-5 dictionary and the batch-6 Fact):** Φ_LP(Z_k) ≤ Φ_face(Z_k) ≤ k² − k + 1 < k². So **R1\* holds on Z_k for every k**, the family with U = 2k² − 2k + 1. Equality F5(Z_k) = k² − k + 1 is computed (own LP k ≤ 10; authors to k = 24), not proved, and it is not needed.

**(P2) F\* is false for every k ≥ 6 (V ≥ 15), already on real paths.** This is an LP statement and needs no dictionary. For k ≥ 13 the proof is by hand. For 6 ≤ k ≤ 12 it rests on exact integral primal solutions, verified by my own code.

**(P3) Lemma G (all k).** Two different parity faces have at least four common labels only when they are grid neighbours or consecutive windows. In those cases they have exactly four, and that 4-set lies in exactly those two parity faces. The edge positions are as stated in record 3.

**(P4) Conjecture P and its integral form P′ at V = 9.** Take any labelled simplicial 3-sphere on ≤ 8 of the labels 0..7, i.e. any labelling of the 47 spheres of the batch-5 list. If U ≥ 10, its parity-face LP is ≤ 8: the certificates give exactly the LP value, so the maximum is 8. If U ≤ 9, the LP is ≤ U ≤ 9 trivially. In both cases a clean packing of cost ≤ 9 exists. With the dictionary this gives R1\* at V = 9 for a third time, now from three faces only. The proof assumes the batch-5 sphere enumeration and the batch-6 coverage (241 complexes with U ≥ 10). I confirmed the certificate file covers exactly that set, as well as the P358 file's set.

**(P5) Local lemmas, all k.** Z1, Z2; L1, L2, L3, L4. The ι statements in L3 and L4 use the dictionary ι = ±σ, which my numerics also confirm. L5 holds without its last sentence. P363 3a holds.

**Exact computations (not all-k proofs):** P363 3b for N = 8…16; the 165 V = 11 parity certificates (evidence for P at V = 11 on those states).

**Not proved:** F5, P or P′ for any V ≥ 11 (beyond sampled states); the exact values of F5(Z_k) and Φ(Z_k); any discharging rule.

---

## 3. Errors, with locations

- **E1 (record 3 §3.6; `logs/p364/p364_summary.log` lines 35–38; CLAIMS 4d) — the "free face" count ignores the grid boundary.** `local364.roles` labels t0t1 = X+, t1t2 = X−, t3t4 = Y+ and t4t5 = Y− as currency on every block. By Lemma G, X− is shared only if s ≥ 2 (partner (s−1, t)), and Y+ only if t ≤ k − 1 (partner (s, t+1)). On the boundary row s = 1 and column t = k these facets are private. Counted correctly (`item9b_freefaces.py`, distinct stored near-tight states, U > k², value ≥ k² − 2):

  | V | states | states with a grid-free 3-crossing block | grid-free faces | of them interior | naive-free (record's notion) |
  |---|---|---|---|---|---|
  | 11 | 1,600 | 1,518 | 2,282 | 0 | 43 states (all T(1,8)) |
  | 13 | 1,050 | 855 | 1,554 | 0 | 0 |
  | 15 | 918 | 467 | 835 | 0 | 0 |
  | 17 | 400 | 400 | 1,380 | 0 | 0 |

  On every one of the 6,051 grid-free faces, the face's own LP reaches tile sum 3 = nominal + 1, whatever the prices. So **"on walk states they are rare: 2 of 913" is wrong as a statement about the LP's sharing structure.** The same applies to the claim that each of the 12 local types has 1 or 2 currency facets: on the boundary these may all be private. In the majority of hard states, an over-full boundary tile forces no sign on any shared facet. (I cannot reproduce the 913-state sample, and the 173-configuration sampler is not shipped. My own sampler gives 19 of 600 = 3.2% free configurations, the same order as 8/173.) The record's warning is genuine, and this makes it stronger (§4.9).

- **E2 (record 1 §3, L5, last sentence) — parity reversed.** For consecutive edges uv, vw (traversal u→v→w), L2 gives σ(vw)/σ(uv) = −(−1)^{e(u,w) + [v between u and w]}. So **σ is equal iff [v between u and w] + e(u, w) is odd**, not even. Numerically, the stated version holds on 0 and the corrected version on all 166,224 consecutive pairs (`item6_local.py`). A quick check: window, edges 01 then 12 (v between, e = 0) have equal σ, because τ alternates in L3. The sentence describes how a point+triangle facet replaces a chord facet in two-unit chains. Any rule built on it would choose exactly the wrong edges. No proved claim uses it.

- **E3 (record 3 §3.2, proof of Lemma G, last paragraph) — incomplete uniqueness step.** "A third parity face containing X(s,t) would have to contain Δ_{2t}, which by the same count forces b′ = 2t." But the window T(2t−1, 2t+2) also contains Δ_{2t} in its middle, with b′ = 2t + 2. The conclusion survives because that window does not contain 2s (2s ≤ 2t − 4). The same holds for Y(s,t): the window T(2s−3, 2s) contains Δ_{2s−1} but not 2t + 1. The singleton case needs a sentence too: four consecutive labels a+1..a+4 lie only in the windows T(a, a+3) and T(a+2, a+5). Brute force confirms every claim of the lemma for N = 8…20.

- **E4 (record 3 §2, "The family") — cosmetic.** θ = 2 arctan τ lies in [π/2, π), not (π/2, π): label 1 has τ = 1. This is harmless.

- **E5 (record 1 §1, after Lemma Z2) — loose "iff".** "Around an end block iff i ≤ 2 or j ≥ n−1" is false as stated: (1, 3) has i ≤ 2 but lies on no end block (it lies on a window). The correct form is (i ≤ 2 and j ≥ 6) or (j ≥ n − 1 and i ≤ n − 5). The stated conclusion (uncovered = free pairs) is right; checked for k = 3…30.

- **E6 (record 1 §1, theorem proof) — formula range.** U_free = Σ_{d≥5}(2k−3−d) = (k−4)(2k−7) holds only for k ≥ 4 (it gives 1 at k = 3, where the true value is 0). It is used only for k ≥ 13.

- **E7 (record 3 §3.4) — wording.** "Conjecture P holds at V = 9 for all labelled spheres" should read "for all labelled simplicial 3-spheres on ≤ 8 of the labels 0..7 (batch-5 list): by certificate if U ≥ 10, trivially if U ≤ 9".

- **E8 (record 3 Lemma A1) — elided step, not an error.** The step "one-signed dependence ⇒ 0 ∈ int conv g_Q" needs the four points to be affinely independent. This holds because the dependence is unique (any three are independent) and has nonzero coordinate sum, while an affine dependence has sum 0.

Note on CLAIMS 5a: 2 of the 165 V = 11 certificates (indices 72 and 110) are not clean packings. Each leaves one non-H facet uncancelled. They are valid weight-1 certificates, which is all 5a claims. As evidence for P′, the count is 163/165.

---

## 4. Item-by-item notes

### 4.1 Item 1 — Theorem A, line by line
- **(O) and scaling.** g_l = ε_l(1+τ²)(cos θ, sin θ, 1) with θ = 2 arctan τ, which is increasing in τ = p(l) + 1. So g_l = ε_l c_l u_{p(l)} with c_l > 0, and the u's are lifts of points in counter-clockwise order on an arc. det(u_α, u_β, u_γ) is twice the signed area of the triangle, so it is positive in counter-clockwise order and its sign is the sign of the sorting permutation. Multilinearity gives the ε-product. Checked on all triples, k ≤ 20.
- **A1.** Σλ_l g_l = 0 ⇔ (λ_l ε_l c_l) is an affine dependence of the y_{p(l)}. Four points on a circle are in strictly convex position, and their unique affine dependence alternates in circle order (Radon = diagonals). So λ is one-signed ⇔ ε alternates in p-order. Interior: see E8. Checked on every 4-set for k ≤ 16 (46,376 sets at k = 16).
- **A3.** The positions and signs are as stated. The p-ordered sequence a, a−1, a+2, a+1, a+4, a+3 has signs −+−+−+. Removing two of six alternating entries leaves an alternating 4-sequence iff they are cyclically adjacent: same-sign pairs leave three of one sign, and the pairs (0,3), (1,4), (2,5) fail. That gives the six pairs listed. The resulting 6-edge graph is one hexagon, so it is the link (batch 5: the link is one cycle). I recomputed all four ι by hand and they agree: −, +, −, + on (a+1, a+4), (a, a+4), (a, a+3), (a, a+2). These are four consecutive facets, so they are cyclically ordered.
- **A4.** Order a, a−1, a+1, b−1, b+1, b with signs −++−−+ (this uses 2s+1 < 2t−2 ⇔ t ≥ s+2). Of the nine (+, −) removals, exactly {a−1, b−1}, {a−1, b+1}, {a+1, b−1}, {a+1, b+1} leave an alternating sequence. Removing b leaves two adjacent +. The complements and the cycle order are as stated, and ι = −, +, −, + (recomputed).
- **Groups.** C(s,t) for t ≥ s+2 gives (k−1)(k−2)/2 groups. G(s) = C(s, s+1) ∖ {(2s, 2s+2)} ∪ {S(s)} gives k − 1 groups. With the leftover S(k) and the k − 1 non-crossing pairs, this is exactly the parity tiling, a partition of all k(2k−1) pairs (§4.7). Each H-facet is in one group. Each group is a cyclically ordered 4-term relation of an F5 face with alternating ι, so it contributes ±a_q ≤ 2. Total 2·k(k−1)/2 + 1 = k² − k + 1.
- **Own check** (`item1_thmA.py 20 10 7`): k = 2…20, 0 failures, covering (O), A1, A2, the full cycles of A3/A4 against the stated order (up to rotation and reflection), ι, the partition, cyclic order, alternation and the counts. The iota from the determinant equals the coherent orientation of the full Gale complex (σι = +1 on every H-facet), and the path-built cycles equal the complex's links for every 6-set (k ≤ 7). Negative controls (`negcontrol_item1.py`): swapping two labels, flipping a vector, or moving a point off the circle gives 31–290 failures each.
- **Verdict:** "F5(Z_k) ≤ k² − k + 1 for every k" is **PROVED**.

### 4.2 Item 2 — F\* counterexample
Z1's case analysis is correct line by line (positions p(2m) = 2m+1, p(2m+1) = 2m; the only failure is r = m + 1 with i even). Z2 is trivial. My exact check of each `Zprimal_N*.json` covered: genericity; facets = my own Gale complex of the integer Z_k; F\* cycles built from the path = links in the complex; |η| ≤ 1; every cyclically ordered 4-subset of every F\* cycle has |a_q| ≤ 2 (92–212 relations, max exactly 2); and objective Σι η > k². All seven pass. My LP values for F\* on Z_k are 7, 13, 23, 37, 55, 77, 103, 133 for k = 3…10, i.e. 2k² − 8k + 13. P361's side claim also holds: the Gale complex of Z_k is ∂C(N, N−4) with label order (1, 0, 3, 2, …), exactly, for k = 2…8. **F\* is refuted.**

### 4.3 Item 3 — Lemma G
The intersection counts are correct: equal parity gives 3/1/0 for |x−y| = 0/2/≥4, and opposite parity gives 2/0 for |x−y| = 1/≥3. In the case analysis, a = a′ forces |b − b′| = 2 and the intersection is Y. Two cross terms of 2 are impossible (a′ ≥ b − 1 ≥ a + 2 > b′). Equality 4 forces consecutive windows, meeting in H(a, a+2). The uniqueness step needs E3. Brute force (`item3_7_grid_tiling.py`, all pairs of parity faces, N = 8…20) found 0 failures. The shared 4-sets are exactly the X's, Y's and singletons, each in exactly two parity faces. Positions: X is t0t1 on the lower face and t1t2 on the upper face (on a window, t1t2). Y is t3t4 on the lower face (on a window, t3t4) and t4t5 on the upper face. A singleton is t0t1 of the lower window and t4t5 of the upper window. The LP-duality decomposition in "Consequence" is standard Lagrangian decomposition. The only shared H-facets are the singletons; X and Y are non-H. So the statement is correct.

### 4.4 Item 4 — V = 9 parity certificates
`item4_5_certs.py` recomputes everything from the facet list: pseudomanifold, orientation, U, and for each relation that its face is a **parity** face (the shipped checkers test only "window or end block"), that the link is a single cycle, the cyclic order, and the exact residual and cost. Result: 241/241 accepted, 241 distinct complexes. The complex set equals both `cert_V9_Fstar.json` and P358's `certificates_V9_U10.json`. Costs are 6: 186, 7: 31, 8: 24. Faces are T(1,4) with 166 relations, T(3,6) with 177 and T(1,6) with 167; T(2,5) is never used. All 510 weights are 1, ε = +1, and all 241 are clean packings (non-H residual 0). My own parity LP equals the exact cost on all 241, so the certificates are LP-optimal and the V = 9 parity maximum is exactly 8.
Negative controls: swapping two facets, lowering the cost, dropping a relation or halving a weight is rejected 241/241. Flipping s is accepted 23/241, exactly the one-relation certificates, where it equals flipping ε. Replacing a facet is accepted 1/241, a genuinely valid alternative relation (certificate 230). Under parity rules, the P360 F\* file loses 4 certificates (those using T(2,5)) and the P358 file loses 331. The oracles (batch-6 `check_certs.py` and `p360/check_cert.py`) agree.
**What is proved at V = 9 about P:** see (P4).

### 4.5 Item 5 — V = 11 parity certificates
165/165 accepted, 165 distinct complexes, U ∈ {17: 38, 18: 116, 19: 1, 20: 10}. Costs are 14 (126) and 15 (39). There are 311 relations, all of weight 1, on all six parity faces of N = 10: T(1,4) 33, T(3,6) 64, T(5,8) 82, T(1,6) 81, T(1,8) 17, T(3,8) 34. My parity LP equals the cost on all 165. The stored floats, read as exact binary rationals, are generic and reproduce the stored facet list exactly on 165/165, with ι_det = ±σ on each. Evidence for P at V = 11 on these states, not a proof.

### 4.6 Item 6 — L1, L3, L4 (and L2, L5)
- **L1:** each step is correct. Positively spanning ⇔ crossing. One crossing 4-subset makes g_T totally cyclic, so B_T is acyclic. Gale duality: {u, v} is a face of conv B_T ⇔ 0 ∈ relint conv g_{T∖{u,v}}. Genericity of g gives general position of B_T. Tested exactly: kernel of g_Tᵀ in Fractions, with {u, v} a hull edge iff the other rows of B_T lie strictly on one side of span(B_u, B_v).
- **L2:** for consecutive facets F = E ∪ {t_u, t_v} and G = E ∪ {t_v, t_w}, the positions are p_F = #(E below t_u) + [t_v < t_u] and p_G likewise. The ridge rule σ_G = −σ_F(−1)^{p_F+p_G} then gives σ_G/σ_F = −(−1)^{e(u,w) + [v between u and w]}. Also e(u,v) + e(v,w) ≡ e(u,w) (mod 2) and dir(u→v)·dir(v→w) = −(−1)^{[v between]}. So σ·dir·(−1)^e is the same on consecutive edges, which is L2. The proof is correct.
- **L3:** for a block, e = b − a − 3 on every cross edge, and dir alternates along the cross edges of a closed polygon. For a window, e = 0 and τ = δ·(+1 if traversed even→odd), which alternates. The H-edge identifications are correct.
- **L4:** the four H-edges form the closed 4-cycle t2 t5 t0 t3, which must be the whole hull boundary. Alternation follows from L3 (ι = ±σ).
- **Numerics:** 2,817 random generic integer paths, N = 8…14, of three kinds: box, near-circle with random order, and perturbed Z_k. That gave 32,325 block faces with every gap ≥ 4, 10,687 windows, 6,918 L4 instances and 1,101 L5 instances, with 0 failures for L1 (complex = path = hull), L2, L3, L4 and the first part of L5. The last sentence of L5 fails everywhere (E2).

### 4.7 Item 7 — P363
Partition: for j ≥ i + 2 put s = ⌈i/2⌉ and t = ⌊j/2⌋. Then t > s gives the tile C(s,t), and t = s forces (i, j) = (2s−1, 2s+1). Nominal values sum to 2·k(k−1)/2 + k = k². Tile C(s,t) lies in T(2s−1, 2t), with gap 2(t−s) + 1 ∈ {3, 5, 7, …}. Each singleton lies only in windows. Own check k = 2…12. Odd tails: my own Gale-evenness construction for N = 8…16 gives every tile nominal and U = k² for every odd t. Even tails, not claimed: U = k² − k + 1 with k − 1 tiles at 1. This does not conflict with batch-6 E1, which concerned P358's averaged cells, not the parity tiling.

### 4.8 Item 8 — P362
My F5 and F\* LPs agree with `f5lib.phi` on Z_3…Z_8 and on 300 random paths (43 of them with U > k²): 0 mismatches. The parity LP is ≥ F5 in every case, and F5 ≤ k² in every case. The formula certificate for k = 3…20 is exactly the Theorem A certificate, checked by `item1_thmA.py`.

### 4.9 Item 9 — evidence claims and the §3.6 warning
- **Evidence only:** 1e, 2c, 4d, the Z_k tables, the walk statistics, the unit catalogue and the local-type tables.
- **Spot checks:**
  - The P364 walk files reproduce the record's totals (par 175,944; cleanpar 75,006) and every per-V maximum in table 3.3. k² is reached only at U = k². All 3,968 stored near-tight states were recomputed with my parity LP: in par mode it equals the stored value, in cleanpar mode it is ≤ the stored clean cost, and all are ≤ k²; 0 mismatches.
  - The P362 walk files give 33,092 + 23,105 + 8,313 + 3,134 = 67,644 configurations, and the F\* control has 12,345 configurations with 329 violations (max 38). All 12 stored best configurations are equal under my LP.
  - Oracle reruns of `validate.py` (identical output), `zk_table.py 16` (lines match), `check_partA.py 16`, `check_z.py`, `check_zk_formula.py 3 20` and `tiling_tails.py` (identical log) all reproduce.
- **§3.6, is the example genuine?** Yes. Random 6-vector block configurations with exactly three crossing tile pairs and no within-triangle edge on the cycle exist: 19 of 600 in my sampler. Each has local LP excess +1. L1 says a face cycle depends only on its six vectors, so such a configuration can be placed at any block of any path. I placed one at the interior parity block T(5,10) of a random N = 14 path, and none of its six facets lies on another parity face's cycle.
- **What it implies.** In the decomposition Φ_P = min_λ Σ_f max_{L_f}[…], such a face contributes 3 no matter what the prices are. A proof of P therefore cannot work by passing charge through shared facets alone. It needs a geometric statement: an over-full free tile forces deficit tiles elsewhere. By E1, this is not a rare corner case. **It is the typical situation on the boundary row s = 1 and column t = k**, where it occurs in most near-tight states. On the walk states it never occurred in the interior.

---

## 5. Reproduction
From the unpacked `referee-batch8-2026-12-11.zip`, in any folder: `sh run_all.sh` (python3 + numpy + scipy, about 4 minutes). It writes all logs to `logs/`. Copies of the authors' input files are in `data/`, and the authors' `f5lib.py` (the comparison target in item 8) is in `oracle/`. I tested the zip by unpacking it into a fresh folder whose name contains a space and running `run_all.sh` there; the logs matched.

## 6. Suggested next step
Write a **boundary lemma** before any interior discharging. Classify the three-crossing parity blocks on row s = 1 and column t = k whose only within-triangle edge is the unpaired X− or Y+. For each class, show that it forces a deficit tile (≤ 1 crossing) in the same row or column. The 6,051 grid-free faces found by `item9b_freefaces.py` are a ready test set: for each one, list the deficit tiles of its state. In parallel, fix E1–E3 and E5–E7 in the records, and re-derive the half-unit chaining rule with the corrected L5 parity (E2).
