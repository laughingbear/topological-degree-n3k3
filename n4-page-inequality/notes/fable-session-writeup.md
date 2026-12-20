# Fable interactive session on (L**), 2026-12-19/20: what was established

Self-contained record of the interactive session that started from `claude/topdeg-Fable-interactive-brief-2026-12-20.md`. Notation is that of §0 of the brief unless redefined here. All data quoted are Bear's exact-integer runs unless marked "Fable run".

**Status legend**
- **PROVED (reviewed)**: proved in the session and confirmed by one of the two cold reviews (stages 1–4, stages 5–9).
- **PROVED (unreviewed)**: proved in the session, not yet cold-reviewed. Where Bear's code confirmed it numerically, that is noted; a numerical check is not a review.
- **FALSE**: refuted, with the counterexample or data that killed it.
- **OPEN**: neither proved nor refuted; evidence is given.

**Bottom line.** (L**) is not proved. V0 (the windowless all-curves inequality) is not proved. No proof strategy for either survived. One correction to something I asserted in the session: the "¾ corollary" was claimed with a wrong oscillation bound; §7 gives the corrected statement with a full proof, and the figure 37/272 is withdrawn.

---

## 1. Setup introduced in the session

**Membrane picture.** Orient S_k by D_k(·) = det(v_k, q_k, v_{k+1}, ·). A 2-chain Σ_k c_k[S_k] with boundary a(H) = −H, where c_k is an integer step function on S_k, gives lk(γ, −H) = Σ_k Σ_{p ∈ γ∩S_k} ι_p c_k(p) for every closed γ in general position. The sign is fixed so that γ = pushoff of H gives x(H).

**Sub-faces.** Cut S_k by the circles S_k ∩ S_l (l ≠ k) and by the arc −h_k only. c_k is constant on each sub-face and jumps by +1 across −h_k from the S_k⁺ side to the S_k⁻ side.

**Band systems** (W_k := −Δ_k(q_k)):
- **L1 band:** c_k ∈ {0,1} on sub-faces inside W_k, {−1,0} on sub-faces outside, 0 on sub-faces straddling an apex side of W_k.
- **V0 band:** c_k ∈ {−1,0} on every sub-face.
- **V1, V2, V3:** L1 with {−1,0,1} allowed on sub-faces touching −v_k or −v_{k+1} (V1), also −q_k (V2), or on all straddling sub-faces (V3).
- **Page band:** {−1,0} on S_k⁺, 0 on S_k⁻.

**Corner-cutting pushoff.** v′_k = v_k + η(v_{k−1} + v_{k+1}), η > 0 small; H′ is the geodesic polygon through the v′_k.

**Signs.** a_k := sgn D_k(v_{k−1}), b_k := sgn D_k(v_{k+2}). τ⁻ := #{k : a_k = +, b_k = −}, τ⁺ := #{k : a_k = −, b_k = +}.

**Rays and coherence.** At −v_k inside S_k, Z₊ is the ray of G_k = S_{k−1} ∩ S_k on the S_k⁺ side of C_k, Z₋ the other. Vertex k is coherent if Z₊ for S_k and Z₊ for S_{k−1} are the same ray. m := number of incoherent vertices.

**Dual points.** g_k := the point of S_{k−1} ∩ S_k ∩ S_{k+1} in the page S_k⁺. Θ_k := triangle (−v_k, −v_{k+1}, g_k) ⊂ S_k⁺. Θ*_k := triangle (v_k, v_{k+1}, g_k).

---

## 2. Proved and reviewed

**2.1 Pushoff lemma. PROVED (reviewed; cost 30 = Σφ + τ⁻ confirmed on Appendix B).**
Along h′_{k−1}, h′_k, h′_{k+1} the signs of D_k at the four vertices are (a_k, a_k, b_k, b_k), because D_k(v′_k) = η D_k(v_{k−1}) and D_k(v′_{k+1}) = η D_k(v_{k+2}). So H′ crosses S_k near h_k exactly once if a_k ≠ b_k and not at all otherwise, with ι = −1 exactly when (a_k, b_k) = (+, −). The crossing lies next to h_k, hence outside W_k. Non-adjacent crossings are those of H, with the same ι and the same position relative to W_k. lk(H′, −H) = x.

**2.2 F1. PROVED (reviewed).**
For any V0 chain, with R_k := {c_k = −1} (the normalisation is forced: R_k is adjacent to −h_k on the S_k⁺ side),

  x ≤ Σ_k N⁻(S_k ∖ W_k) + τ⁻ + Ω,  Ω := Σ_k #{ι = −1 crossings of H′ with S_k in R_k ∩ W_k}.

Proof: x = Σ_k [N⁻_{H′}(R_k) − N⁺_{H′}(R_k)] ≤ Σ_k N⁻_{H′}(R_k); split the negative crossings into own-edge (at most τ⁻), outside W_k, and inside W_k. In particular x ≤ Σφ_k + τ⁻ + Ω. Needs only V0-feasibility of the instance, which Bellman–Ford certifies.

**2.3 (R) ⇒ (P) ⇒ (L**). PROVED (reviewed; one way only).**
(R): every (H, q) has a V0 chain with Ω ≤ cn. (P): x ≤ Σ_k P_k + cn for every choice of pages. Letting q_k tend to a point of −h_k turns F1 into x ≤ ΣP_k + τ⁻ + Ω, so (R) ⇒ (P). And P_k ≤ φ_k, so (P) ⇒ (L**).

**2.4 Corner calculus at −v_k. PROVED (reviewed, local).**
Inside S_k three rays leave −v_k: the base and the two rays of G_k. In the L1 band each fold ray has exactly one admissible facet type: Z₊ gives an outer facet with a small corner; Z₋ gives an outer facet with a reflex corner if G_k does not enter W_k at −v_k, and an inner facet (c = +1 inside W_k) with a small corner if it does. Compatibility between S_{k−1} and S_k along the fold ray is automatic for either ray. No fold can lie on an apex side of W_k.

**2.5 Dual-polygon identities. PROVED (reviewed as chain identities; exact on all 166 tested systems once the arcs are chosen as below).**
- σ_k(−g_k) = N⁻(Θ_k) − N⁺(Θ_k) ≤ P_k ≤ φ_k(q_k), termwise.
- a(H) = Σ_k ∂Θ_k + W_g⁻ and H = Σ_k ∂Θ*_k + W_g⁺, where W_g^∓ has its edge on G_k from g_{k−1} to g_k. At a coherent vertex both are the short arc. At an incoherent vertex W_g⁻ passes through −v_k and W_g⁺ through +v_k.
- x = Σ_k σ_k(−g_k) + lk(H′, W_g⁻). SL − B = lk(H′, W_g⁺), with SL := lk(H′, H) and B := Σ_k I(H′, Θ*_k).
- With one incoherent vertex 0: lk(H′, W_g⁻) − lk(H′, W_g⁺) = lk(H′, G_0). (Confirmed 84/84 after the review; the statement for general m is unreviewed.)
- Hinge identity: 2 lk(H′, W_g) = Σ_k I(H′, t_k) + lk(H′, W_skip), t_k = (g_{k−1}, g_k, g_{k+1}).

**2.6 Chain behind 7/52. PROVED (reviewed), conditional on V0.**
V0 ⇒ x(H) ≤ Σψ_k + τ⁻ ⇒ D_H ≤ −Σσ_k + O(n) ≤ Σψ_k + O(n) (using −σ_k ≤ ψ_k, which is φ_k ≥ 0) ⇒ x₂ ≤ 2b + O(V) ⇒ x ≤ V²/4 + b/2 + O(V) ⇒ κ ≤ 7/52 by the formula κ = (1/4 + c/(32c+10))/2. The review notes this is A46's line without its quadratic term and cannot reach 1/8.

---

## 3. Proved, not yet reviewed

**3.1 Duality for band systems.** For a fixed band system, an integer chain in the band with boundary a(H) exists iff every closed cell-path γ satisfies lk(γ, −H) ≤ cost(γ), where a crossing costs the largest value of ι·c allowed there. Proof: H₁(∪S_k) = 0 gives one chain; all others differ by δF for a potential F on the 3-cells; the band is a system of difference constraints, feasible iff there is no negative cycle. (Bear's Bellman–Ford implements this; unit tests passed. I do not know whether the stage 1–4 review examined the proof.)

**3.2 Flip lemma.** Feasibility of a band system is unchanged when four spheres pass through a common point p, if no −h_j and no window side is near p. Proof: near p the chain is δF on the 15 local cells; the new cell τ′ needs F(τ′) ∈ {y_a − 1, y_a} for the four spheres a, with y_a := F(O_a) − α_a; the path O_a → (cell positive for a and b) → O_b through two persisting facets gives |y_a − y_b| ≤ 1; integers with pairwise differences ≤ 1 have range ≤ 1; take F(τ′) = min y_a.

**3.3 Obstruction to a homotopy proof.** When a triple point S_a ∩ S_b ∩ S_k crosses h_k, the local system breaks exactly when the chains on S_a and S_b each take both band values on the far side; repair requires changing F on a whole cell. So invariance under deformation is not local.

**3.4 Tree certificates are sufficient for V0.** Data: a triangulation of the index n-gon; a point of S_a ∩ S_b ∩ S_c for each triangle; an arc of S_a ∩ S_b for each diagonal; an arc of G_k from −v_k for each side. The fan curve ∂_k ⊂ S_k is −h_k followed by the arcs of the fan at k. Σ_k ∂_k = a(H). If every ∂_k is a simple closed curve, the winding functions form a V0 chain.

**3.5 Coherence is a sign condition.** Vertex k is coherent iff b_{k−1} = a_k. (Tangent-space determinant computation; confirmed 3,242/3,242 against the ray definition.) Hence in a fully coherent system τ⁻ = τ⁺ = half the number of sign changes of (a_k). Flipping the page of S_k negates (a_k, b_k), swaps P_k with the other page's count, and toggles coherence at vertices k and k+1.

**3.6 Lune construction.** Choose for each k a half of G_k from v_k to −v_k. The curve h_k, half of G_{k+1}, −h_k reversed, half of G_k is simple iff the two halves contain different points of ±g_k. This fixes each half from the previous one, leaving one parity condition. When it holds, H − a(H) = Σ_k ∂R_k with two-valued R_k, so lk(γ, H) − lk(γ, −H) ≤ ½ Σ_k #(γ ∩ S_k) for all closed γ. When it fails, exactly one region is a bowtie and the defect can be put at any index. (Parity held on 94/200 random instances; the inequality had no violation in 886 instances, with or without parity.) For γ = −H′ this only bounds x − SL, and SL = x on records, so it does not bound x.

**3.7 Lower bound for the window cost.** Ω_min ≥ x − Σ_k N⁻(S_k ∖ W_k) − τ⁻ (immediate from F1). Not tight: on the n = 18, x = 24 polygon at the page limit the bound is 5 and the true value is 11.

**3.8 Refined Lemma Q.** See §7.

---

## 4. False, with what killed it

| Statement | Killed by |
|---|---|
| **L1:** lk(γ, −H) ≤ cost(γ) in the L1 band for all closed γ | Bellman–Ford infeasible on ≥ 23 instances n = 6–12; explicit γ with lk = 1, cost 0 (e.g. n = 7, crossing S_5, S_6 twice each). Mechanism: loop round G_k at −v_k through both windows. Feasible on the six large instances first tested, which is why it looked true. |
| **Exact page band** | Infeasible on the n = 18, x = 24 polygon (x − Σ min_θ P = 23 > n). |
| **(R₀):** Ω_min = 0 always | n = 18, x = 24 polygon with q_k → −h_k on the minimising pages: Ω_min = 11. Predicted from 3.7; held on the first 59 instances only because none had large windows with many negatives. |
| **Ω_page ≤ m** | Fully coherent page systems (m = 0) of the n = 18, x = 24 polygons have Ω_page = 2 and 3. |
| **A ≤ τ⁻ in fully coherent systems** | With random spheres, 55/142 fully coherent systems have A > τ⁻ + 1 (rec25: A − τ⁻ = 72). The earlier "exact" result was an artifact of using only min-P spheres. |
| **(P₂):** x ≤ ΣP_k + τ⁻ + m | An 18-gon with x = 8, ΣP = 5, τ⁻ = 1, m = 1; sign word `-- -- -+ -+ ++ ++ ++ ++ ++ ++ ++ ++ +- -- -- -- -- --` (incoherent vertex 3, positive transits at 2 and 3). Violated by 1. |
| x ≤ ΣP_k + m (no transit term) | Violated by 6 on both n = 18, x = 24 polygons. |
| x ≤ ΣP_k + ½·(sign changes of the word) | 24 > 1 + 18 on the n = 18 polygon. |
| A⁻ ≤ number of sign changes | A⁻ = 7 against 4 on the (P₂) counterexample; rec25 above. |
| **(G):** lk(H′, W_g) ≤ cn | Spheres near the vertex spheres give W_g ≈ −H and lk ≈ x (my own argument, stage 1); also rec25 above. |
| Convex tree certificates always exist | 0/240 instances. |
| Certificate count has a parity invariant | Odd in 14, 12, 16, 15, 14 of 30 at n = 4…8. |
| A local greedy rule for ear removal always completes | G0–G3 complete on 29–48% of runs; a = 0 moves are unsafe in 255/11,006 cases. |
| n = 4: certificate with diagonal {0,2} exists iff no edge crosses its opposite sphere | Certificates exist in all 16 crossing patterns; my statement held for one sign choice only. |
| Extreme (shortest-path) V0 solutions are discs | Only rec7; otherwise up to 5 components per region. |
| **Pure ¾ corollary** (|lk(γ, H)| ≤ ¾ Σ_k #(γ ∩ S_k)) **as I argued it** | My error: I asserted that the winding function on the base sphere has oscillation ≤ n/2. Lemma Q's arcs g_j can be longer than π, and the reviewed bound is n. Corrected statement in §7. The figure 37/272 is withdrawn. |

---

## 5. Open, with evidence

- **V0:** |lk(γ, H)| ≤ ½ Σ_k #(γ ∩ S_k) for every closed γ and every choice of spheres S_k ⊃ h_k. Feasible on all instances tested (234 mass-set instances n = 6–12, violators n = 14, 18, 24, records to n = 21, later sets). Tree certificates exist on 118/118 and 240/240 instances n = 5–9; short-arc certificates on 240/240.
- **(P):** x ≤ Σ_k P_k + cn for every page system. Not refuted. Needs c > 1 (23 at n = 18).
- **Coherent-page inequality:** x ≤ ΣP_k + τ⁻ + 1 on page systems with m ≤ 1. Worst gap −2 over 802 systems. Holds only through the slack s = Σ_k(P_k − σ_k(−g_k)).
- **All-sign-changes variant:** x ≤ ΣP_k + τ⁻ + τ⁺ + m. Fitted to one counterexample; climbs running.
- **Growth of Ω_page with n.** Known: 12 at n = 14, 11 at n = 18, 3 on the (P₂) counterexample. Decides whether F1 can give (P).
- **T ≤ τ⁻/2** on violators (max ratio 0.47). Observation only.
- **V2 with ρ = O(n).** V2 feasible on everything tested; ρ_V2 ≤ about 1.06 n. No theoretical bound on ρ.

---

## 6. What the session says about strategy

1. Every certificate of the step-function type (pentagons, (P) of §3b of the brief, tree certificates, V0 chains) is a potential on the cells of the sphere arrangement, and Bellman–Ford decides its existence exactly per instance (3.1).
2. The exact windowed version fails for a local reason at window corners, so any membrane proof of (L**) must carry O(n) slack. F1 is the form that slack takes.
3. The triangles are not the real object: (R) is as strong as the apex-free (P).
4. A V0 certificate is a roof in the straight-skeleton sense (one facet per prescribed plane through an edge). Weighted straight skeletons with mixed-sign weights are known to have cycles and crossings (Biedl, Held, Huber, Kaaser, Palfrader, Comput. Geom. 48 (2015) 120–133, doi:10.1016/j.comgeo.2014.08.006), which matches the failure of greedy ear removal. No existence proof was found.
5. The dual polygon does not separate a "page part" from a "sign part": both Σσ_k(−g_k) and lk(H′, W_g) are of order x and only their sum is controlled.

---

## 7. Refined Lemma Q (PROVED, unreviewed), full proof

This replaces the "¾ corollary". Notation in this section follows round 10 (P584): C_j = S_{j−1} ∩ S_j, G_j = S_j ∩ S_0.

**Statement.** Let H be a geodesic n-gon, S_j ⊃ h_j great spheres, S_0 a further great sphere, K a closed polygon disjoint from H, all in general position. Let c_j(K) and c_0(K) be the numbers of edges of K crossing S_j and S_0, and β_0(H) the number of edges of H crossing S_0. Then

  **|lk(H, K)| ≤ ½ Σ_j c_j(K) + ¼ (n + β_0(H)) · c_0(K).**

Since β_0(H) ≤ n, this is never worse than Lemma Q, and it halves the S_0 term when few edges of H cross S_0.

**Proof.** Use the reviewed construction of Lemma Q: arcs γ_j ⊂ C_j from v_j to a point y′_j ∈ S_0, arcs g_j ⊂ G_j from y′_j to y′_{j+1} avoiding the point h_j ∩ S_0 if there is one, embedded discs Q_j ⊂ S_j with ∂Q_j = h_j + γ_{j+1} − g_j − γ_j, and Y := Σ_j g_j = ∂Y_0 with Y_0 ⊂ S_0 weighted by the winding function w of Y. Then lk(H, K) = Σ_j Q_j·K + Y_0·K, and |Q_j·K| ≤ ½ c_j(K) as in Lemma Q.

*Step 1 (choice of g_j).* If h_j does not meet S_0, both arcs of G_j from y′_j to y′_{j+1} avoid h_j, and step 4 of Lemma Q's proof (simplicity of ∂Q_j) uses nothing else about g_j. Choose the shorter arc; it is shorter than π because y′_j and y′_{j+1} are not antipodal in general position. If h_j meets S_0, keep the forced arc. So at most β_0(H) of the arcs g_j are longer than π.

*Step 2 (oscillation of w).* Let y, y′ ∈ S_0 ∖ Y and let Λ be a great circle of S_0 through them in general position, split into arcs α and β from y to y′. Since Y is a closed curve on the 2-sphere, Y·Λ = 0, so w(y′) − w(y) = ±Y·α = ∓Y·β. Hence
  |w(y′) − w(y)| ≤ min(#(Y ∩ α), #(Y ∩ β)) ≤ ½ #(Y ∩ Λ).
An arc of a great circle shorter than π meets Λ in at most one point, and any arc in at most two. By Step 1, #(Y ∩ Λ) ≤ n + β_0(H). So the oscillation of w is at most ω := ½ (n + β_0(H)).

*Step 3 (the S_0 term).* Y_0·K = Σ_{p ∈ K ∩ S_0} ι_p w(p). K is closed and transversal to S_0, so exactly c_0/2 crossings have each sign. Let a be the minimum of w over these points. Then Σ ι_p w(p) = Σ ι_p (w(p) − a) ≤ ω · c_0/2, and the same bound holds for the negative. So |Y_0·K| ≤ ¼ (n + β_0(H)) c_0(K). ∎

**Consequence for x(H).** Take K a small perturbation of H^a and S_0 a small perturbation of S_m. Then c_0(K) ≤ β_m + 3 and β_0(H) ≤ β_m + 3, so

  |x(H)| ≤ ½ Σ_j β_j + ¼ (n + β_min) β_min + O(n) ≤ ¾ Σ_j β_j + ¼ β_min² + O(n).

Compared with Corollary Q′ (½ Σβ_j + (n/2) β_min), the gain is the factor between ¼(n + β_min) and n/2.

**Consequence for general K.** With S_0 a small perturbation of S_m, c_0(K) = c_m(K), and averaging over m gives

  |lk(H, K)| ≤ ¾ Σ_m c_m(K) + (1/4n) Σ_m β_m(H) c_m(K) + O(1)·max_m c_m(K).

This is between ¾ and 1 times Σ c_m(K). The pure ¾ form would need β_m(H) = o(n), which is not available.

**Effect on κ (not computed).** The quadratic term ¼ β_min² has to go through the LP. My rough estimate is x ≤ V²/4 + ¾ b + 2b²/V² + O(V), which is worse than A46's line V²/4 + b/2 + 3b²/V² in the relevant range of b. I expect no gain, but this is an estimate, not a result.

---

## 8. Suggested next path

1. **Cold-review §7 and §3** in one batch (the refined Lemma Q, the flip lemma, tree-certificate sufficiency, the coherence criterion, the lune construction). Nothing currently depends on them except the conditional 7/52, which depends on V0, not on these.
2. **Let the running climbs decide the direction:** growth of the (P₂) violation and of Ω_page at n = 24 and 30, and the all-sign-changes variant.
3. **If Ω_page stays O(n):** the target is V0 plus a bound on Ω_page. V0 has 7/52 as a prize by itself, so a literature check on roofs with prescribed facet planes (mixed-sign weights, space polygons) is worth running first.
4. **If Ω_page grows faster than n:** the membrane route to (L**) is closed, and the remaining value of this session is the tooling (Bellman–Ford certificates, F1) and the conditional 7/52.
