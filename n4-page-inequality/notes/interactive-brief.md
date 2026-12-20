# Interactive brief for Fable: a complete hand proof of κ = 1/8 for the topological degree of cyclic 4-polytopes (2026-12-20)

This is an **interactive session**. We (Bear, with a Claude assistant that can run exact integer code on our side) will read your answers, test every lemma you state on real polygons, and report back counterexamples or confirmations. Please work in stages (see §6), so that we can check each stage before you build on it.

## A. The problem, in one page

**Question (Bihan, n = 4 case of his topological-degree problem for cyclic polytopes C(V, 4)).** The conjectured maximal degree is D(V) = C(m, 2) with m = ⌊(V−1)/2⌋, i.e. D(V) ~ V²/8: the constant is conjectured to be **κ = 1/8**, attained by known "torus" records. Exact maxima are known for V ≤ 21.

**Translation (our Paper 1, published).** For a closed geodesic V-gon Γ on S³ (generic: all 4×4 minors of vertex quadruples nonzero), the degree equals ½·lk(Γ, −Γ), where −Γ is the antipodal image. So the goal is

> **x(Γ) := lk(Γ, −Γ) ≤ V²/4 + O(V) for every generic closed geodesic V-gon Γ on S³.**

Records (torus V-gons, V odd) reach x = (V−1)(V−3)/4, so this is sharp. Best proved so far: κ ≤ 23/168 (published Addendum 45); κ ≤ (497 − 5√265)/3072 ≈ 0.1353 is proved and reviewed but not yet published.

**What remains.** Everything reduces (reviewed, and the final chain machine-checked in Lean, §B) to one statement about a **single** closed n-gon H with n free "apex" points: **(L\*\*)** in §1 below. A complete hand proof of (L\*\*) finishes κ = 1/8. A direct proof of x(Γ) ≤ V²/4 + O(V) by a different route is equally welcome.

## B. What is established, and how (you may take all of this as given)

Notation for Γ: vertices p_1, …, p_V (indices mod V); **vertex plane** P_j = the great sphere through p_{j−1}, p_j, p_{j+1}; skip edge f_j = [p_{j−1}, p_{j+1}]; for V = 2n even, the **halves** Γ_ev, Γ_od are the n-gons through the even / odd vertices; A_j / B_j = number of edges e_i (i ∉ {j−2,…,j+1}) crossing / not crossing P_j; b = ½Σ_j B_j; a = ½Σ_j #(Γ₁ ∩ P_j) for a small generic perturbation Γ₁; a + b ≤ V²/2.

1. **Skip inequality** (published Prop 45.1, reviewed): 2x(Γ) ≤ a + x₂, where x₂ := lk(Γ, −Γ_ev) + lk(Γ, −Γ_od).
2. **Half split and budget** (published Lemmas 45.2–45.3; Lean-checked): for each half H, with tips = the n planes P_j whose skip edge lies in H, x₂ = Σ_halves [½Σ_tips β + D_H], where β counts crossings of the half with the tip plane, and Σ_halves ½Σ_tips β ≤ b + O(V).
3. **Hence:** if D_H ≤ C·V for both halves, then x₂ ≤ b + O(V), so 2x ≤ a + b + O(V) ≤ V²/2 + O(V), i.e. **κ = 1/8**. Odd V follows from V + 1 (reviewed).
4. **Machine check.** A Lean 4 / Mathlib formalisation (≈650 lines) checks items 2–3 and the final asymptotic step: from "D_ev, D_od ≤ C·V" it derives lk(Γ, −Γ) ≤ V²/4 + C·V and κ ≤ 1/8. The only step taken on trust is item 1 (published; Mathlib has no linking-number theory). Lemma 45.3, the alternation lemma (a closed polygon crosses a sphere equally often in each direction) and the budget Σβ ≤ 2b are proved in Lean.
5. **Per-half reduction to (L\*\*)** (our round 14, cold-reviewed; Appendix A): with the apexes of one half being the vertices of the other half, D_H = x(H) − Σ_k φ_k(q_k) − (a term in [0, 3n]), and the apexes can be treated as free points. So **(L\*\*) for every n-gon H ⇒ D_H ≤ c\*·n ⇒ κ = 1/8.**
   (Convention note: D_H uses a small generic perturbation K of −H in the crossing count; counting H's own strict crossings instead adds ½Σ_k adj_k with adj_k ∈ [0, 3], at most 0.75·V. Irrelevant for an O(V) bound.)

So **the entire open problem is (L\*\*)**, stated and equipped below.

## 0. Notation for the single-polygon problem (all symbols used later are defined here)

- H = (v_0, …, v_{n−1}), indices mod n, all 4×4 minors of vertex quadruples nonzero. Edges h_k = [v_k, v_{k+1}] (short arcs). −X is the antipodal image.
- **C_k** = the great circle containing h_k.
- **Apex** q_k: any generic point of S³, one per edge. **Tip sphere** S_k = span(h_k, q_k) ∩ S³. **Tip triangle** Δ_k = Δ_k(q_k) ⊂ S_k = spherical triangle with vertices v_k, v_{k+1}, q_k, **oriented so that ∂Δ_k = h_k + [v_{k+1}, q_k] + [q_k, v_k]**. C_k splits S_k into two open half-spheres ("pages"): **S_k⁺** contains q_k, **S_k⁻** is the other. Note −Δ_k ⊂ S_k⁻.
- **Signs.** ε_kl := sgn det(v_k, v_{k+1}, v_l, v_{l+1}) for l ∉ {k−1, k, k+1} (symmetric in k, l).
- **Crossings.** Only edges h_l with l ∉ {k−1, k, k+1} that cross S_k *strictly* are counted. With D_k(·) := det(v_k, q_k, v_{k+1}, ·): h_l crosses S_k iff D_k(v_l)·D_k(v_{l+1}) < 0; crossing point c = |D_k(v_{l+1})|·v_l + |D_k(v_l)|·v_{l+1}; write c = α v_k + β v_{k+1} + t q_k. Then c ∈ S_k⁺ iff t > 0, and c ∈ −Δ_k iff α, β, t < 0. A crossing with ε_kl = +1 is a "**+ point**", with ε_kl = −1 a "**− point**".
- Per-tip counts:
  - σ_k(q) := Σ_l ε_kl·[h_l crosses −Δ_k(q)] (signed count inside the antipodal triangle);
  - ψ_k(q) := #(+ points in S_k⁺) + #(− points in S_k⁻) ≥ 0 (depends only on the page pair, not on where q sits in its page);
  - φ_k(q) := σ_k(q) + ψ_k(q).
  (Round 14 wrote φ_k = P_k + R_k with P_k = #(+ in S⁺), R_k = #(+ in −Δ) + #(− in S⁻∖−Δ); this is the same number.)
- **Linking-number convention.** For disjoint closed polygons A = (a_i), B = (b_j) and a generic point p: lk(A, B) = Σ over pairs (i, j) such that edge [b_j, b_{j+1}] crosses the cone triangle (p, a_i, a_{i+1}) of sgn det(p, a_i, a_{i+1}, b_{j+1}). For lk(H, −H) and lk(Y, −H) some determinants vanish (an endpoint of −H is antipodal to a triangle vertex); in all such cases replace −H by a small generic perturbation K of it (the value does not depend on K). **x(H)** := lk(H, −H) in this convention. With it, the common-apex identity of §1 holds: x(H) = Σ_k σ_k(o) for every generic o (checked on 100 polygons by two independent implementations, 0 failures). x(H) is always even, since x/2 is the secant degree (§1, Theorem A).
- ω_k(q) := Σ_l ε_kl·[h_l crosses S_k⁺(q)] (signed count on the page containing q; it depends on the page, but varies over the pencil by at most 1, §3).
- **Pencil** of C_k: the great spheres containing C_k; each splits into two pages. avg_θ denotes the average over the pencil (uniform in angle). N^ε₊(S) := #(+ points on the whole sphere S) (counted by the sign ε).
- **Orientation counts.** For a crossing of h_l with S_k put ι_l := sgn D_k(v_{l+1}) (the oriented intersection sign). For a region R ⊂ S_k, N^+(R) / N^−(R) := number of crossing points in R with ι = +1 / ι = −1. Note: ψ_k depends on the *ordered* page pair (which page is S_k⁺).
- Labels used later: "records" rec_n (n odd) = the torus n-gons with vertices (cos pt_j, sin pt_j, cos qt_j, sin qt_j), t_j = 2πj/n, p = (n−1)/2, q = (n−3)/2 (generically perturbed); x(rec_n) = (n−1)(n−3)/4, e.g. rec21: x = 90, rec25: x = 132. "Corpus halves" = halves of our own test polygons, evaluated at their actual apexes (reported for orientation only).
- **Genericity.** Apexes q are generic: no 4×4 minor of vertices and apexes vanishes, and q lies on no sphere span(h_k, v_l).

## 1. The target, and why only the decoupling is hard

> **(L\*\*)** There is an absolute constant c\* such that for every closed generic n-gon H and every family of apexes (q_k): **x(H) ≤ Σ_k φ_k(q_k) + c\*·n.**
> (Equivalently x(H) ≤ Σ_k min_q φ_k(H; q) + c\*·n, minimum over generic q.)

A bound o(n²) in place of c\*·n also suffices.

**Theorem A (common apex; checked; equivalent to constancy of the secant degree).** If all apexes are equal (q_k = o for all k), then Σ_k φ_k(o) = x(H) + Σ_k ψ_k(o) ≥ x(H). So (L\*\*) holds with c\* = 0 for a common apex. *Proof sketch:* the cone from o over H, Σ_k Δ_k(o), is a 2-chain with boundary H, so x(H) is the signed number of crossings of H with −Σ_k Δ_k(o). The crux is that the sign of the crossing h_l ∩ (−Δ_k(o)) equals ε_kl: a crossing of h_l with −Δ_k(o) means that −o lies in the open tetrahedral cone over (v_k, v_{k+1}, v_l, v_{l+1}), whose orientation is ε_kl. Equivalently: for every generic point d, the signed number of chords [y, z] (y ∈ h_m, z ∈ h_l) through d equals x/2 (constancy of the secant degree; a dry-run reader proved this, 75 exact tests). Then φ_k = σ_k + ψ_k with ψ_k ≥ 0. [Exact test: 60 polygons, rec/screw/random, n = 7–15, 0 failures.]

**So the entire difficulty is that the apexes are chosen independently, one per edge.** Any proof must explain how the n triangles Δ_k(q_k), with unrelated apexes, still "cover" the linking.

**Theorem B (zigzag form; checked).** Let Y = (v_0, q_0, v_1, q_1, …, v_{n−1}, q_{n−1}) be the closed zigzag 2n-gon through the apexes, oriented in this order. With the orientation of §0, Σ_k ∂Δ_k = H − Y, hence for every apex family
  **x(H) − Σ_k φ_k(q_k) = lk(Y, −H) − Σ_k ψ_k(q_k).**
[Exact test: 120 random apex families, n = 7–16, 0 failures.] So (L\*\*) ⟺ **(Y_C): lk(Y, −H) ≤ Σ_k ψ_k(q_k) + c\*·n** for every apex family.

Remarks on Theorem B (please read; they prevent a dead end):
- In our application Y is the full polygon Γ (the apexes of one half are the vertices of the other half), and Σ_k ψ_k(q_k) = ½Σ_k #(−H ∩ S_k) − (terms from the three edges −h_{k−1}, −h_k, −h_{k+1} of −H next to −h_k, which ψ_k excludes; between 0 and 3 per tip). So (Y_C) is our original per-half statement "lk(Γ, −H) ≤ ½Σ_k #(−H ∩ S_k) + O(n)". Theorem B closes the circle; its value is that ψ_k is a *page* count, independent of where q_k sits inside its page, and σ_k is the only part that sees q_k.
- **Uniform two-polygon bounds applied to lk(Y, −H) directly are too weak.** lk(Y, −H) is a linking number of a 2n-gon with an n-gon. Since ψ_k ≤ (n − 2)/2, Σ_k ψ_k < n²/2 always; the conjectured stick bound |lk(A, B)| ≤ LL′/4 (our (B); open in general; proved when L or L′ ∈ {3,…,8,10,12}) gives only lk(Y, −H) ≤ n²/2, and the proved general bound 3LL′/8 gives 3n²/4, above the largest possible right-hand side. **Caveat:** Lemma Q (§2) is itself a two-polygon bound *relative to crossing counts*; uniform bounds applied to the sub-arcs of −H cut out by the spheres S_k may still be a lever. (Separately, (B) for all L, L′ implies the final constant 1/8 by another route; that is a different open problem.)

## 2. The gap, stated sharply; milestones (each a precise statement)

**The averaged version holds with c\* = 0 (dry-run reader, PROVED, to be re-checked by you):** for every closed n-gon H,
  **x(H) ≤ Σ_k avg_θ P_k(θ) = ½ Σ_k avg_θ N^ε₊(S_θ) ≤ ½ Σ_k avg_θ #(H ∩ S_θ),**
where P_k(θ) = #(+ points on the page S_k⁺(θ)) and the average is over the pencil of C_k. Proof idea: Theorem C below with the lune bound τ_kl ≤ α_kl/2π (α_kl = dihedral angle of the lune of C_k containing h_l). Example: torus 15-gon x = 42, Σ_k avg P_k = 83.2.
The minimum version of the same quantity fails: Σ_k min_θ P_k can be 1 while x = 24 (n = 18). **The missing step, as one lemma:**
> **(D) (GUESS; implies (L\*\*) at once via the averaged inequality):** Σ_k avg_θ P_k(θ) ≤ Σ_k min_q φ_k(H; q) + c·n.

That is: the pencil average of the page count exceeds the full minimum (pages *and* triangle −Δ_k) by only O(n) in total. A per-tip version fails, so (D) must be global. Data: on records and random polygons up to n = 40, the difference (left side − right side) is positive, between 5 and 49 (these are lower bounds for the difference, since the minimum was taken over sampled apexes), so (D) needs c > 0; growth looks linear, not quadratic. (L\*\*) itself is weaker than (D); a proof of either is welcome.

**Exact equivalent (dry-run reader, PROVED, elementary):** since Σ_k σ_k(o) = x for every o, averaging o over S³ gives
> **(D′) ⟺ (L\*\*):** Σ_k [ Σ_l ε_kl·τ_kl − min_q φ_k(H; q) ] ≤ c·n  (τ_kl as in Theorem C, §3).

(D) is (D′) after two lossy steps (τ_kl ≤ α_kl/2π, and dropping the ε = −1 terms). The Helly lemma of §5 without the positive part is also equivalent to (L\*\*).

Necessary conditions (all reviewed or checked, none proved):
1. **(Q₀) S₀-free Lemma Q.** For every closed n-gon H and every family of great spheres S_k ⊃ C_k (one per edge, arbitrary): x(H) ≤ ½Σ_k #(H ∩ S_k) + c\*·n (strict crossings by non-adjacent edges). (L\*\*) ⇒ (Q₀) by the sliver limit: fix S_k and let q_k → an interior point of h_k from inside S_k (round 14 Cor 1b, reviewed). Since ψ_k − ½#(H ∩ S_k) ∈ {−½, 0, ½} (§3), the sliver limit of (Y_C) is (Q₀) itself, up to ½ per tip. Lemma Q (round 10, reviewed) proves |lk(H, K)| ≤ ½Σ_k #(K ∩ S_k) + (n/2)·#(K ∩ S_0) for any disjoint polygon K, any spheres S_k ⊃ h_k and any further generic great sphere S_0; (Q₀) asks to delete the S_0 term for K = −H. Data: rec25 (n = 25) has x = 132 against ½Σ_k min_S # = 262.5.
2. **(Q₊) second sliver limit (dry-run reader, PROVED; exact test).** Fix a sphere S of the pencil of C_k and let q_k → a point of −h_k from inside S; then φ_k(q_k) → N^ε₊(S). So (L\*\*) ⇒ x(H) ≤ Σ_k min_S N^ε₊(S) + c\*·n.
3. **(W⁺) with a linear term (open).** Σ_k max(0, ω_k) ≥ x(H) − c\*·n, with ω_k taken on the page S_k⁺ of a fixed but arbitrary choice (it varies by ≤ 1). Implies (L\*\*) (pointwise φ_k ≥ max(0, ω_k)). **False with c\* = 0**; version without the positive part probably false (a (4,7) torus 15-gon has Σω_k = −23 with |x| = 2).

## 3. Reviewed tools from round 14 (in this notation)

- **Lemma 2a′ (reviewed):** ω_k varies over the pencil of C_k by at most 1.
- **ψ is an orientation count (dry-run reader, PROVED, exact test):** on S_k⁺ the sign ε_kl equals −ι_l, on S_k⁻ it equals +ι_l, where ι_l = sgn D_k(v_{l+1}) is the oriented crossing sign. Hence ψ_k = N⁻(S_k) (reviewed, 292/292). Since the crossings of the closed polygon H with the whole sphere S_k nearly alternate in orientation, ψ_k − ½#(H ∩ S_k) ∈ {−½, 0, ½} (reviewed; #(H ∩ S_k) is odd exactly when v_{k−1} and v_{k+2} lie on opposite sides of S_k, which happens about half the time). Also φ_k = N⁻(S_k ∖ −Δ_k) + N⁺(−Δ_k).
- **Lemma 2b (reviewed):** let d be a generic point next to an interior point of h_k, displaced into S_k⁺. Then: d ∈ cone(h_k, h_l) ⟺ h_l crosses S_k⁺. The secant degree at d (signed number of chords [y, z], y ∈ h_m, z ∈ h_l, through d; equal to x/2 by Theorem A) gives **x/2 = tri_k + ω_k + e_k** with |e_k| ≤ 1 (from the pair {k−1, k+1}), where tri_k := Σ over pairs {m, l} ∌ k of ε_ml·[d ∈ cone(h_m, h_l)] (chords of H through d not using h_k). Summing over k: Σ_k ω_k = (n/2)·x − Σ_k tri_k + O(n) (ω_k taken on the page S_k⁺ of the chosen apex; the terms tri_k can be of size ~n³).
- **Pointwise (checked):** φ_k ≥ max(0, ω_k); ψ_k ≥ |ω_k| − 1.
- **Local minimisation (checked):** min_q φ_k = min over the pencil of [ψ_k of the page + a 2-D quadrant-dominance minimum for −Δ_k]: for a page pair, write each crossing point c ∈ S_k⁻ as c = αv_k + βv_{k+1} + t·w (w a fixed point of the page S_k⁺, so t < 0) and put (A, B) = (α/−t, β/−t). Moving q inside S_k⁺ sweeps −Δ_k over exactly the quadrants {A < X, B < Y}, so the minimum over q in that page is #(+ points in S_k⁺) + #(− points in S_k⁻) + min_{X,Y} Σ_{c: A_c < X, B_c < Y} ε_c (empty quadrant allowed, value 0). The crossing set changes only where S_k passes through one of the n − 2 vertices v_l, l ∉ {k, k+1} (one sphere of the pencil each; with the page S_k⁺ parametrised by an angle θ ∈ [0, 2π), that is 2(n − 2) angles); inside such a cell the quadrant minimum can still change where two crossing points get equal A (they lie on a great circle through v_{k+1}) or equal B (through v_k). Our minimiser includes those angles.
- **Theorem C (follows in one line from Theorem A by averaging o over S³):** x = Σ over ordered pairs (k, l), l ∉ {k−1, k, k+1}, of ε_kl·τ_kl, with τ_kl = vol(cone(v_k, v_{k+1}, v_l, v_{l+1}) ∩ S³)/vol(S³).
- **Charge must move between edges:** the per-edge inequality "x(H)/n ≤ min_q φ_k + c\*" for each k separately is false, so any proof must transfer charge between tips.

## 3b. Chain toolbox (identity and reduction cold-reviewed, exact tests; (P) is a GUESS)

**Convention.** All linking numbers with H below are taken against one fixed small generic pushoff H′ of H (needed: the polygons below can meet H in open sets of configurations, not only degenerately).

**Step functions (reviewed, PROVED).** φ_k(q) = max of I(H′, g·S_k) over step functions g on S_k with g ∈ [0, 1] on −Δ_k and g ∈ [−1, 0] off −Δ_k. (Shifting g by a constant a changes I by a·Σι, and Σι ∈ {−1, 0, 1}.)

**Pentagon identity (reviewed, PROVED; 72/72 identities and 7,550/7,550 per-tip checks, independent code).** Let G_k := S_{k−1} ∩ S_k (a great circle through ±v_k) and pick any generic p_k ∈ G_k. On S_k let P_k := (−v_k, −q_k, −v_{k+1}, p_{k+1}, p_k) (short arcs) and W := (p_0, …, p_{n−1}). The arcs [p_k, −v_k] ⊂ G_k cancel between consecutive pentagons, so Σ_k (∂(−Δ_k) + P_k) = a(H) − W as 1-cycles (a = antipodal map; −W = W reversed), and
  **x(H) = Σ_k σ_k(q_k) + Σ_k lk(H′, P_k) + lk(H′, W).**
Our Lemma Q is the special case p_k ∈ G_k ∩ S_0 (then W ⊂ S_0).

**Reduction theorem (reviewed, PROVED with explicit constant).** Let w_k be the winding-number function of the closed polygon Q_k := ∂(−Δ_k) + P_k = (−v_k, −v_{k+1}, p_{k+1}, p_k) on S_k (with respect to H′'s crossing points). Call tip k admissible if for some integer a: w_k ∈ {a, a+1} at the crossing points of H′ in −Δ_k and w_k ∈ {a−1, a} at those outside (this point-wise form suffices). A sufficient condition: P_k is simple and its three arcs [−v_k, p_k], [p_k, p_{k+1}], [p_{k+1}, −v_{k+1}] miss the closed triangle −Δ_k except at −v_k, −v_{k+1}. Then, with r the number of non-admissible tips,
  **x(H) − Σ_k φ_k(q_k) ≤ lk(H′, W) + (n − r) + r(n − 2).**
(Per admissible tip: lk(H′, Q_k) ≤ φ_k + 1; the boundary term is at most 1 because H′ crosses S_k at most once near v_k and once near v_{k+1}, and [p_k, p_{k+1}] meets h_k at most once. Tests: 0 violations of "≤ 1" in about 7,000 admissible tips; the bound 1 is attained.)

**So (L\*\*) follows from:**
> **(P) (GUESS, second route).** For every closed generic n-gon H and every apex family there are p_k ∈ G_k, admissible at all but O(1) tips, with lk(H′, W) ≤ c·n.

What we know about (P), honestly:
- Admissibility is nearly free: random p_k are admissible at all or almost all tips.
- **The two obvious choices are circular:** p_k → −v_k gives W → −H, lk(H′, W) → x; p_k → v_k gives a pushoff of H, and lk(H′, W) is close to x on records (36 vs 42 at n = 15).
- On records (x up to 156), the smallest lk(H′, W) over 400 admissible W stayed small: −1, −1, 15, −6 at n = 15, 19, 23, 27, 31 (x = 42, 72, 110, 156, 210; values with a randomly perturbed W in place of H′, which differs by O(1) per crossing); random W on records range from −40 to +17 at n = 31. But on records (L\*\*) has slack ≈ n²/4, so this does not test (P) where it matters.
- On the violators of §4 (T > 0) admissible W exist with lk(H′, W) ∈ [−4, 3]; this is uninformative because there x is small and the slack n of the reduction exceeds T. A targeted search for violators with large x (n = 30, x held ≥ 30, 35 or 40; 9 runs of one hour, every visited polygon with T > 0 and x ≥ 20 saved) found **none**; at x ≥ 30 the best T reached was −66 (x = 52), −71 (x = 48), −78 (x = 46), −84 (x = 66). So (P) remains untested where it matters: on a violator with large x.
- Content of (P): find W whose tips are nearly tight on average.

## 4. Data (counts are exact integers from integer determinants; "climb" = adversarial hill-climb on H alone, short runs)

T(H) := x(H) − Σ_k min_q φ_k(H; q), the worst case of (L\*\*) for this H (minimum over the full pencil including the intra-cell angles of §3; re-checked on every value below).
- Records (exact, n = 7…25): every sphere through C_k is crossed by at least n − 4 edges and min_q φ_k = (n − 5)/2 (a sliver), so **T(rec_n) = −(n² − 6n − 3)/4** (−1 at n = 7, −78 at n = 21). Screws and random polygons: negative. Corpus halves at their real apexes: x − Σφ_k ≤ +2.
- Climb maxima: **+6, +7, +9, +6, +14, +12 at n = 14, 18, 22, 24, 30, 34**; climbs at n = 26, 28, 32, 36 ended negative. About 1–3 restarts per size at n ≥ 24, so these are weak lower bounds on the true maximum. Largest observed T/n ≈ 0.47 (n = 30, x = 14).
- (W⁺) and its page-minimum form "x ≤ Σ_k min_θ P_k + c\*n" with c\* = 0 are false: x − Σ_k min_θ P_k reaches 23 at n = 18 (x = 24, Σ min P = 1); with the winding number of a pushed-off copy of H about C_k in place of ω_k (differs by ≤ 1 per tip), x − Σ_k max(0, ·) reaches about 24 at n = 26 (≤ 0.92n on climbs n = 8–26). Growth looks linear; undecided.
- **Observed pattern (data, not a claim): T + x ≤ about 1.5·n.** Largest T + x over all our searches: 8, 12, 31, 23, 9, 46, 24 at n = 10, 14, 18, 22, 26, 30, 34 (≤ 1.7n). Searches that hold x large (x ≥ 30 … 80 at n = 15 … 25) end with T ≈ −x. Equivalently Σ_k min_q φ_k ≥ 2x − O(n) on all data: **the slack of (L\*\*) grows with x, and all violators have small x** (largest-x violator seen: n = 30, x = 40, T = +6). A targeted search for large-x violators at n = 30 found none (see §3b).
- **A violator to work with (n = 30, x = 14, T = +14).** Integer coordinates of H and of minimising apexes q_k (Σ_k φ_k(q_k) = 0) are in Appendix B; every count above can be reproduced from them with the conventions of §0.
- Lower bound for T(H) from (Q₊): T₊(H) := x − Σ_k min_S N^ε₊(S) (exact, vertex cells only); short climbs +1, −20, −46 at n = 10, 14, 18.

## 5. Hints (a different route is welcome)

1. **Average → minimum.** The averaged inequality of §2 holds with c\* = 0 via Theorem C and lune volumes. Where the minimising page of tip k is far from average, the −Δ_k part (σ_k at the chosen apex) should pay: can the deficit Σ_k [avg_θ P_k − min_q φ_k] be bounded by O(n), e.g. by showing that a page with few + points forces many − points into S_k⁻ outside a well-placed −Δ_k?
2. **Helly-type decoupling (GUESS).** Theorem A holds for every common apex o. The lemma "for every apex family (q_k) there is a point o with Σ_k (σ_k(o) − φ_k(q_k))⁺ ≤ c·n" implies (L\*\*), since Σ_k σ_k(o) = x. (The version with φ_k(o) = σ_k(o) + ψ_k(o) in place of σ_k(o) is false on records: a common apex pays its full ψ_k(o).) Small tests: excess 0–2.
2b. **σ_k is an oriented intersection number for every apex** (dry-run reader, PROVED): |σ_k| ≤ ψ_k + 1, so 0 ≤ φ_k ≤ 2ψ_k + 1.
3. **Lemma 2b as the lever** for (Q₀) or (W⁺): charge the − points in S_k⁻ against tri_k.
4. **Linking forces secants** (literature, not read in full): Pannwitz 1933, Morton–Mond, Kuperberg 1994 (doi:10.1142/s021821659400006x); polygon writhe by signed counts of pairs of edge lines (Agarwal–Edelsbrunner–Wang 2004, doi:10.1007/s00454-004-2864-x; Banchoff 1976, doi:10.1512/iumj.1976.25.25093). (Q₀) has this shape. No statement of (L\*\*), (Q₀) or (W⁺) was found.

## 6. How we would like to work (interactive)

**Please read first.** Five previous attempts (one by you, in a one-shot setting, and four independent expert readers of drafts of this brief) each produced correct new identities or equivalent reformulations — Theorems A and B, (D′), the chain form, the pentagon decomposition of §3b — but none produced a *mechanism* that makes the minimum over apexes lose only O(n) against x. Another equivalent reformulation will not help. Please aim for a mechanism (a charging scheme, a construction of good points p_k for (P), an inequality between neighbouring tips, a global averaging-to-minimum argument for (D)).

Suggested stages; stop after each and wait for our reply:
1. **Plan (short).** Which route you will take, the 2–5 lemmas it needs, and for each lemma a precise statement in the notation of §0 that we can test with exact integers. Flag the one you expect to be hardest.
2. **The hardest lemma first**, proved or attacked in full. We will test it on records, random polygons, the climb violators (Appendix B) and adversarial searches, and send back any counterexample with coordinates.
3. **The remaining lemmas**, then the assembled proof of (L\*\*) (or of (D), or of (Q₀) as a fallback).
4. **Write-up**: a self-contained hand proof, each step marked PROVED; nothing left as SKETCH.

Throughout: mark every claim PROVED / SKETCH / GUESS; state conventions (orientations, which edges are excluded, genericity) explicitly; prefer statements we can check by integer determinants. If you need a computation (a count on a specific polygon, a search), ask: we can run it exactly and quickly.

What counts as success, in order: (1) a proof of (L\*\*), or a direct proof of x(Γ) ≤ V²/4 + O(V); (2) a proof of (D) or of (Q₀); (3) the sharpest isolated lemma that, with the reviewed tools, implies (L\*\*), with an exact test.

## Appendix: why (L\*\*) is the whole problem (reviewed; you need not re-check)
Γ = closed geodesic V-gon on S³ (V = 2n even; odd V follows from V + 1), halves Γ_ev, Γ_od; apexes of one half = vertices of the other. x(Γ) = lk(Γ, −Γ) ≥ 0 after mirroring. Proved: 2x(Γ) ≤ a + x₂ (skip inequality) with a + b ≤ V²/2, where x₂ = Σ_halves lk(Γ, −H) and Σ_halves ½Σ_k #(−H ∩ S_k) ≤ b + 1.5V. Round 14 (reviewed) showed, per half, lk(Γ, −H) − ½Σ_k #(−H ∩ S_k) = x(H) − Σ_k φ_k(q_k) − (adjacent terms in [0, 3n]). So (L\*\*) for both halves ⇒ x₂ ≤ b + O(V) ⇒ x(Γ) ≤ V²/4 + O(V), the conjectured sharp constant κ = 1/8 for the topological degree of cyclic 4-polytopes. (Orientation note: only Γ with x(Γ) ≥ 0 is needed, so (L\*\*) for all apex families is slightly more than necessary; you may assume x(Γ) ≥ 0 if it helps.)

## Appendix B: a violator (n = 30, x(H) = 14, Σ_k φ_k(q_k) = 0, so x − Σφ = +14)

Vertices v_0 … v_29 (integer vectors in ℝ⁴; normalise to S³) and minimising apexes q_0 … q_29. Checked by two independent implementations of the conventions of §0.

```
k  v_k  q_k
0  (913781, 35841, 921833, -72619)  (-665057, 18507, 746268, 21018)
1  (-988363, 189047, 947706, 131164)  (457953, 287811, 779250, 316566)
2  (902297, -494483, 938842, 285061)  (-418960, 248894, 772091, 407921)
3  (-826391, 644560, 844577, 600949)  (-387096, 399217, 640243, 529974)
4  (766253, -781102, 639383, 674077)  (232111, -439644, 508188, 703267)
5  (-722957, 1181728, 536695, 1675139)  (-89395, 403068, 283828, 865440)
6  (274433, -886989, 318898, 960260)  (-146645, 485111, 136478, 851198)
7  (-110476, 987006, 99164, 1000012)  (214663, 414909, -163162, 868993)
8  (574933, -892490, -597856, 1115444)  (71248, 718422, -87318, 686416)
9  (221256, 1117940, -215288, 942441)  (49870, -229487, -468740, 851547)
10  (-503241, -862050, -499347, 874403)  (269104, 400059, -529910, 697660)
11  (676628, 734937, -676174, 732162)  (-154740, -718499, 163357, -658127)
12  (-873002, -498303, -749894, 599496)  (563905, 294767, -701924, 320039)
13  (912507, 407493, -913969, 408459)  (-176169, -609756, -731147, -250174)
14  (-1903412, -760989, -1467584, -110715)  (526415, 149496, -828055, 121902)
15  (999263, 403, -999853, -575)  (644838, -138476, -746351, -89262)
16  (-1697132, -677405, -1210580, -743781)  (-490031, 316578, -782844, -216343)
17  (831639, -253879, -914083, -468115)  (524493, -399864, -607342, -442888)
18  (-936000, 667241, -952051, -482098)  (438795, -313755, -669626, -510508)
19  (676309, -651397, -731391, -652770)  (-362059, 290325, -504294, -728226)
20  (-530638, 816550, -498537, -797399)  (260065, -462485, -288870, -796887)
21  (325456, -907734, -257557, -1042164)  (47325, -591291, -102843, -798472)
22  (-871587, 1623109, 473545, -1260391)  (-161071, -180969, 175744, -954159)
23  (-92192, -1044312, 119495, -966854)  (-206800, -616898, 205683, -731004)
24  (366863, 1092189, 370390, -907654)  (187845, -1009, 376826, -907038)
25  (-495771, -694064, 571966, -787519)  (-237694, -147135, 590593, -757002)
26  (706407, 825951, 715830, -762624)  (6760, -191555, 711378, -676168)
27  (-922180, -654989, 796050, -558655)  (-636445, -282985, 654154, -294853)
28  (542195, 1128019, 1042950, 480321)  (522402, 198277, 826978, -62342)
29  (-1030441, -239297, 1055443, -170612)  (-497022, 82196, 863747, 12333)
```
