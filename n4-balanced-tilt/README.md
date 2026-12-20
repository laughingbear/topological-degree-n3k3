# The constant (497 − 5√265)/3072 ≈ 0.13529: a shadow term in place of the extra sphere, and one tilted plane for both halves (2026-12-20)

> **Status:** cold-reviewed in two batches ([referee/](referee/)):
> - batch 73: Lemma 46.1, Theorem 46.2 and Corollary 46.3 (Fable round 11), with the intermediate constant 139/1024 and its exact LP certificate, with the referee's own exact code;
> - batch 74: the balancing step (Lemma 46.4), Theorem 46.5 and Theorem 46.6, every constant re-derived by hand, with a re-run of
>   our certificate and our exact checks (g1).
>
> Both PROVED, with no gap. Write-up review: batch 81 (CONFIRMED WITH FIXES, applied). Not peer-reviewed.

Forty-sixth addendum. It continues the forty-fifth ([n4-skip-planes-23-168/](../n4-skip-planes-23-168/README.md)), whose notation is used
throughout. Found with Claude:
- Lemma 46.1, Theorem 46.2 and Corollary 46.3 were proposed by Claude Fable 5.2 (round 11) in reply to our brief;
- the translation into the half-polygon setting, the row |x₂| ≤ 2b + 12b²/V² and the constant 139/1024 are the batch-73 referee's;
- balancing the two parities, and the value ≈ 0.13529 it would give, were suggested by the batch-73 referee; Lemma 46.4 (one
  tilted plane for both halves), Theorem 46.5 and the constant (497 − 5√265)/3072 with its proof are ours (Claude Opus); batch 74
  checked every constant by hand and re-ran the certificate.

**In one paragraph.**
1. **On a cyclic 4-polytope with V vertices the topological degree is at most κ₄₆·V², for every V, with
   κ₄₆ = (497 − 5√265)/3072 ≈ 0.1352884** (Corollary 46.7; the setting of Theorem 41.1).
   - This improves the constant 23/168 ≈ 0.1369048 of the forty-fifth addendum. The conjectured constant is 1/8 = 0.125.
   - Bihan's general bound (Theorem 2 of arXiv:2611.34336) gives constant 1/4 here.
2. The forty-fifth addendum bounded each half-polygon by Lemma 45.4. That lemma has an extra term, (n/2) times the crossings with
   one further sphere S₀. **Theorem 46.2 replaces it by a "shadow term" 3mr**, where 2m and 2r are the numbers of crossings of the two
   polygons with one freely chosen great sphere Σ.
3. Choosing Σ as a small tilt of the best vertex plane makes the shadow term quadratic in min_j μ_j (Corollary 46.3 with Lemma 45.3(b)), which is small
   exactly where the extremal profile of Addendum 45 lives (b small).
4. **Lemma 46.4:** one tilted plane serves both halves at once. This halves the quadratic term and gives
   |x₂| ≤ 2b + 6b²/V² + 6.5V (Theorem 46.5).
5. Two lines of the earlier linear program then meet at b/V² = (√265 − 13)/96 ≈ 0.0342, giving the constant (Theorem 46.6).
   Adding every other inequality of the forty-fourth addendum's LP changes nothing (§6).

## 1. Setting and notation

As in the forty-fifth addendum, §1:
- Γ is a closed geodesic V-gon on S³, all 4 × 4 minors of its vertices nonzero; **x = lk(Γ, −Γ)** = 2·deg;
- P_j is the great 2-sphere through p_{j−1}, p_j, p_{j+1}; A_j, B_j count the non-adjacent edges of Γ crossing and not crossing P_j;
- a ≤ ½ΣA_j + 2V is the perturbed crossing count, b = ½Σ_j B_j, and a + b ≤ V²/2;
- Γ⁽²⁾ = Σ_j f_j is the skip polygon, x₂ = lk(Γ, −Γ⁽²⁾); for V even Γ⁽²⁾ = Γ_ev + Γ_od, the two half-polygons;
- **μ_j = min(A_j, B_j)**, μ_min = min_j μ_j, and β_j is the number of strict crossings of the relevant half (V even) or of Γ⁽²⁾
  (V odd) with P_j. By Lemma 45.3(b), β_j ≤ μ_j for V even and β_j ≤ 2μ_j for V odd.

For a closed geodesic polygon H with edges h_j and great spheres S_j ⊃ h_j, and a closed polygon K, β_j(K) is the number of edges
of K crossing S_j. For a generic great sphere Σ with hemispheres B_±, **2m = #(H ∩ Σ)** and **2r = #(K ∩ Σ)**.

## 2. Splitting a curve by a sphere

**Lemma 46.1 (Lemma S0; Fable round 11).** Let Σ be a generic great sphere and K a closed curve meeting Σ in
x_1, y_1, x_2, y_2, …, x_r, y_r (in the order along K). Let α_i ⊂ B₊ be the arc of K from x_i to y_i and α′_i ⊂ B₋ the arc from y_i to
x_{i+1}. Let g_i, u_i be the short Σ-geodesics y_i → x_{i+1} and x_i → y_i. Put
- K̃₊ = Σ_i (α_i + g_i), with the g_i pushed slightly into B₊, a closed curve in open B₊;
- K̃₋ = Σ_i (α′_i + u_{i+1}), with the u's pushed into B₋, a closed curve in open B₋;
- Λ = the closed geodesic polygon x_1 y_1 x_2 y_2 … on Σ, and ω_Λ its winding function on Σ, with Σ oriented by det(u, v, n_Σ, ·)
  (u, v a positive frame of the plane of Σ, n_Σ its normal pointing into B₊; this is batch 73's convention).

Then for every closed H transverse to Σ and missing Λ,

    lk(H, K) = lk(H, K̃₊) + lk(H, K̃₋) + E_Σ,  E_Σ = Σ_{z ∈ H∩Σ} s_z·ω_Λ(z),  |E_Σ| ≤ m·r,

with s_z = +1 where H enters B₊. (Fable's text has −E_Σ; batch 73 fixed the sign by exact test. Only |E_Σ| is used below.)

*Proof.* K = K̃₊ + K̃₋ − Λ̃ as cycles, where Λ̃ is Λ with its g-edges pushed up and u-edges pushed down. H meets a thin collar of Σ
only near the points z, which miss Λ, so the pushes do not change the linking numbers, and lk(H, Λ̃) = −E_Σ in the stated
orientation. For the bound, half the points z have s_z = +1. Any two points of Σ lie on a great circle that meets the 2r short edges of
Λ at most 2r times, so one of its two arcs between them crosses Λ at most r times: the oscillation of ω_Λ is at most r. Pair the
points of H ∩ Σ into m pairs of opposite sign. ∎

Two crossing counts are needed below. A short arc g_i of Σ crosses a great circle C_j = S_j ∩ Σ at most once, and only if α′_i crosses
S_j an odd number of times. So, with β_j^±(K) the numbers of crossings of S_j by the up-arcs α_i and by the down-arcs α′_i, and o_j^± the number of up- or
down-arcs of K crossing S_j an odd number of times,

    #(K̃₊ ∩ S_j) ≤ β_j^+(K) + o_j^−,  #(K̃₋ ∩ S_j) ≤ β_j^−(K) + o_j^+,  o_j^± ≤ min(β_j^±(K), r).

## 3. A linking bound with a shadow term

**Theorem 46.2 (Theorem S; Fable round 11).** Let H be a closed geodesic polygon in S³, S_j ⊃ h_j great spheres, K a closed polygon
disjoint from H and Σ a great sphere, all in general position. Let J_Σ be the set of the 2m edges of H that cross Σ. Then

    |lk(H, K) − E_Σ| ≤ ½·Σ_j β_j(K) + Σ_{j ∈ J_Σ} min(½β_j(K), r),  hence  |lk(H, K)| ≤ ½·Σ_j β_j(K) + 3mr.

*Proof.* Apply Lemma 46.1, so lk(H, K) − E_Σ = lk(H, K̃₊) + lk(H, K̃₋). Work in B₊, identified with ℝ³ by central projection
(great spheres become planes, geodesics become lines).
1. For each vertex v_j of H in B₊, let ρ_j be the ray of G_j = S_{j−1} ∩ S_j from v_j that points away from
   q_j = G_j ∩ G_{j+1}. This is Lemma 45.4's arc γ_j with S₀ = Σ.
2. For an edge h_j inside B₊, let Q_j⁺ ⊂ S_j be the region bounded by ρ_j, h_j, ρ_{j+1}. Two consecutive rays can meet only at q_j, and
   ρ_j avoids q_j, so Q_j⁺ is an embedded disc. For an edge h_j crossing Σ, let Q_j⁺ be the sector of S_j between h_j ∩ B₊ and the ray ρ at its endpoint in B₊ (ρ_j or ρ_{j+1}).
3. The rays cancel in pairs, so Σ_j Q_j⁺ is a 2-chain in closed B₊ whose boundary is H ∩ B₊ plus a curve on Σ. That curve misses K̃₊,
   so lk(H, K̃₊) = Σ_j Q_j⁺·K̃₊ (the part of H in B₋ bounds inside closed B₋, which K̃₊ misses).
4. K̃₊ crosses each S_j equally often in each direction, so |Q_j⁺·K̃₊| ≤ ½#(K̃₊ ∩ S_j) ≤ ½(β_j^+ + o_j^−).
5. The same holds in B₋. An edge inside one hemisphere is charged on one side only, at most ½(β_j^+ + o_j^−) ≤ ½β_j (or the mirror
   bound). Only the edges in J_Σ are charged on both sides, with an excess ½(o_j^+ + o_j^−) ≤ min(½β_j, r).
6. Summing gives the first bound. The second follows from |E_Σ| ≤ mr and |J_Σ| = 2m. ∎

Theorem 46.2 is Lemma 45.4 cut along Σ: the S₀-disc Y₀ of Lemma 45.4 is replaced by the shadow term. If H lies in an open hemisphere
(m = 0), or K does (r = 0), it gives |lk(H, K)| ≤ ½Σ_j β_j(K) exactly.

**Corollary 46.3 (S-b; Fable round 11, batch 73).** Let H and S_j be as above, with t the largest number of edges of H with an endpoint
on one S_j, and let Σ be a generic great sphere, 2m = #(H ∩ Σ). Then

    |x(H)| ≤ ½·Σ_j (β_j + t) + 3m².

If Σ is a small tilt of S_{j*}, then 2m ≤ β_{j*} + t.

*Proof.* Take K a small perturbation of −H, small enough that K meets Σ in the antipodes of H ∩ Σ (when Σ is a tilt, much smaller than
the tilt). The antipodal map preserves Σ and every S_j, so
#(K ∩ Σ) = #(H ∩ Σ), i.e. r = m, and β_j(K) ≤ β_j + t. Under a small tilt of S_{j*}, the edges of H crossing S_{j*} strictly still
cross, and each edge with an endpoint on S_{j*} crosses at most once (edges are shorter than π). ∎

## 4. One tilted plane for both halves

**Lemma 46.4 (balancing; batch 74).** Let V be even and let j* minimise μ_j over **all** j. Let Σ be a small tilt of P_{j*}. Then
both half-polygons cross Σ at most μ_min + 3 times: 2m_ev, 2m_od ≤ μ_min + 3.

*Proof.* By Lemma 45.3(b) and its proof (the other-parity case is the one used there for m×), each half crosses every vertex plane P_j
strictly at most μ_j times, whatever the parity of j. No other
vertex of Γ lies on P_{j*} (the minors are nonzero). The edges of the half containing f_{j*} that touch P_{j*} are f_{j*},
f_{j*−2} and f_{j*+2}; the edges of the other half that touch it are f_{j*−1} and f_{j*+1}. Each edge is shorter than π, so after a
small tilt it crosses Σ at most once: at most 3 further crossings for the first half and 2 for the second. ∎

(Batch 73 used a separate tilt for each half, at the best plane of that half's own parity, and then bounded
min_odd μ² + min_even μ² by (4/V²)(s_o² + s_e²) ≤ 4(Σμ)²/V², where s_o, s_e are the sums of μ_j over odd and even j. That gave the coefficient 12b²/V² and the constant 139/1024 ≈ 0.135742. Lemma 46.4 lets both
halves use the globally smallest μ_j.)

## 5. The skip polygon

**Theorem 46.5.**
- V even: **|x₂| ≤ Σ_j μ_j + 1.5μ_min² + 9μ_min + 2V + 13.5 ≤ 2b + 6b²/V² + 6.5V.**
- V odd: |x₂| ≤ 2b + 6b²/V² + 5.5V.

*Proof.* V even.
1. Apply Corollary 46.3 to Γ_ev (with S_j = P_j for the n = V/2 planes whose skip edge f_j lies in Γ_ev, so t = 3, β_j ≤ μ_j) and to
   Γ_od, both with the Σ of Lemma 46.4. Each gives |x(H)| ≤ ½Σ_own(μ_j + 3) + 3m² with 3m² ≤ ¾(μ_min + 3)².
2. Summing over the halves: |σ| ≤ ½Σ_j μ_j + 1.5V + 1.5μ_min² + 9μ_min + 13.5.
3. By (S1) of Lemma 45.2 and Lemma 45.3(c), |x₂| ≤ |σ| + |m∥| ≤ |σ| + ½Σ_j μ_j + V/2. This is the first bound.
4. Σμ_j ≤ ΣB_j = 2b, μ_min ≤ Σμ_j/V ≤ 2b/V (so 1.5μ_min² ≤ 6b²/V²), and μ_min ≤ (V − 4)/2 (so 9μ_min + 13.5 ≤ 4.5V).

V odd. Here H = Γ⁽²⁾ is a single V-gon, t = 5 (f_j, f_{j±2} and the two skip edges at p_j), β_j ≤ 2μ_j, and a tilt of P_{j*} gives
2m ≤ 2μ_min + 5. Corollary 46.3 gives |x(Γ⁽²⁾)| ≤ Σμ_j + 2.5V + 3(μ_min + 2.5)². By (S3) of Lemma 45.2 and Lemma 45.3(c),
|x₂| ≤ ½|x(Γ⁽²⁾)| + ½(Σμ_j + V) ≤ Σμ_j + 1.5μ_min² + 7.5μ_min + 9.375 + 1.75V, and 7.5μ_min + 9.375 ≤ 3.75V. Conclude as in step 4
(Σμ_j ≤ 2b, 1.5μ_min² ≤ 6b²/V²). ∎

## 6. The constant

**Theorem 46.6.** For every closed geodesic V-gon Γ on S³ whose vertices have all 4 × 4 minors nonzero,

    |lk(Γ, −Γ)| ≤ ((497 − 5√265)/1536)·V² + (67/16)·V.

*Proof.* Mirror so that x ≥ 0, and write β = b/V².
- **(L1)** Theorem 44.5's proof gives 8x ≤ N₀ + 3.5a + b + 35V with N₀ = V(V−3)/2. With a ≤ V²/2 − b:
  8x ≤ ½V² − 1.5V + 3.5(½V² − b) + b + 35V, i.e. **x ≤ (9/32)V² − (5/16)b + (67/16)V**.
- **(L2)** Proposition 45.1 and Theorem 46.5 give 2x ≤ a + x₂ ≤ (V²/2 − b) + 2b + 6b²/V² + 6.5V, i.e.
  **x ≤ V²/4 + b/2 + 3b²/V² + 3.25V**.
- (L1) decreases in β and (L2) increases. Their leading parts are equal where 96β² + 26β − 1 = 0, i.e. at
  β* = (√265 − 13)/96 ≈ 0.034155, where both equal (497 − 5√265)/1536·V². So for every b, x ≤ max over β of min(L1, L2), which is at
  most ((497 − 5√265)/1536)V² + (67/16)V, since 3.25 < 67/16. (For V odd, L2's linear term is 2.75V.) ∎

**Corollary 46.7.** κ ≤ (497 − 5√265)/3072 ≈ 0.1352884. Hence **|deg| ≤ ((497 − 5√265)/3072)·V² for every V** on C(V,4), with
no lower-order term.

*Proof.* D_max(V) = ½·max|lk(Γ, −Γ)| ≤ κ₄₆V² + O(V), so κ ≤ κ₄₆. Theorem 41.1 then gives D_max(V) ≤ κV² for every V. ∎

At a fixed V, ⌊κ₄₆V²⌋ is below ⌊23V²/168⌋ for V = 9, 13, 16, 18, 19 and every V ≥ 21, and equal to it for the other V ≤ 20 (checked
exactly up to V = 3000; for V ≥ 25, (23/168 − κ₄₆)V² > 1).

**The other LP rows add nothing.** `code/cert46.py` solves the full leading-order LP of Theorem 45.7: Addendum 44's (I) (with the
full-(I) row), (II) and (III); a + b ≤ ½; |x₂ − 2x| ≤ a; and |x₂| ≤ 2b + q(b) with q(b) = min(b, 6b²) (the branch b is Theorem 45.6's
row |x₂| ≤ 3b). It cuts b ∈ [0, ½] into
2385 intervals and checks an exact rational dual certificate on each. On each interval the bound is c₀ + c₁b + c₂q(b) with c₂ ≥ 0.
b = 1/6, where the two branches of q meet, is a grid point, so q is convex on each interval, and so is the bound; its maximum is at
an endpoint. With x* = (497 − 5√265)/1536, the rigorous maximum is 432923/1600000 = x* + 1.19·10⁻⁷ for x/V² (from the grid width
10⁻⁶ near β*), with the active certificate U = 9/32 − 5b/16, which is line (L1). So within this method the two lines give the
exact value; the constant itself rests on the two-line proof above, not on the grid.

How the constant depends on the row |x₂| ≤ C·b + c·b²/V² (leading order, `code/lptab.py`, [logs/lptab.log](logs/lptab.log)):

| row | κ |
|---|---|
| C = 3, c = 0 (Addendum 45) | 23/168 ≈ 0.136905 |
| C = 2, c = 12 (batch 73) | 139/1024 ≈ 0.135742 |
| **C = 2, c = 6 (this addendum)** | **(497 − 5√265)/3072 ≈ 0.135288** |
| C = 2, c = 0 | 7/52 ≈ 0.134615 |
| C = 1.5, c = 0 | 19/144 ≈ 0.131944 |
| C = 1, c = 0 | 1/8 |

The linear coefficient C matters far more than the quadratic one: 1/8 needs C = 1 and c = 0.

## 7. What 1/8 needs

The same as in the forty-fifth addendum, §7: **(Z″) x₂ ≤ ½Σ_j B_j + o(V²)**. Removing the shadow term entirely (a pure
|x(H)| ≤ ½Σβ_j + O(n)) would give C = 2, i.e. 7/52. Merging the discs of Theorem 46.2 with the triangles Δ_j, so that each vertex plane
is charged once, would be needed for C < 2. Batch 74 found that the merge proposed in Fable's round 12 (in the Σ chart) has a real gap,
and gave a merged row inside Lemma 45.4 with short arcs, |x₂| ≤ 1.5b + Ξ + 2.25V, where Ξ is a merged overcharge, minimised over the spoke choices, whose minimum was 0 on every
polygon tested; Ξ = O(V) is open. These are not claimed here.

## 8. Data and checks

- `code/cert46.py`: the exact LP certificate of §6 (output [logs/cert46.log](logs/cert46.log)).
- `code/g1.py`: exact-integer checks of Lemma 46.4, Corollary 46.3 on both halves, and Theorem 46.5 on 182 polygons (random V = 6..20,
  torus records up to V = 31, screws up to V = 30, doubled records, and 29 stored optima from the referee folders of Addendum 45).
  Run as `python3 -I g1.py 1 0 2` and `python3 -I g1.py 1 1 2` from `code/`; outputs [logs/g1_0.log](logs/g1_0.log) and
  [logs/g1_1.log](logs/g1_1.log). Both reproduce byte for byte. 0 failures: the tilt bound of Lemma 46.4 was attained (excess 0) and
  never exceeded, and the largest excess of the final row of Theorem 46.5 was −36.5.
- `code/lptab.py`: the table in §6.
- `code/lib/`: the exact S³ primitives, Lemma Q machinery and LP builder of the batch-67 to batch-73 referees (as collected in batch
  73's work folder), which these scripts import. polys.py differs from `referee/scripts73/polys.py` only in using relative paths.
- `g1.py` reads the stored optima from `../../n4-skip-planes-23-168/referee/scripts69/` and `scripts70/`. Each run takes a few seconds.
  Running the scripts writes `code/lib/__pycache__/` unless they are run with `python3 -I -B`.
- The referees' own code and logs: `referee/scripts73/` (Lemma 46.1, Theorem 46.2 and its corollaries on about 17.6k instances; the
  139/1024 certificate `cert73.py` over 386 intervals) and `referee/scripts74/` (re-run of cert46; the round-12 tests). They keep the
  referees' working paths: `/home/claude/review73/work/` and `/home/claude/arch/review73/work/` are `referee/scripts73/`,
  `/home/claude/review74/work/` is `referee/scripts74/`, and `/home/claude/review71/work/` is Addendum 45's `referee/scripts71/`.
  The `g3best_*.json` and `c5best_*.json` inputs of `scripts74/{t5,tE,tY,climb5}.py` are not included. `scripts74/cert46.py` and
  `lptab.py` are our scripts, re-run by the referee.

## 9. Not claimed, and corrections to the Fable texts

- The constant 1/8, (Z″), the pure O(n) form and Ξ = O(V) remain open.
- Fable round 11's E_Σ has the opposite sign convention (fixed by test in batch 73; only |E_Σ| matters).
- Round 11's remark that its Γ-form gives x ≤ b + b²/V² was a misreading: its "μ_j" there is a crossing count of K, so the Γ-form
  reads x ≤ a + m², which does not help (batch 73).
- Round 12's merged Theorem E and its corollary have a gap (batch 74, §2 of its report), and round 12's "doubly blocked" test is
  correct only in its regime I; in general it must be ±p_i ∈ cone(c, c′).

## 10. Literature

Theorem 46.2 is Lemma 45.4 cut along a sphere. The literature check made for Addendum 45 (P586, in that folder's `referee/`) found
neither Lemma 45.4 nor any bound on lk(H, −H) by crossing counts with spheres through the edges. No separate check was made for the
shadow-term form. The constant improves 23/168; we know of no other bound below 1/4 apart from this series (3/20, 9/64, 23/168).

## 11. Reviews and attribution

| Review | Scope | Verdict |
|---|---|---|
| Batch 73 (cold, own code) | Fable round 11: Lemma 46.1, Theorem T (Γ-form, not used) and Theorem 46.2, Corollary 46.3; translation; the 139/1024 row and certificate | PROVED, no gap |
| Batch 74 (cold; own code for round 12, hand check and re-run of ours for 46.4–46.6) | Lemma 46.4, Theorem 46.5, Theorem 46.6, cert46; Fable round 12 | balancing step PROVED; round-12 merge has a gap (not used) |
| Batch 81 (write-up review) | this README, code, logs (all re-run byte for byte), the fixed-V claim, banner and update notes | CONFIRMED WITH FIXES (13 fixes, applied) |

Attribution:
- **Claude Fable 5.2:** Lemma 46.1, Theorem 46.2 and Corollary 46.3 (round 11).
- **The batch-73 referee:** the translation into the half-polygon setting, the sign of E_Σ, the row |x₂| ≤ 2b + 12b²/V², the constant
  139/1024 and its certificate, and the suggestion to balance the parities.
- **Claude Opus:** Lemma 46.4, Theorem 46.5 and its explicit constants, cert46 and the constant (497 − 5√265)/3072.
- **The batch-74 referee:** the hand re-derivation of every constant and the re-run of the certificate.

Fable's names: Lemma S0 = Lemma 46.1, Theorem S = Theorem 46.2, S-b = Corollary 46.3.

## 12. Files

| Path | Content |
|---|---|
| `code/cert46.py` | the exact LP certificate (§6). Run `python3 -I cert46.py` from `code/` |
| `code/g1.py` | the exact checks (§8) |
| `code/lptab.py` | the constant as a function of the row (§6) |
| `code/lib/` | imported primitives (batches 67–73 referees) |
| `logs/` | outputs of the three scripts |
| `referee/REPORT-batch73.md`, `REPORT-batch74.md` | the cold reviews |
| `referee/REPORT-batch81-writeup.md` | the write-up review |
| `referee/scripts73/`, `scripts74/` | the referees' code and logs |
| `SHA256SUMS` | checksums of every file |
