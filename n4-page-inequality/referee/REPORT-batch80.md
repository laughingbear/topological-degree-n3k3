# Batch 80 cold review: the Fable write-up (§3, §7) and computations B1–B6 (2026-12-20)

All reviewer code is in `/home/claude/review80/rev/` and the logs are in `rev/runs/`. No provided file was modified.

**Independence.** The new exact-integer library `rev/rq.py` was written from scratch for this batch. It provides:
- determinants;
- the arc–triangle crossing test via the 5-vector kernel;
- cone linking numbers;
- the Lemma Q construction.

Further independent modules:
- `rev/pencil.py`: exact pencil page-cells, with angles sorted by exact 2-D integer comparisons rather than floats. It also holds a full exact cyclic DP over (cell, side).
- `rev/evalsys.py`: an independent evaluation of a page system (x, P, τ±, m). Coherence uses the ray definition, not the sign criterion.

Project code was used only to regenerate the project's instances (r69.rec, r69.randP). The batch-79 reviewer's `omega_rev.py` was used for Ω_page, because no third Ω implementation was written; this is marked where it applies.

## Summary

| Item | Verdict |
|---|---|
| A1 refined Lemma Q | **PROVED** (every step checked; 1,800 exact instances; the oscillation bound is attained) |
| A2 consequence and LP | Inequality **PROVED**. **No κ gain**: the LP stays at 0.1352875. The refined row alone gives κ = 0.13613 |
| A3 band-system duality | **PROVED** (standard; H₁(∪S_k) = 0 checked) |
| A4 flip lemma | **PROVED** (reviewer's own proof of the |y_a − y_b| ≤ 1 step). §3.3 "obstruction": **GAP** (informal remark, not a theorem) |
| A5 tree-certificate sufficiency | **PROVED** |
| A6 coherence ⟺ b_{k−1} = a_k | **PROVED** (reviewer's own 3-line proof; 3,767/3,767 plus every system in this batch) |
| A7 lune construction; window lower bound | **PROVED** (the bowtie remark is unproved and unused); 3.7 is trivial from F1 |
| A8 general-m dual difference | **PROVED / CONFIRMED**: lk(H′,W_g⁻) − lk(H′,W_g⁺) = Σ_{k incoherent} lk(H′, (−v_k, g_k, v_k, −g_k)). 500/500 systems, m = 0…10 |
| A9 §4 false list | Correct in substance. Three wording fixes; one row is "argument withdrawn", not "false" |
| B1 dual2 identities | **CONFIRMED** (independent code, all m) |
| B2 gen.py | **CONFIRMED WITH FIXES**: the incremental score is correct, but the search is suboptimal on 21/63 polygons. The exact maximum is **−1**, not −2 |
| B3 DP | Cell claim **CONFIRMED** (proof below; 0/3,456 constancy failures). DP over sides is exact. **The cell search is NOT exact**: 6 logged values are too high by 1–3. Replace it with the 4-state exact DP |
| B4 (P₂) counterexample | **CONFIRMED** fully independently (x = 8, ΣP = 5, τ⁻ = 1, m = 1, generic). **New:** a fully coherent (m = 0) violation |
| B5 ex18 numbers | **CONFIRMED** (Ω_page = 3 via omega_rev, stable at M = 10¹², 10¹⁵) |
| B6 climbs | Code **CONFIRMED WITH FIXES** (it uses the heuristic G). All logged best instances re-verified exactly; hcT18 exact G = 1 where 2 was logged; omc18 Ω_page = 12 or 11 depending on page ties |

---

## Part A

### A1 (§7 refined Lemma Q): PROVED
The round-10 construction was reconstructed from the round-12 brief (lp/w46/P587 §2) and from the batch-71 implementation `/home/claude/w15/lib/qlib.py`. In that construction:
- γ_j is the short arc of C_j from v_j to whichever of ±(C_j ∩ S_0) is reached without passing ±z_j (z_j = S_{j−1}∩S_j∩S_{j+1}). Exactly one direction qualifies.
- g_j is the short arc of G_j unless h_j ∩ S_0 lies on it, in which case the long arc is taken.

So batch 71 already used Fable's Step 1.

**Step 1 (may g_j be the shorter arc?). Yes.** On S_j, ∂Q_j consists of h_j, γ_j, γ_{j+1} and g_j.
- γ_j and γ_{j+1} each meet S_0 only at their endpoints, because each stops at its first S_0 point and is shorter than π. So either arc of G_j meets them only at y′_j and y′_{j+1}.
- The long arc contains −y′_j and −y′_{j+1}, but neither lies on γ_j or γ_{j+1}.
- h_j ∩ G_j ⊂ h_j ∩ S_0.

So the only constraint on g_j is to avoid h_j ∩ S_0. When h_j misses S_0, both arcs give a simple ∂Q_j, and at most β₀(H) arcs are long.

**Step 2 (oscillation).**
- On a circle, antipodal pairs interleave, so an arc shorter than π meets a generic great circle Λ ⊂ S_0 at most once; any arc meets it at most twice.
- Y·Λ = 0, and w(y′) − w(y) = ±Y·α. So the oscillation is at most ½#(Y∩Λ) ≤ ½(n + β₀).
- Λ through y and y′ is unique, but y and y′ may be moved inside their faces (w is locally constant), so genericity is harmless.

**Step 3.** Σι_p = 0, so subtracting min w (or max w) gives |Y₀·K| ≤ ω·c₀/2. Correct.

**Exact tests** (`rev/a1_test.py`; independent construction plus identity):

| Check | Seed 1 (300 instances, n = 4–12) | Seed 2 (1,500 instances) |
|---|---|---|
| lk(H,K) = ΣQ_j·K + Y₀·K | 0 failures | 0 failures |
| |Q_j·K| ≤ ½c_j | 0 failures | 0 failures |
| 4|Y₀·K| ≤ (n+β₀)c₀ | 0 failures | 0 failures |
| Oscillation of w over S_0 (60 sampled points plus K's crossings) ≤ ½(n + #long arcs) | 0 failures; ratio max = **1.0** (attained) | 0 failures; ratio max = **1.0** (attained) |

Adversarial climbs (`rev/a1_climb.py`, modes y0, osc and lkneg; logs in `runs/`) found a best margin of 0 (equality) and no violation. This is weak evidence beyond the proof, because n is small.

### A2: inequality PROVED; no gain in κ
The derivation of |x(H)| ≤ ½Σβ_j + ¼(n + β_min)β_min + O(n) ≤ ¾Σβ_j + ¼β_min² + O(n) is correct. It uses c₀(K), β₀(H) ≤ β_m + 3 and nβ_min ≤ Σβ_j. The general-K averaged form is also correct, with c₀(K) = c_m(K) exactly for K generic.

**Through the A46 setting** (tilt of the best plane P_{j*}; both halves cross it ≤ μ_min + 3 times; μ_min ≤ 2b/V):
- Per half: ¼(V/2 + μ_min)μ_min.
- So x₂ ≤ Σμ_j + (V/4)μ_min + ½μ_min² ≤ **2.5b + 2b²/V²**, giving x ≤ V²/4 + ¾b + b²/V².
- Fable wrote 2b²/V². That is a factor-2 slip in the harmless direction.

**LP** (`rev/lp_refQ.py`, lp71.build + twoxa, b grid 2,801 points; κ is the LP maximum of x/V² divided by 2):

| Row(s) | κ |
|---|---|
| A46 row (2b + 6b²) | 0.1352875 (reproduces (497 − 5√265)/3072) |
| Refined row alone, 2.5b + 2b² | 0.1361328 |
| Fable's 2.5b + 4b² | 0.13625 |
| min(A46, refined) | **0.1352875 (no change)** |
| One half Theorem S, one half refined | 0.1352875 |

**Why there can be no gain.** The refined per-half term (V/8)μ + ¼μ² beats Theorem S's ¾μ² only when μ_min > V/4, i.e. b > V²/8. There L1 already gives x ≤ 0.2396V² (LP at b = 1/8 gives κ = 0.1198). The LP maximum is at b ≈ 0.034V². Fable's "no gain" is right, for a structural reason: the linear coefficient C rises to 2.5.

### A3 (§3.1 duality): PROVED
- **H₁(∪S_k) = 0.** By Mayer–Vietoris, adding S_k to the union X meets it in the connected graph ∪_l (S_k ∩ S_l). So a(H) bounds an integer chain.
- **Chains differ by potentials.** Two chains differ by a 2-cycle, which is δF for F on chambers because H₂(S³) = 0.
- **Feasibility.** Band constraints are difference constraints, so the band is feasible iff there is no negative cycle. A cycle of chambers sums the base chain to I(γ, Z₀) = lk(γ, ∂Z₀).
- **Precision fix.** "Closed cell-path" should read: a closed curve crossing ∪S_k transversally in sub-face interiors. The −h_k split sub-faces separate the same two chambers, with the jump carried by Z₀.

Whether the stage 1–4 review examined this proof cannot be determined from these files. It stands now.

### A4 (§3.2 flip lemma): PROVED
Fable's "|y_a − y_b| ≤ 1 via two persisting facets" was checked in detail.
- **Local setup.** Near p, the base chain is a local 2-cycle (no −h_j near p), so it is locally δF₀ and can be absorbed. Each sphere has a constant two-valued band {l_a, l_a+1} near p (no window side near p).
- **Orientation.** Orient so that τ′ = (+,+,+,+). Then y_a = F(O_a) + l_a + 1, where O_a is the cell across face a.
- **The bound.** Through O_ab (exists: only −τ′ is missing after the flip), y_a − y_b = [F(O_a) − F(O_ab) − l_b] − [F(O_b) − F(O_ab) − l_a] ∈ {0,1} − {0,1}. So |y_a − y_b| ≤ 1, the range is ≤ 1, and min y works.
- **No other facet changes.** On each plane, only the small triangle flips; the six other regions separate the same pairs of cells. So no new constraints arise except τ′'s four facets.
- **Cell count.** 15 cells before and after the flip, 14 at the moment of it. "15 local cells" is fine.

**§3.3 (homotopy obstruction): GAP.** It is an informal observation with no precise statement or proof. Treat it as a remark.

### A5 (§3.4 tree certificates): PROVED
- With consistently oriented fans, every diagonal arc appears in ∂_a and ∂_b with opposite orientation, and every side arc on G_{k+1} cancels between ∂_k and ∂_{k+1}. So Σ∂_k = Σ(−h_k) = a(H).
- Every arc used lies in S_k, and the triangle points lie on the relevant circles.
- A simple ∂_k has a two-valued winding function; shifting it to {−1, 0} costs nothing, since constants × [S_k] are boundaryless.
- So Σw_k[S_k] is a V0 chain.

### A6 (§3.5 coherence criterion): PROVED
Reviewer's proof. Let u ∈ G_k, u ≠ ±v_k.
- On S_k: t_k(u) = det(v_k,u,v_{k+1},v_{k−1}) / D_k(v_{k−1}) (take Z = v_{k−1} ∉ S_k).
- On S_{k−1}: t_{k−1}(u) = det(v_{k−1},u,v_k,v_{k+1}) / D_{k−1}(v_{k+1}).
- The two numerators are equal, since (A,B,C,D) → (C,B,D,A) is a 3-cycle.
- So sgn t_k(u) = a_k·s and sgn t_{k−1}(u) = b_{k−1}·s. Coherent (same half-circle) ⟺ a_k = b_{k−1}.

The corollaries are immediate: τ⁻ = τ⁺ = ½ #sign changes of (a_k) when fully coherent, and a page flip negates (a_k, b_k) and toggles coherence at k and k+1.

Exact check (`rev/a6.py`): 3,767/3,767 vertices, plus every system evaluated in B1–B6 (`crit_ok` always true).

### A7: PROVED (main statement)
**§3.6 lune construction.**
- Simplicity ⟺ the halves of G_k and G_{k+1} contain different points of ±g_k. Each half-circle from v to −v holds exactly one of ±g_k, and the other arcs meet only at ±v_k, ±v_{k+1}.
- Telescoping gives H − a(H) = Σ∂R_k.
- Since lk(−H′, H) = x and lk(−H′, −H) = SL, the γ = −H′ case bounds x − SL only, as stated.
- The bowtie statement is unproved but unused.

**§3.7 window-cost lower bound.** Immediate from F1. The non-tightness (5 vs 11) was confirmed in batch 79.

### A8 (general m): PROVED and CONFIRMED
The proof is chain algebra. At an incoherent k, g_{k−1} and g_k lie on opposite half-circles of G_k, so (g_{k−1}→−v_k→g_k) − (g_{k−1}→v_k→g_k) is the full circle G_k, oriented (−v_k, g_k, v_k, −g_k).

General form:
- lk(H′,W_g⁻) − lk(H′,W_g⁺) = Σ_{k incoherent} lk(H′, (−v_k, g_k, v_k, −g_k)).
- The plain short-arc W_g equals one of W_g⁻ or W_g⁺ when m ≤ 1, and in general it is a per-vertex mix.

`rev/b1.py`, 500 random page systems with m = 0…10 (m = 1 in only 5 of them):
- x − Σσ_k(−g_k) = lk(H′,W_g⁻): 500/500, both via H's crossings and via I(H′, Θ_k).
- SL − B = lk(H′,W_g⁺): 500/500.
- General-m difference: 500/500.
- Plain W_g is one of the two: fails in 129 of the m ≥ 2 systems, as expected.

### A9 (§4 false list): substance correct, with fixes
- **"Pure ¾ corollary" is not FALSE; its argument was withdrawn.** No counterexample to |lk(γ,H)| ≤ ¾Σ#(γ∩S_k) is given. Move it to "unproved".
- **"Exact page band infeasible ... (x − Σmin P = 23 > n)": the reason is mis-stated.** Feasibility of the page band would give x ≤ ΣP + τ⁻ = 1 + 18 = 19 < 24. That inequality is the actual obstruction; "23 > n" alone proves nothing.
- **(R₀) "held on the first 59 instances"**: the logs hold 47 (batch-79 C2).
- **(P₂) row** confirmed (B4). Add the m = 0 violation (B4 below): (P₂) fails even for fully coherent systems.
- **Confirmed rows:** "A⁻ ≤ sign changes" (A⁻ = 7 vs 4 sign changes in the full word; recomputed) and "x ≤ ΣP + m" (violated by 6; exact noTau = −6 on both polygons).
- **Not re-verified here (data-only rows):** L1, convex certificates, parity, greedy ear removal, n = 4 iff, extreme solutions.

---

## Part B

### B1: CONFIRMED (see A8)
The independent construction uses g_k = S_{k−1}∩S_k∩S_{k+1} on the S_k⁺ side, H′ = Mv_k + v_{k−1} + v_{k+1} with M = 10⁹, and its own lk. All three identities are exact in every system.

### B2 gen.py: CONFIRMED WITH FIXES
**Code.** The incremental score is correct. A change at tip k affects only P_k, τ_k and coherence at k and k+1. The "base" term stays valid after an accepted move within the j-loop.

**The search is not exhaustive.** The objective x − ΣP − τ⁻ − m equals −G, which the exact DP computes (B3). Against the exact values:
- 21/63 polygons were under-estimated (best_W_18: −5 vs exact −3; best_W_24: −5 vs −3; appB: −18 vs −16; rand10#11: −2 vs −1; …).
- **The exact maximum over the 63 is −1** (rand10#11, rand8#35), not −2.
- The conclusion "no violation in these 63" stands.

### B3 DP: claim CONFIRMED; the cell search is NOT exact
**Cell claim, with proof.** For S in the pencil of C_k:
- h_l's crossing status changes only when S passes v_l or v_{l+1}.
- A crossing point changes page only if h_l meets C_k, which is non-generic.
- a_k and b_k change only at v_{k−1} and v_{k+2}, which are among the critical spheres.

So P_k, a_k and b_k are constant on the 2(n−2) page-cells. Exact test: 0/3,456 mismatches at 3 random interior points per cell (W_18 and T5_18_7615).

**DP over sides.** Correct.

**The search over cells is not exact.** `G()` does coordinate descent over cells. The whole problem is exactly solvable by a cyclic DP with 4 states (a, b) per tip: the unary cost is the minimum over cells of P + τ-term, and the pairwise cost is β·[b_{k−1} ≠ a_k]. See `rev/pencil.py::exact_G`.

**Exact versus logged values** (`runs/b3_named.log`, `b3_rand.log`, `b3_rand30.log`):

| Polygon | Logged | Exact |
|---|---|---|
| best_W_18 (P₂) | 4 | **3** (system m = 0, ΣP = 18, τ⁻ = 9, verified by evalsys) |
| best_W_24 (P₂) | 4 | 3 |
| best_W_24 (β = ½) | 3 | 2.5 |
| T5_18_7612 (noTau) | 6 | 3 |
| T5_22 (noTau) | 4 | 2 |
| N_18 (noTau) | 5 | 3 |
| appB (noTau) | 2 | 1 |

All other values agree, including all records and all 40 random polygons. The quoted figures stand:
- min G (P₂) = 1 overall (rand10#11);
- β = ½ variant minimum 1;
- noTau −6 on both n = 18, x = 24 polygons.

Naming: the β = ½ variant is m/2, not ⌈m/2⌉.

### B4 (P₂) counterexample: CONFIRMED
`rev/b4.py`, fully independent:
- **Genericity:** 0 zero minors among the 36 vertices and apexes; D_k(v_l) ≠ 0 for all k, l; no crossing with t = 0.
- **x = 8** for 4 different perturbations and apexes.
- **P** = [0,1,0,0,0,1,0,1,0,0,0,0,0,0,0,1,0,1], so **ΣP = 5**.
- **τ⁻ = 1, τ⁺ = 2.**
- **m = 1** (incoherent at vertex 3, by the ray definition), and the criterion agrees.
- The word matches the write-up. x − ΣP − τ⁻ − m = **1**.

**New finding.** The exact optimum on the hcW18 violator (a different H) is a fully coherent page system: x = 8, ΣP = 6, τ⁻ = 1, m = 0, gap +1.
- (P₂) therefore fails at m = 0.
- **The coherent-page inequality x ≤ ΣP + τ⁻ + 1 is tight (gap 0).** Batch 79 reported its worst gap as −2.
- Ω_page there is 2 (omega_rev).
- Saved, generic (0 zero minors after a page-preserving shift q → 3q + λv_k + μv_{k+1}): `rev/P2_violation_coherent_n18.json`.

### B5 ex18: CONFIRMED
`rev/b5.py`:
- Σ_kσ_k(o) = 8 for 3 common apexes.
- Per-tip totals [S⁺ι⁺, S⁺ι⁻, S⁻ι⁺, S⁻ι⁻] = [21, 5, 23, 40]; the S⁺ι⁻ total equals ΣP.
- Incoherent vertex k₀ = 3; A⁻ = x − Σσ(−g) = lk(H′,W_g⁻) = 7; A⁺ = SL − B = 7; lk(H′,G₃) = 0; s = 4.

Ω_page = 3 with ND = 40, feasible, identical at M = 10¹² and 10¹⁵. This value comes from batch-79's omega_rev, so it is a reproduction, not a third implementation.

### B6 climbs: CONFIRMED WITH FIXES
**Code.**
- hclimb is a correct descent: it accepts g ≤ best, and the "all" variant uses τ⁻ + τ⁺.
- It scores with the heuristic G, which is time-limited and so nondeterministic. Logged G values are upper bounds: violations are reliable, non-violations are not.
- Fix: score with the exact 4-state DP. It is also faster.

**Last three improvements of each log, re-verified exactly** (`rev/b6.py`, `runs/b6_*.out`; exact G recomputed and the argmin system checked from scratch):

| Log | Logged G → exact G |
|---|---|
| hcW18 | −1 → **−1** (x = 8) |
| hcALL18 | 0 → 0 (x = 4; tight, no violation) |
| hcP24 | 4, 3, 2 → 4, 3, 2 |
| hcP30 | 15, 14, 13 → 15, 14, 13 |
| hcR12 | 4, 3, 2 → 4, 3, 2 |
| hcW14 | 9, 8, 7 → 9, 8, 7 |
| hcT18 | 3, **2**, 1 → 3, **1**, 1 (one overestimate) |

**omclimb.** The objective is Ω_page on min-P pages via omega_rev at M = 10¹². The best omc18 instance (x = 16, ΣP = 0, τ⁻ = 18) gives:
- Ω_page = 12 with the logged page seed (4);
- **11** with seed 5, a tie in the min-P pages.

Report it as "11–12 (tie-dependent)". Its F1 lower bound is x − ΣP − τ⁻ = −2, so this Ω is not forced by F1. Ω_page/n ≈ 0.61–0.67 at n = 18.

---

## Do not build on
1. **Refined Lemma Q as a κ improvement.** The LP is unchanged at 0.135288, and the refined row alone is worse (0.13613). This is structural: C = 2.5.
2. **The coherent-page inequality's "worst gap −2".** It is tight (gap 0) on a fully coherent n = 18 system, and (P₂) fails at m = 0.
3. **Logged G values from dp.py, gen.py and hclimb as exact minima.** They are upper bounds; 6 named values and hcT18 are off by 1–3. "max −2" in gen should read −1.
4. **"⌈m/2⌉ variant"**: the code computes m/2.
5. **omc18 Ω_page = 12 as a fixed number**: it is 11–12, depending on ties.
6. **§3.3 homotopy obstruction** as a theorem.
7. **§4's "pure ¾ corollary is false"**: it is unproved, not refuted.
8. From batch 79, still standing: A ≤ τ⁻; Ω_page ≤ m; R₀; Ω_window = 6.

## Safe to build on
- Refined Lemma Q (§7), with the shorter-arc choice of g_j, and its x(H) and general-K consequences (as inequalities).
- Band duality (3.1), the flip lemma (3.2), tree-certificate sufficiency (3.4), the coherence criterion and its corollaries (3.5), the lune construction (3.6, main statement), and the window lower bound (3.7).
- The general-m dual difference (A8), and the B1 identities for all m.
- The (P₂) counterexample (B4) and the new m = 0 violation (`rev/P2_violation_coherent_n18.json`).
- Page-cell constancy. Exact G via `rev/pencil.py::exact_G` (4-state cyclic DP), which should replace dp.G in the final climb re-checks.
- B5 numbers; hcW18 G = −1; hcALL18 G = 0; hcP24/hcP30 values as exact.

## Reviewer files (rev/)
- **Libraries:** rq.py (exact library and Lemma Q), pencil.py (exact cells and DP), evalsys.py.
- **Scripts:**
  - A1/A2: a1_test.py, a1_climb.py, lp_refQ.py
  - A6: a6.py
  - B1/A8: b1.py
  - B3: b3.py, b3arg.py, b3arg_lib.py, b3all.py, b3all2.py
  - B4: b4.py
  - B5: b5.py, b5om.py
  - B6: b6.py
- **Data:** P2_violation_coherent_n18.json, runs/b3_argmin_*.json, runs/b6_viol_hcW18.log.json, runs/omc18_pages_seed*.json.
