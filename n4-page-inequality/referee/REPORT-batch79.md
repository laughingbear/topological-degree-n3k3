# Batch 79 cold review: Fable interactive stages 5–9 and tests P593–P596 (2026-12-20)

All reviewer code is in `/home/claude/review79/rev/` and the run logs are in `rev/runs/`. No provided file was modified.

**Independence.** My geometry is written from scratch in exact integers (`rev/geo.py`): determinants, cone linking number, crossings, φ/ψ/σ/P, and τ⁻. The chain and Ω code (`rev/chain.py`, `rev/omega_rev.py`) uses a different method from omega.py/bf.py:
- **Chambers and 2-faces** are enumerated combinatorially from the vertices of the arrangement (triple- and pair-intersection rays, all sign patterns around each ray). There is no LP and no float, and the counts are asserted to equal the generic formulas 2Σ_{i≤3}C(n−1,i) and 2Σ_{i≤2}C(n−2,i).
- **Interior points** are exact positive combinations of incident rays.
- **The −h_k split** uses the exact rational crossing points of −h_k with the S_j.
- **The base chain** is a cone from a different random point.
- **The optimisation** is a MILP with integrality enforced (scipy `milp`), not an LP plus TU.

Project code was imported only to regenerate the project's instances and page choices (r69.rec/randP, memb.min_apexes_small, page.min_page, coh.systems), and for the explicit side-by-side checks.

**Self-checks of my chain** (every instance run):
- I(H′, Z) := Σ_k Σ_{H′∩S_k} Z·ι = x(H) exactly;
- Σ Z·ι over 3 random closed 5-gons C equals lk(C, −H) (0 failures);
- across −h_k, Z(t>0) − Z(t<0) = −1 in every instance, i.e. R_k = {Z = −1} sits on the S_k⁺ side;
- no adjacent edge h′_{k±1} ever crosses S_k, and #(own crossings with ι = −1) = τ⁻ always.

## Summary

| Item | Verdict |
|---|---|
| F1 roof inequality | **PROVED** (conditional on a V0 chain existing for the instance); sign conventions confirmed numerically |
| F2 (R) ⇒ (P) ⇒ (L\*\*) | **PROVED** |
| F3 corner calculus | **PROVED** (local); confirmed on 480 vertices of LP chains |
| F4 dual-polygon identity | **PROVED** (coherence is exactly what is needed); exact on 396/396 fully coherent systems |
| F5 A = SL − B, hinge identity | Both identities **PROVED** (formal chain identities), exact numerically. Own-edge side formula 1136/1136 |
| C1 omega.py objective, normalisation, location | **CONFIRMED WITH FIXES** (pushoff M = 10⁶ too coarse in 4/16 minimising-apex instances; affects ND, not Ω) |
| C2 Ω_min = 0 everywhere | **CONFIRMED** (42/42 logged instances reproduced exactly; 103 instances in all). Caveats: 20/47 logged instances have ND = 0; logs hold 47, not 59, instances |
| C3 R₀ refuted | **CONFIRMED**; L = 10⁶ is not yet the limit. The converged value (L ≥ 10⁹) is Ω_window_min = 11 ≥ 5, matching Fable's prediction |
| C4 Ω_page on minimising pages; dropped chambers | **CONFIRMED WITH FIXES**: dropping was legitimate on the case checked; n = 24 value depends on page ties (0–2) |
| C5 coherent inequality x − ΣP − τ⁻ ≤ 1 | **CONFIRMED** (independent code and adversarial climb; worst gap −2/−3) |
| C6 "Ω_page ≤ #incoherent" false | **CONFIRMED** exactly (2, 3 on best_W_18; 2, 3 on best_T5_18_7615) |
| C7 identities exact; A ≤ τ⁻ on fully coherent | Identities **CONFIRMED**. **"A ≤ τ⁻" is REFUTED**: it is an artifact of using minimising pages |

---

## Part I

### F1: PROVED (given a V0 chain)

**Conventions used.**
- S_k is oriented by N_k, N_k·y = D_k(y) = det(v_k, q_k, v_{k+1}, y), so ι is the intersection sign.
- The 2-chain convention matches the brief's linking formula: the triangle (a, b, c) with ∂ = a→b→c carries normal det(a, b, c, ·), and I(C, Z) = lk(C, ∂Z).
- Then −Δ_k is *positively* oriented (det(−v_k, −v_{k+1}, −q_k, y) = D_k(y)), consistent with σ_k = Σ_{−Δ} ι.
- A chain with ∂Z = −H therefore has Z(S⁻ side) − Z(S⁺ side) = +1 across −h_k.
- So with bands {−1, 0} the −1 facet is forced onto the S_k⁺ side. Fable's "normalisation" is automatic, not a choice: it is fixed by the page of q_k. Measured jump = −1 in every instance.
- Note: V0 is therefore page-dependent. Flipping q_k's page turns {−1, 0} into {0, 1} in the old orientation.

**The proof, step by step.**
- **x = Σ_k I(H′, Z_k) = Σ_k [N⁻(R_k) − N⁺(R_k)].** These counts are over H′'s crossings, which matters: H's own crossing points lie on S_l ∩ S_k, i.e. on sub-face boundaries. Reply 2's wording "crossings of H … in R_k ∩ W_k" must read H′.
- **τ⁻ comes only from the own edge h′_k.** With v′ = Mv_k + v_{k−1} + v_{k+1}, D_k(v′_k) = D_k(v_{k−1}) and D_k(v′_{k+1}) = D_k(v_{k+2}). So h′_{k±1} never cross S_k, h′_k crosses iff these two signs differ, and ι = sgn D_k(v_{k+2}). This gives at most one crossing per tip, and τ⁻ = #{D_k(v_{k−1}) > 0 > D_k(v_{k+2})} ≤ n, exactly memb.tau_minus.
- **Non-adjacent edges.** Their ι and W-membership are those of H once η is small. So N⁻(R_k ∖ W_k) ≤ N⁻(S_k ∖ W_k) ≤ φ_k = N⁻(S ∖ −Δ) + N⁺(−Δ).
- **Numerical check.** On every instance I checked x ≤ ΣN⁻(S∖W) + τ⁻ + Ω ≤ Σφ + τ⁻ + Ω and I(H′, Z) = x.

### F2: PROVED
- **(R) ⇒ (P).** Fix the page sphere and let q_k → an interior point of −h_k inside it (q = w − L(v_k + v_{k+1})). Then −q_k → a point of h_k from S⁻, and W_k = −Δ_k(q_k) tends to the open hemisphere S_k⁻: its two apex sides tend to C_k ∖ (−h_k).
  - For q close enough (the crossings are finitely many and off C_k), N⁻(S ∖ W) = N⁻(S⁺) = #(ε = +1 on S⁺) = P_k, since ε = −ι on S⁺.
  - The arrangement does not move, and τ⁻ ≤ n. So x ≤ ΣP_k + (c + 1)n.
  - Checked: on best_W_18 ΣN⁻(S∖W) → 1 = ΣP at L ≥ 10⁹ (19, 17, 6, 1 at L = 10², 10⁴, 10⁶, 10⁹).
- **(P) ⇒ (L\*\*).** Use the page of q_k: φ_k = P_k + R_k with R_k ≥ 0.
- **(P) for all pages ⟺ x ≤ Σ_k min_page P_k + c′n**, because pages are chosen independently per tip. So (P) is the §4 page-minimum statement, which needs c′ > 0: 24 − 1 = 23 at n = 18.
- **Caveat.** The implication is one-way. "The triangle adds nothing" is true in the sense that (P) alone already gives (L\*\*); (P) ⇒ (R) is not claimed and not shown.

### F3: PROVED (local), confirmed
- Near −v_k on S_k only three rays matter: −h_k and the two rays of G_k. No other S_j passes through −v_k generically.
- With bands {−1, 0} and the −1 on the S⁺ side, the sector between Z₊ and Z₋ (containing the continuation of C_k) is −1 (fold on Z₋, reflex) or 0 (fold on Z₊, small). The same holds on S_{k−1} at its end vertex.
- Cancellation along G_k forces both chains to fold on the same ray. So:
  - at an incoherent vertex, *exactly one* of the two corners is reflex;
  - at a coherent vertex, 0 or 2 are reflex.
- **Test** (`rev/f3check.py`, 60 instances, n = 6–10, arbitrary V0 optima, coherence by my own G_k test): incoherent → exactly one reflex in 248/248; coherent → 0 reflex in 147 cases and 2 in 85, never 1.
- Remark: "every corner can be small" at a coherent vertex is an existence statement. LP chains often use the double-reflex option.

### F4: PROVED
- Σ_k ∂Θ_k = a(H) + Σ_k (g_k → −v_k → g_{k−1}) on G_k.
- In a coherent system, g_{k−1} (the S_{k−1}⁺ triple point) and g_k lie on the same half-circle of G_k from −v_k to v_k, so the detour equals the short arc [g_k, g_{k−1}] as a chain. Hence a(H) = ΣΘ-boundaries + W_g, and x = Σ I(H′, Θ_k) + lk(H′, W_g).
- **I(H′, Θ_k) = σ_k(−g_k) exactly.**
  - Θ_k = −Δ_k(−g_k) lies in S⁺ of the original page.
  - h′_{k±1} miss S_k.
  - The own crossing is near h_k, which is not in the closed cone of (−v_k, −v_{k+1}, g_k).
  - Checked on 1680/1680 tips (`rev/f5check.py`); own-edge hits in Θ_k: 0.
- σ_k(−g_k) ≤ #(+ in Θ_k) ≤ P_k is trivial.
- Without coherence the identity fails, as expected. My data: exact in only 18/156 (named) and 120/250 (random) one-incoherent systems.

### F5: both identities PROVED (formal)
- **A = SL − B.** The same telescoping with v_k in place of −v_k gives H = ΣΘ*-boundaries + W_g. Θ*_k = (v_k, v_{k+1}, g_k) has normal −t_g·D_k, so its crossings count with −ι. This is Fable's sign.
  - **Own-edge formula.** The crossing of h′_k is in Θ*_k iff the t-coordinate of |D_k(v_{k+2})|v_{k−1} + |D_k(v_{k−1})|v_{k+2} is positive. Verified 1136/1136, and B_own and B_nonadj both match their predicted decompositions in 160/160 systems.
- **2A = ΣI(H′, t_k) + lk(H′, W_skip).** This holds for any W_g (pure algebra: Σ∂t_k = 2W_g − W_skip). It held on all 802 systems, coherent or not.
- **Content.** The identities are right, but the hoped-for inequality A ≤ τ⁻ + 1 is false (see C7). The slack s is needed.

---

## Part II

### C1: CONFIRMED WITH FIXES
- **Objective.** The objective in omega.py is exactly Fable's Ω: non-adjacent H′ crossings with ι = −1 inside W (α, β, t < 0), weight −g = [g = −1].
- **Normalisation.** g_f = −1 is the right normalisation: the bf orientation is N_k, and the −1 lands on S⁺ automatically.
- **Sub-face location.** Location (sign vector plus t-split by −h_k) agrees with mine on all compared instances.
  - Fragility, not a bug: omega.locate only tries ts ∈ {0, −1}. That is correct only because every designated crossing has t < 0.
- **Integrality.** My MILP gives the same optimum values as their LP on every instance.
- **Bug (minor): the pushoff M = 10⁶ is not always "small".** The 4 cases are rand10:min s5, rand12:min s0 and s3, and rand14:min s2 (`rev/dbg_mis.py`). There, one designated crossing's *W-membership* differs between M = 10⁶ and M ≥ 10¹² (stable from 10¹² to 10²⁴). The cause is that min_apexes_small places the W side extremely close to a crossing.
  - Consequence: ND is under-counted by 1 in those 4 logs. Ω_min stays 0.
  - Fix: decide W-membership (and ι) from H's exact crossing point, and use H′ only for the S_l-side, or use M ≥ 10¹².
  - In my C3/C4/C6 runs, no non-adjacent location changed between M = 10⁶ and 10¹².

### C2: CONFIRMED (with caveats)
- My code reproduces x, ND, Ω_min, τ⁻ and Σφ **exactly on all 42 logged instances** I regenerated (batchA recrand, batchC L1-cex, batchD minimising apexes), plus F_rand15, F_rec15, F_best_T5_14, F_best_T5_18_7615 and appB.
- **F_rand15:** ND = 20, Ω_min = 0, Ω_max = 20. **appB:** 24,482 sub-faces (= Fable's number), ND = 1, Ω_min = 0, τ⁻ = 30.
- Over 103 instances of my own runs (including 60 fresh random n = 6–9), Ω_min = 0 always and F1's bound always holds. ND > 0 in 58 of them, and Ω_max = ND in 43 of those 58.
- **Caveats.**
  - The logs contain 47 instances, not 59.
  - 20 of the 47 have ND = 0, where Ω_min = 0 is automatic. In particular all 12 batchA record/random-apex runs have ND = 0, so they are not evidence.

### C3: CONFIRMED; the project's L is not the limit
- Using the project's exact page choices (rng stream replicated), my code reproduces w18.log exactly:

  | L | ΣN⁻(S∖W) | ND | Ω_window_min |
  |---|---|---|---|
  | 10² | 19 | 0 | 0 |
  | 10⁴ | 17 | 2 | 0 |
  | 10⁶ | 6 | 13 | 6 |

- **At L = 10⁶ the window has not converged.** At L = 10⁹ and 10¹²: ΣN⁻(S∖W) = ΣP = 1, ND = 18, the lower bound is x − ΣP − τ⁻ = 24 − 1 − 18 = 5, and **Ω_window_min = 11** (Ω_max = 18). The same holds with my own exact pages (scaled apexes): 11, or 10 for other tied minimising pages.
- This confirms Fable's prediction Ω_min ≥ 5, and the window limit equals the page LP value (11, ND 18). R₀ (Ω_min = 0 always) is dead.

### C4: CONFIRMED WITH FIXES
- **Ω_page reproduced exactly with the project's pages:**
  - n = 18: 11 (some seeds 10; lower bound 5);
  - n = 14: 12 (bound 4) for all 5 seeds;
  - n = 10: 0.
- **n = 24 depends on which tied minimising pages are chosen.** Seeds 1–5 of page_run give Ω_page = 2, 1, 2, 2, 0; my own pages give 2 or 0. The project's own code at seed 1 gives 2 (ND 58, τ⁻ 8, 13 incoherent; `rev/runs/their24.log`). The CLAIMS figure "0 (bound −4, incoherent 11)" corresponds to another tie choice. Report it as "0–2 depending on tie-breaking". It is irrelevant to the bound there, since x − ΣP − τ⁻ < 0.
- **Dropped chambers: legitimate on the case checked** (`rev/runs/drop24.log`).
  - bf.build found 4100 sign vectors. The 4 dropped have LP margin −0.0 and are **not** chambers.
  - The kept 4096 coincide exactly with my combinatorial enumeration, which equals 2Σ_{i≤3}C(23,i) = 4096.
  - The 4 come from facet-LP false positives (eps = 1e-9) during the BFS.
  - The code's rule (drop only if margin ≤ 1e-12) could in principle drop a real thin chamber. Add an assertion that the kept count equals the generic formula.
- exactpt/exactface: I read the code and it is logically sound (an active-set rational solve, verified exactly before returning). My independent results agree with the runs that used them.

### C5: CONFIRMED
- **Coherence definition.** coh_vertex matches Fable's "Z₊ for S_k and Z₊ for S_{k−1} are the same ray of G_k".
  - g = ker(N_k, N_{k−1}, v_k) is a point of G_k off ±v_k. Equal t-signs in S_k and S_{k−1} mean the same half-circle.
  - My implementation (a random point of G_k) gives the same classification on every system compared.
- **Coherent inequality.** On 802 systems (23 named polygons and 60 random, minimising and random pages), max (x − ΣP − τ⁻) = −2. Adversarial climbs over sphere cells (`rev/c5climb.py`, 120 s each) reached −3 (best_W_18), −4 (best_T5_18_7615), −16 (appB) and −48 (rec15). Nothing approaches +1.

### C6: CONFIRMED
Coherent systems built as in cohlp.py (and by my own construction, with identical results), 0 incoherent vertices:

| Polygon | Ω_page (systems a / b) | ND |
|---|---|---|
| best_W_18 | 2 / 3 | 8 / 10 |
| best_T5_18_7615 | 2 / 3 | 9 / 9 |
| best_W_14 | 0 / 0 | — |

So "Ω_page ≤ #incoherent" is false. It does not threaten the coherent inequality, since those gaps are −5, −3 and −4.

### C7: identities CONFIRMED; "A ≤ τ⁻" REFUTED as a general statement
- **Side-by-side.** On identical systems, my measure() and dual.measure agree on A, A_ident, SL, B, ΣI(t_k), lk(W_skip) and s in 64/64 comparisons (`rev/xcheck_dual.py`). The g_k sign (t > 0 in S_k), the lk_fan/arc_meets_tri conventions, and the compatibility of x (perturbed −H) with lk(H′, ·) are all consistent.
- **Fully coherent systems (396).** A = A_ident = SL − B and the hinge identity are exact in 396/396.
- **But A ≤ τ⁻ holds only on the minimising-page systems** (82 of them; A − τ⁻ ∈ [−16, −1]). With random pages, among 142 fully coherent systems of named polygons, **56 have A > τ⁻ and 55 have A > τ⁻ + 1**:
  - records rec11–rec25 (A − τ⁻ up to **72** on rec25: x = 132, A = 84, τ⁻ = 12, s = 215);
  - best_T5_22 (A = 5, τ⁻ = 1);
  - best_W_24 (A = 5, τ⁻ = 2);
  - best_W_18 (A = 6, τ⁻ = 5);
  - one random 16-gon (A = 5, τ⁻ = 4).
- Saved, re-verified counterexamples (H, q and all numbers): `rev/A_gt_tau_cex.json` (best_T5_22: A − τ⁻ = 4; rec11: up to 7).
- In all of these A ≤ τ⁻ + 1 + s holds with large slack: max (A − τ⁻ − 1 − s) = −4.
- **Answer to Fable's question 1:** the target is only the slack version A ≤ τ⁻ + 1 + s. The dual polygon alone is not enough. Since (P) must hold for all page choices, the proof must use s. SL − B_nonadj − τ⁻ ranges up to 84 on random-page record systems, so SL is not controlled by the transits either.

## Bugs found
1. omega.py: the pushoff M = 10⁶ misclassifies W-membership of a designated crossing in 4/16 minimising-apex instances (ND off by 1; Ω unaffected). Use M ≥ 10¹², or classify W from H's exact crossing.
2. omega.locate never looks up the ts = +1 piece. This is harmless now, because all designated crossings have t < 0, but it will break any t > 0 designation.
3. Chamber dropping by margin ≤ 1e-12 is unguarded. It was legitimate on n = 24 (the kept set equals the exact enumeration), but add a count assertion.
4. CLAIMS bookkeeping:
   - C2 says 59 instances, but the logs hold 47, of which 20 have ND = 0;
   - the C3 figure 6 is for an unconverged L;
   - the C4 n = 24 figure 0 is one of several tie-dependent values (0–2);
   - the C7 claim A ≤ τ⁻ is specific to minimising pages.

## Do not build on
1. **"A ≤ τ⁻" or "A ≤ τ⁻ + 1" on coherent systems.** It is false with non-minimising pages (A − τ⁻ up to 72). Only A ≤ τ⁻ + 1 + s is supported.
2. **"Ω_page ≤ #incoherent vertices"** (false, C6), and R₀ "Ω_min = 0 always" (false; the converged window/page value is 11 on best_W_18).
3. **Ω_window = 6 at L = 10⁶ as "the" value.** The limit is 11.
4. **Ω_page = 0 at n = 24 as a fixed number.** It is 0–2 depending on ties.
5. **(R) as easier than (P).** (R) ⇒ (P) ⇒ (L\*\*); the windowed roof problem is at least as hard as the page-minimum inequality, which needs c′ > 0 (x − Σ min P = 23 at n = 18).
6. **C2's Ω_min = 0 as strong evidence.** About 40% of the logged instances have ND = 0. Use only ND > 0 cases.
7. From batch 78, still standing: V0 as a route to 1/8; |σ_k| ≤ ψ_k + 1 (not reviewed); exact L1; Fable's n = 4 iff; certificate parity.

## Reviewer files (rev/)
- **Exact library and independent chain:** geo.py (primitives), chain.py (combinatorial arrangement + MILP chain), omega_rev.py (Ω, chain identities, F1 bound), pages.py (exact pencil cells).
- **One script per item:** c2.py, c3.py, c4.py, c6.py, c7.py, coh_rev.py, c5climb.py, f3check.py, f5check.py.
- **Diagnostics:** xcheck_dual.py, dbg_mis.py, dbg_m.py, runs/drop24.py, runs/their24.py.
- **Data:** A_gt_tau_cex.json and the logs in runs/.
