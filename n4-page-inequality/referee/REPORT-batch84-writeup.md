# Batch 84: write-up review of the cabling update to n4-page-inequality

Scope: only the update, meaning the banner, item 3, the note in §3, the new §8a, the changes in §9, §11 and §12, and logs/climbs.md. It was checked against REPORT-batch83.md, against the mathematics, and against the stored data.
Scripts: `/home/claude/review84/rev/`. All decisions use exact integers. Nothing under `draft/` was modified; the code was run on a copy in `rev/draftcopy/`.

## Verdict: **CONFIRMED WITH FIXES**

The mathematics of §8a is correct. Every number in the update was reproduced with independent code. Theorem 47.15 follows from Lemmas 47.15a/b as stated. Proposition 47.16 and its proof are right, with no additive constant missing.

There are 16 fixes. Four are substantive:
- **Fix 9.** One sentence claims more than is proved: that the *coherent-page* form fails with every O(n) correction. The cables do not refute that form; batch 83's "instances of (P)" argument does not apply to it.
- **Fix 10.** One claim about Ω_page needs a V0 caveat.
- **Fixes 11 and 15.** Two statements are now stale or false: the "interim snapshot" line in §7, and "whether it grows with n is open" in climbs.md. The cables violate (P₂) by 15 at n = 28 and by 76 at n = 42.

The rest are wording fixes.

---

## 1. Mathematics

### Lemma 47.15a
The statement and proof are correct, and "δ < δ₀/m" is included, as batch 83 asked. x(H_m) needs no perturbation because N ∩ −N = ∅.

### Lemma 47.15b: re-derivation
Strand i's page has the same apex q. Write D^{(i)}(y) = det(v_k + iδu_k, q, v_{k+1} + iδu_{k+1}, y).

**Copy of h_{k−1} in strand j.**
- D^{(i)}(v_k + jδu_k) = (j − i)δ·D_k(u_k) + O(δ²).
- The far endpoint has the sign a_k.
- So the copy crosses iff sgn((j − i)D_k(u_k)) ≠ a_k.
- ε = sgn det(v_k^{(i)}, v_{k+1}^{(i)}, v_{k−1}^{(j)}, v_k^{(j)}). Subtracting column 1 from column 4 gives (j − i)δ·det(v_k, v_{k+1}, v_{k−1}, u_k) = (j − i)δ·T_k(u_k), because the permutation is cyclic of order 3 and therefore even.
- Result: for i < j, it crosses iff sgn D_k(u_k) ≠ a_k, with ε = sgn T_k(u_k). The reverse pair crosses iff the signs are equal, with ε = −sgn T_k(u_k). **Matches the text.**

**Copy of h_{k+1} in strand j.**
- The near endpoint gives (j − i)δ·D_k(u_{k+1}).
- ε: subtracting column 2 from column 3 gives (j − i)δ·det(v_k, v_{k+1}, u_{k+1}, v_{k+2}) = −(j − i)δ·T_{k+1}(u_{k+1}).
- Result: it crosses iff sgn D_k(u_{k+1}) ≠ b_k, with ε = −sgn T_{k+1}(u_{k+1}). The index shift to T_{k+1} and u_{k+1} is correct. Page of strand i, edge of strand j. **Matches.**

**Parallel copies.** Let the offset differences at the two ends be (s₀, s₁).
- ε = sgn(s₀s₁)·sgn det(v_k, v_{k+1}, u_k, u_{k+1}).
- The pair crosses iff sgn(s₀D_k(u_k)) ≠ sgn(s₁D_k(u_{k+1})).
- Regular pairs have s₀ = s₁.
- Closing edge (offsets m − 1, 0) against transition edge e_j (offsets j − 1, j): s₀ = j − m < 0 and s₁ = j > 0, so the sign is opposite. **The ε rule matches.** The *crossing criterion* for parallel copies is missing from the text (Fix 4).

**Transition and closing edges.** For these, "strand j" is not defined. The rule holds with s = (offset of the edge) − (offset of the page) *at the shared original vertex*, as batch 83 put it.
- For copies of h_{k±1} against the closing edge's page, s has different signs at v_{n−1} and v_0.
- This does not matter for P. Under the proof's conditions, an A- or B-type crossing that exists has ε = −1 in either order.
- It should still be stated (Fix 3).
- I checked that no non-adjacent pair has s = 0. Every pair with s = 0 is a pair of adjacent cable edges.

### Theorem 47.15
The proof follows from the lemmas. On pages with P_k = 0 and (a_k, b_k) = (+, −), under the stated conditions on u:
- copies of h_{k−1} cross only in the reverse order, with ε = −1;
- copies of h_{k+1} cross only in the forward order, with ε = −1;
- regular parallel copies **do not cross at all**, because sgn D_k(u_k) = sgn D_k(u_{k+1}) = +;
- the 2(m − 1) closing/transition pairs do cross, with ε = −sgn det = +1;
- far pairs give m²·P_k(H) = 0.

So ΣP ≤ 2(m − 1). Of the two orders, only "transition page against closing edge" lies in S⁺ (observed), which is why the table shows m − 1.
- The condition det < 0 is not needed for any regular pair on these pages.
- Sampling (`t8.py`, about 100 feasible samples per tip, 14 tips) found det > 0 in none of them. So det < 0 appears to be forced by the other conditions, and the swap cost cannot be removed by a better u.
- The text is correct. Fix 6 makes the proof say which crossings actually occur.
- x − ΣP ≥ 18m² − 2(m − 1) = (18/196)n² − O(n), and 18/196 = 0.091837 > 0.0918, so the bound is correct.

### Proposition 47.16
- **Inequality direction.** The cable with transplanted apexes gives Σ[φ + ½c](H_m) = m²Σφ + C(m,2)Σc + s_m + (m/2)Σc = m²·Σ[φ + ½c](H) + s_m, using C(m,2) + m/2 = m²/2. So min(H_m) ≤ m²·min(H) + s_m and Λ(H_m) ≥ m²Λ(H) − s_m. The direction is correct.
- **The swap term s_m.** The text supports s_m = m − 1 only with "exact in 30/30 test cables". It can be proved from the same first-order rules (Fix 7):
  - with D_{n−1}(u_{n−1}) > 0 and D_{n−1}(u_0) > 0, the regular parallel copies do not cross;
  - the 2(m − 1) exceptional pairs all cross;
  - ι = sgn(s₁·D_{n−1}(u_0)), and s₁ = −j < 0 exactly when the page is the transition edge's;
  - so exactly m − 1 of them count in φ.
  - Numerically: 6 random apex families on the 14-gon give s₂ = 1 and s₃ = 2 in all 12 cables. The tips inherit (a_k, b_k), and Σc = n + τ⁻ − τ⁺ in every case (`t4.py`).
- **Λ ∈ ½ℤ**, because x, φ and Σc are integers. So Λ > 0 implies Λ ≥ ½. **Correct.**
- **The "if and only if" chain.**
  - (L\*\*) ⇒ Λ ≤ 0: if Λ(H) ≥ ½, then for *every* apex family on H_m, x − Σφ ≥ Λ(H_m) ≥ m²/2 − m + 1, and c\*·mn is linear in m.
  - Λ ≤ 0 ⇒ sup Λ < ∞ is trivial.
  - sup Λ < ∞ ⇒ (L\*\*) holds with c\* = 1 + o(1), since ½Σc ≤ n.
  - **Correct.**
- **The sharp form.** Λ(H) ≤ 0 says x ≤ min Σ[φ + ½c] ≤ Σ_k φ_k + ½(n + τ⁻ − τ⁺) for every apex family. **No additive constant is missing.** The (L\*\*) side carries no O(1), and the chain closes.

### Remark (tips that do not cable cleanly)
This agrees with batch 83 C4(iv) and is correctly restricted. The theorem needs the conditions only for the 14-gon.

## 2. Numerics (own code: `rev/own.py`, `t2.py`–`t8.py`)

- **Own primitives.** Leibniz det4; lk as an intersection with a geodesic cone chain. The Hopf link gives +1, the same as rq. lk is symmetric and independent of the cone point on random pairs. Own pencil cells, P_k, (a_k, b_k), and φ.
- **check_cable.py 6** was run on the copy: its output is **byte-identical** to `logs/check_cable.log` (28 s).
- **H14.**
  - x = 18 under three perturbations.
  - Each of the 14 tips has 24 page cells, of which 5 have P_k = 0. On all of them (a, b) = (+, −).
- **Conditions on u, at all 14 tips.** T_k(u_k) > 0 and det(v_k, v_{k+1}, u_k, u_{k+1}) < 0 hold at every tip. At every tip *some* P = 0 page has sgn D_k(u_k) = a_k and sgn D_k(u_{k+1}) ≠ b_k. **Not every P = 0 page works:** at tip 0 only 1 of the 5 does, at tip 2 two, at tip 4 two, at tip 5 three and at tip 11 three (Fix 5). det(v_{k−1}, …, v_{k+2}) > 0 everywhere.
- **The m = 2 and m = 3 cables.**
  - Rebuilding from cable14.json reproduces the stored H exactly.
  - Own x = 72 and 162, under two perturbations each.
  - ΣP on the stored pages is 1 and 2.
  - The exact Σ_k min over all page cells is 1 (tip 13) and 2 (tips 13 and 27), the transition-edge tips.
  - In every case the single positive crossing is with the closing edge (cable edge 27 at m = 2, 41 at m = 3).
- **The m = 4 and m = 6 cables, with a different noise seed (99).** Own x = 288 and 648. Σ min P = 3 and 5, at tips 13, 27, 41 (and 55, 69). The result does not depend on the perturbation.
- **Near crossings on the stored m = 3 pages.** Every A- and B-type crossing has ε = −1. The only ε = +1 parallel crossings are the closing/transition pairs.
- **Sign-word forms on the cables** (exact DP over all page systems, own and lib):

  | n | (P₂) G | all-sign-changes G |
  |---|---|---|
  | 28 | −15 | −15 |
  | 42 | −76 | −76 |

  Restricted to fully coherent systems the minimum is **+26 and +48**, and the coherent-page form (m ≤ 1, RHS + 1) has gap **+27 and +49**, so **the cables do not refute the coherent-page form** (`t5.py`, `t6.py`, `t7.py`).
- **SHA256SUMS.** `sha256sum -c` passes. It lists every file except itself. There is no `__pycache__` and no stray file.
- **Links.** Every in-folder link resolves. The two `../` links point to sibling addenda, as before.

## 3. Consistency and wording: numbered fixes

**Fix 1. Title (line 1).**
- Current: "# The page inequality: the constant 1/8 reduced to one apex-free statement about a single polygon, and what is false (2026-12-20)"
- Proposed: "# The page inequality: an apex-free sufficient condition for the constant 1/8, and why it is false (2026-12-20)"

**Fix 2. Banner, last two sentences.**
- Current: "(L\*\*) is not refuted; §8a gives the one form of it that survives the same test. The text below is the original with the status of (P) corrected where it is mentioned."
- Proposed: "(L\*\*) is not refuted; §8a shows that it is equivalent to Λ(H) ≤ 0 for every H, the form that survives cabling (Proposition 47.16). The text below is the original, with the status of (P) corrected where it is mentioned and with the new §8a."
- Also, intro paragraph: after "a reduction of the conjectured constant 1/8 to a single inequality about one polygon with free pages" add ", which turned out to be false (§8a)".

**Fix 3. Item 3 of "In one paragraph".**
- Current: "running a polygon m times around itself multiplies x by m² while its page counts stay bounded by 2(m − 1), so x − Σ_k P_k grows like n²."
- Proposed: "running a suitable 14-gon m times around itself multiplies x by m² while, on suitable pages, Σ_k P_k stays at most 2(m − 1), so x − Σ_k P_k grows like n²."
- Reason: batch 83 C4(iv). Not every polygon cables this way.
- Optional addition after "the other two by 1 (§8)": "; the 2-fold cable violates (P₂) and the all-sign-changes form by 15 (n = 28)".

**Fix 4. Lemma 47.15b, offsets and the parallel crossing criterion.**
- Current, the opening sentence: "For two strands with offsets i < j, a page of strand i at tip k and the copies in strand j of the three edges next to h_k:"
- Proposed: "Give each copy of the page of H at tip k (same apex q_k) and each copy of an edge next to h_k the offsets of its endpoints. For two strands with offsets i < j, a page of strand i at tip k and the copies in strand j of the three edges next to h_k (for transition and closing edges read i, j as the offsets at the original vertex the two edges share), and for δ small enough:"
- Current, the third bullet: "the parallel copy of h_k has ε = sgn det(v_k, v_{k+1}, u_k, u_{k+1}), except for pairs consisting of the closing edge and a transition edge, where ε is the opposite sign."
- Proposed: "the parallel copy of h_k crosses S_k iff sgn D_k(u_k) ≠ sgn D_k(u_{k+1}), with ε = sgn det(v_k, v_{k+1}, u_k, u_{k+1}); for pairs consisting of the closing edge and a transition edge (offset differences of opposite signs at the two ends) both the crossing criterion and ε are reversed: they cross iff sgn D_k(u_k) = sgn D_k(u_{k+1}), with ε = −sgn det(v_k, v_{k+1}, u_k, u_{k+1})."

**Fix 5. Theorem 47.15: the δ dependence and "the pages".**
- Current, statement: "Then for every m ≥ 2 the cable H_m has n = 14m vertices,"
- Proposed: "Then for every m ≥ 2 the cable H_m (δ small enough, depending on m) has n = 14m vertices,"
- Current, proof: "On the pages with P_k = 0, the stored u satisfies T_k(u_k) > 0, det(v_k, v_{k+1}, u_k, u_{k+1}) < 0, sgn D_k(u_k) = a_k and sgn D_k(u_{k+1}) ≠ b_k at all 14 tips (exact finite check)."
- Proposed: "The stored u satisfies T_k(u_k) > 0 and det(v_k, v_{k+1}, u_k, u_{k+1}) < 0 at all 14 tips, and at every tip there is a page with P_k = 0 on which sgn D_k(u_k) = a_k and sgn D_k(u_{k+1}) ≠ b_k (exact finite check; not every P_k = 0 page works, e.g. only one of the five at tip 0). Use these pages on every strand."
- Current, statement: "and every form x ≤ Σ_k P_k + (a combination of τ⁻, τ⁺ and the number of incoherent vertices) + O(n) is false."
- Proposed: "and every form x ≤ Σ_k P_k + (a fixed linear combination of τ⁻, τ⁺ and the number of incoherent vertices) + O(n), required for all page systems, is false."

**Fix 6. Theorem 47.15 proof: which crossings occur (clarity).**
- Current: "By Lemma 47.15b every near crossing then has ε = −1, except the at most 2(m − 1) pairs of the closing edge with a transition edge; far crossings contribute m²·0."
- Proposed: "By Lemma 47.15b, copies of h_{k−1} then cross only in the reverse order and copies of h_{k+1} only in the forward order, both with ε = −1; regular parallel copies do not cross, since sgn D_k(u_k) = sgn D_k(u_{k+1}) = + (because (a_k, b_k) = (+, −)); only the 2(m − 1) pairs of the closing edge with a transition edge can contribute, at most one each; far crossings contribute m²·P_k(H) = 0."

**Fix 7. Proposition 47.16 proof: the swap term.**
- Current: "Σφ(H_m) = m²Σφ(H) + C(m, 2)·Σ_k c_k + (m − 1) (the last term is the strand swap; exact in 30/30 test cables), and the tips of H_m inherit (a_k, b_k)."
- Proposed: "Σφ(H_m) = m²Σφ(H) + C(m, 2)·Σ_k c_k + (m − 1), and the tips of H_m inherit (a_k, b_k). The last term is the strand swap: the 2(m − 1) pairs of the closing edge with a transition edge all cross, and ι = −1 exactly for the m − 1 in which the page is the transition edge's (Lemma 47.15b with s at v_0); 30/30 test cables in batch 83 and 12 on the 14-gon in batch 84 agree. Even the crude bound 2(m − 1) suffices below."

**Fix 8. Λ paragraph after Proposition 47.16.**
- Current: "Λ is a per-tip exact minimum. On the stored polygons: … Short hill climbs raise these values quickly, so they are far from the maximum;"
- Proposed: "The minimum in Λ splits over the tips, since φ_k + ½c(a_k, b_k) depends only on q_k. On the stored polygons: … Short hill climbs (not reviewed) raise these values, so they are not the maximum;"
- Reason: the climb claim is not in batch 83, and "far from the maximum" presupposes knowledge of sup Λ, which is the open question. Either cite a log or soften the claim as proposed.

**Fix 9. §9, last bullet: overclaim about the coherent-page form.**
- Current: "The exact sign-word forms of (P) tested are false: (P₂) by 2 (n = 24, also at m = 0), the all-sign-changes and the coherent-page forms by 1 (best found at the time; a later climb record is in [logs/climbs.md](logs/climbs.md)). No O(n) correction suffices (Theorem 47.15)."
- Proposed: "The exact sign-word forms of (P) tested are false: (P₂) by 2 (n = 24, also with no incoherent vertex), the all-sign-changes and the coherent-page forms by 1 (best found before cabling; later, unverified climb records are in [logs/climbs.md](logs/climbs.md)). For (P₂) and the all-sign-changes form no O(n) correction suffices (Theorem 47.15; on the 2- and 3-fold cables of §8a the exact gaps are −15 and −76). The coherent-page form restricts the page systems, so it is not an instance of (P), and the cables do not refute it (exact gaps +27 and +49 there, batch 84); whether it holds with an O(n) correction is open."
- Note: this also corrects batch 83 (b), which listed the coherent-page form among those false "with any O(n) correction".

**Fix 10. §9, Ω_page bullet: V0 caveat.**
- Current: "by Theorems 47.4 and 47.15 it is not O(n) (on the cables Ω ≥ x − ΣP − τ⁻)."
- Proposed: "by Theorems 47.4 and 47.15 it is not O(n): on the page systems of Theorem 47.15, any V0 chain has Ω ≥ x − ΣP − τ⁻ ≥ 18m² − 16m + 2 in the page limit (if no V0 chain exists there, V0 itself fails)."
- Reason: Ω is defined only when a V0 chain exists, and V0 is open.

**Fix 11. §7, last sentence (stale).**
- Current: "… are summarised in [logs/climbs.md](logs/climbs.md) (an interim snapshot; the runs end ≈ 14:40 PT)."
- Proposed: "… are summarised in [logs/climbs.md](logs/climbs.md) (the runs were stopped at about 13:31 PT after Theorem 47.15; the tables there are the 13:07 PT snapshot)."

**Fix 12. §8 table: add the rows batch 83 (c)3 asked for.** Proposed new first rows:
- "| **(P)** with any constant c′, and **(R)** of Theorem 47.5 with any c | the m-fold cables of [data/climb_n14_x18_W.json](data/climb_n14_x18_W.json): n = 14m, x = 18m², min Σ_k P_k = m − 1 at m = 2, 3, 4, 6 and ≤ 2(m − 1) for all m (Theorem 47.15, §8a; batch 83) |"
- "| (P₂) and the all-sign-changes form with any O(n) correction | the same cables (exact gaps −15 at n = 28, −76 at n = 42; batch 84) |"

**Fix 13. Notation clash (§8a, first paragraph).** After "and an integer m ≥ 2" add "(in this section m is the cable multiplicity, not the number of incoherent vertices of §1)".

**Fix 14. §11 and §12.**
- Reviews table: move the "Batch 83" row below the "Batch 82 (write-up review)" row, to keep the order chronological. Extend its "applied" list with "; C4(iv) as stated refuted, see the Remark in §8a".
- Add the row: "| Batch 84 (write-up review) | the cabling update: §8a, banner, §3, §9, §11, §12, logs/climbs.md (check_cable.py re-run byte for byte; independent lk, pages and u-conditions) | CONFIRMED WITH FIXES (16 fixes) |"
- Labels: write "(Fable, second session; batch 83)" in the headings of Lemmas 47.15a/b, Theorem 47.15 and Proposition 47.16, as elsewhere in the README.
- Attribution: notes/ has no record of Fable's second session. Add a pointer (for example "project record P602") or a note file.
- §12, the scripts row: "`referee/scripts76/` … `scripts80/` | … they keep the referees' working paths" should cover scripts83. Proposed: "`referee/scripts76/` … `scripts80/`, `referee/scripts83/` | … they keep the referees' working paths (`/home/claude/review83/…` for scripts83) …".
- §12, the data/ row: append "; the cabling data `cable14*.json` (§8a)".

**Fix 15. logs/climbs.md.**
- Table header: "best G so far (2.5 h run)" → "best G (13:07 PT snapshot)".
- Line 28, current: "So the (P₂) violation is not bounded by 1; whether it grows with n is open."
- Proposed: "So the (P₂) violation is not bounded by 1; it does grow with n: the 2- and 3-fold cables of README §8a violate (P₂) by 15 (n = 28) and 76 (n = 42) (exact DP, batch 84)."
- Opening paragraph: after "not re-verified independently and not added to [climbs/](climbs/)" add "(their polygons are not stored here; no README statement depends on them)".

**Fix 16. SHA256SUMS.** Regenerate it after applying the fixes above. The current file verifies and is complete for the draft as it stands.

## 4. What agrees with batch 83 and needs no change
- Lemma 47.15a with δ < δ₀/m.
- The ε rules in 47.15b, including the T_{k+1}(u_{k+1}) index shift and the strand i page against strand j edge orientation.
- Restriction of the theorem to the 14-gon.
- The 2(m − 1) bound and the table values.
- "≥" and the O(m) swap cost in 47.16.
- The equivalence chain and the six Λ values.
- (L\*\*) is stated as open everywhere. No remaining sentence says that (P) or (R) is open or would give 1/8 without a correction. §3 and item 3 now carry the update.
