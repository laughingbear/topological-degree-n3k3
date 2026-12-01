# Referee report: review-adjacent-2026-12-01 ("Sets with neighbouring vertices")

Referee: Claude. Date: 2026-12-01. All checks below were made with my own exact code (`core.py` and the `t*.py` scripts in the zip), written from section 0. The authors' code was read, re-run on a sample (section 5) and used in two places only: `model.beta` as a comparison for my own β, and `pat.py` for pattern-level probes, as the brief allows.

## Verdict in one paragraph

The four proved statements (Lemma M, Lemma B, Theorem P′, Theorem Q) are correct as written; I found no error in any line of their proofs and no counterexample in exact tests. Theorem A is correct for odd V ≥ 7 but false at V = 5, where its proof also breaks. The problems are in the unproved material: **Conjecture R is false as stated** (on real maps for large h, and at the level of sign patterns even for h ≤ b at odd V), and the section 6 statement about where pattern arguments fail does not survive one step beyond the range it was checked on (V = 15, h = 6).

## Summary table

| Claim | Verdict | One line |
|---|---|---|
| Lemma M (slot model) | CONFIRMED | All three determinant identities, signs, closing edge and twisting rules are right; 0 mismatches in 14,520 slots, V = 5..14. |
| Lemma B (blocks) | CONFIRMED | Slot types, segment count and inner-slot count are right; 0 failures in 2.47 million (y, X) cases, each maximised over all 2^V twists. |
| β and "β = V−3−blocks when y±1 ∉ X" | CONFIRMED WITH CORRECTIONS | The bound holds (11.8 million cases, 9.3 million with y±1 ∈ X). The closed form is wrong for X = ∅ at even V (β = V−4). |
| Theorem P′ | CONFIRMED | Two-orderings identity is right; 0 failures in 6.0 million (U, map) cases. |
| Theorem A | CONFIRMED WITH CORRECTIONS | True and tight for odd V ≥ 7. False at V = 5 (explicit map, \|S\| = 1 > 0). Statement needs "V ≥ 7". |
| Theorem Q | CONFIRMED | Identity for 4S, steps (i), (ii), slot bookkeeping and arithmetic are right; 0 failures; equality reached at V = 7 (k = 1) and V = 9 (k = 2). |
| Corollary to Q | CONFIRMED | Arithmetic is right for both parities (uses (A2)). |
| Section 5 checks | CONFIRMED | Logs match the text; sample re-runs reproduce with 0 failures. |
| Section 6 table | CONFIRMED WITH CORRECTIONS | Numbers match the logs, but "hit the search cap" classes are not undecided: they satisfy the law with room to spare. |
| "Law fails for patterns only with a pair and a gap of 2" | GAP | True on the range tested (V = 13, 15, h ≤ 5). False at V = 15, h = 6 = b: {0,1,4,5,8,9} has pattern maximum 22 > f = 21 and no gap of 2. |
| Conjecture R | REFUTED | Real map at V = 6, U = {0,1,2}: \|S\| = 2 > 1.5. Pattern level, h ≤ b: V = 15 {0,1,4,5,8,9}: 22 > 21; V = 14 {0,1,4,5,8}: 18 > 17.5. |
| "Chaining does not work" (`phi.py`, `phi3.py`) | NOT CHECKED | See the last section. |

## Details per claim

### Lemma M: CONFIRMED

Line by line, with −C_{y+1} = A·C_{y−1} + B·C_j + Γ·C_{j+1} + Δ·C_y:

- det(C_{y−1}, C_y, C_j, C_{y+1}) = −Γ·det(C_{y−1}, C_y, C_j, C_{j+1}): only the C_{j+1} term survives and it sits in its natural position. Correct; sign Γ = −τ_j p_j.
- det(C_{y−1}, C_y, C_{j+1}, C_{y+1}) = −B·det(C_{y−1}, C_y, C_{j+1}, C_j) = +B·det(C_{y−1}, C_y, C_j, C_{j+1}): one transposition. Correct; sign B = τ_{j+1} p_j.
- det(C_y, C_{y+1}, C_j, C_{j+1}) = −A·det(C_y, C_{y−1}, C_j, C_{j+1}) = +A·det(C_{y−1}, C_y, C_j, C_{j+1}). Correct; sign A = p_j q_j.
- Closing edge: with every cyclic edge written (i, i+1), so the closing edge is (V−1, 0), p_j and q_j are exactly the determinants in the row order used above for every y and j, including y = 0, y = V−1 and j = V−1. I also checked that this convention is the coherent orientation of the facets of C(V,4) (the facet {0, j, j+1, V−1} in sorted order has the opposite orientation, and (V−1, 0, j, j+1) is an odd permutation of it).
- Twisting rules for p, q, τ: each is a determinant with four distinct rows, so it picks up one ε per row; ε_y = 1. Correct.
- The contribution to w_y is s{y−1, y, j, j+1} = p_j. Correct.

Numerical: 14,520 slots (3,960 of them involving the closing edge), base maps and random twists, V = 5..14: criterion, twisting rules: 0 mismatches. In 3,667 slots I solved for A, B, Γ with exact fractions and checked the three identities as exact equalities: 0 mismatches. (`out/t1_lemmas.txt`)

Before this I checked my own reading of section 0: the fan (W) reproduces deg C − deg C^(y) computed from the test-vector definition of the degree, S(U) is independent of the ordering, for all 2^V twists of 42 maps, V = 5..12 (`out/t0_sanity.txt`). Section 0 does not define deg C ("as in addendum 7"); I used the signed count of facet cones containing a generic vector.

Unclear wording only: "In the fan of x = y + 1 (apex y, …)" in Theorem A. The fan of x has its own apex; what is meant is that y plays the role of "y − 1".

### Lemma B: CONFIRMED

- No vertex of X: p, q, τ at both ends unchanged. Correct.
- One vertex of X: p and q flip, the τ at the outside endpoint v does not. Covering in both maps would need p = τ_{j+1} and −p = τ_{j+1}. Correct. The sign when it covers is +τ_v if v is the right endpoint and −τ_v if v is the left endpoint (the text's "±τ_v").
- Both in X: p and q unchanged, both τ flip; covering needs p = τ_{j+1} in C and p = −τ_{j+1} in C′. Correct.
- Segment count. The proof of Lemma X is not in the package, so I re-derived it: charge each active slot to its endpoints outside X (weight 2 inside a segment = 1 per endpoint, weight 1 for a boundary slot). Two active slots sharing an outside vertex have opposite signs (p_j = τ_{j+1}, p_{j+1} = −τ_{j+1}; boundary slots give +τ_v and −τ_v on the two sides), so each outside vertex carries at most 1 in absolute value. This gives ≤ L per segment, total V − 3 − |X|.
- Inner block slots: X lies inside the path y+2..y−2, so a block of size m has m − 1 inner slots; total |X| − blocks. Correct.

Numerical: every X disjoint from {y−1, y, y+1} for V ≤ 10 (sampled for V = 11..14), every one of the 2^V twists as base map: 2,471,508 cases, 0 failures, equality in 119,965. The three slot-type statements, including the predicted sign ±τ_v: 1,465,530 slots, 0 failures.

### β: CONFIRMED WITH CORRECTIONS

My own DP agrees with a joint brute force over all (p, q, τ) for V ≤ 8 and with `model.beta` for all 8,160 (V, X), V = 6..13. On real maps |w_y(C) + w_y(C^(X))| ≤ β in 11,806,440 cases (9,334,932 with y−1 or y+1 in X), equality in 1,780,380.

Correction: "β(y, X) = V − 3 − blocks(X) when y ± 1 ∉ X" fails for X = ∅ at even V, where β = 2b = V − 4. It holds for every non-empty X (checked, V = 6..13). Harmless for Theorem P′ (X = ∅ only when h = 1).

### Theorem P′: CONFIRMED

In an ordering and its reverse the predecessors of y are P and U∖y∖P; these are disjoint with union U∖y, so the two maps differ exactly by X = U∖y, and the β bound applies to the base map C^(P). Every U for V ≤ 11, sampled for V = 12..14, all twists: 6,026,814 cases, 0 failures. For sparse U it reduces to h(V−2−h)/2 as claimed.

### Theorem A: CONFIRMED WITH CORRECTIONS

Checked steps:

- σ has 2b values; the fan of y has 2b − 1 slots, q_j = σ_j. Negating x flips q and every τ, leaves p. Correct.
- So a slot can cover in either map only if j ∈ J_y, and then in exactly one of them (p = σ_j or p = −σ_j), contributing p_j. Hence B_y = Σ_{J_y} p_j and the difference is Σ_{J_y} σ_j. Correct.
- j, j+1 ∈ J_y gives σ_{j+1} = τ_{j+2} = −τ_{j+1} = −σ_j. Correct.
- Fan of x: its p is σ_j (j = y+3..y−2), negating y flips p and τ, leaves q; the contribution is the twisted p, which equals q in both maps. So B_x = Σ_{J_x} q_j and the difference is Σ_{J_x} σ_j. Correct.
- Equality case: both sums maximal forces σ to alternate on y+2..y−2, so σ_{y+3} = −σ_{y+2}, while the two differences (alternating sums of an odd number, 2b − 1, of terms) are σ_{y+2} and σ_{y+3} and must be equal. Contradiction; then parity gives 2b − 2. Correct.

Where odd V is used: only in "an alternating sum of 2b − 1 terms equals its first term". At even V there are V − 4 = 2b slots, both alternating sums are 0, the two differences agree trivially, and the argument yields only |S| ≤ 2b, which is weaker than the quoted published 2b − 1. That is why it gives nothing new there. (I could not check "Theorem 5 of the published h = 2 proof"; my data agree with it: the maximum found at V = 8, 10 is exactly 2b − 1.)

**Error:** the statement says "V odd". At V = 5 (b = 1) the claimed bound is 0, and the map C = (e1, e2, e3, e4, −e1−e2−e3−e4) has deg C = 1, deg C^(0,1) = 0, so S({0,1}) = 1 (`out/t5_v5.txt`). The proof fails there because each fan has one slot, the ranges y+2..y−3 and y+3..y−2 do not share a consecutive pair, and "σ alternates on all of y+2..y−2" does not follow. The step needs 2b − 1 ≥ 2, so the theorem should say odd V ≥ 7.

Numerical: all adjacent pairs, all twists, V = 7..14: 0 failures. Equality 2b − 2 is reached at V = 7, 9, 11, so the bound is tight there. The proof's identities (B_y, B_x, the two differences, alternation on J) checked in 204,772 cases: 0 failures. Hill-climbing did not exceed the bound (`out/t3_hill_A.txt`).

### Theorem Q: CONFIRMED

- Four orderings: the terms of y are w_y at C, C^(x), C^(Z), C^(x,Z); likewise for x; each z appears twice with base C^(y, x, earlier z) and twice with base C^(later z). These two maps differ by U∖z. So 4S = Q_y + Q_x + 2ΣB_z with M = C^(the z_i after z). Correct, and verified as an identity of arrays over all twists in 680,432 cases.
- Sign rules in C^(x^a Z^c): ε_{y−1} = 1 because y−1 ∉ Z; ε_{y+1} = (−1)^a; no slot holds two vertices of Z because Z is sparse. Correct.
- Step (i): slot without Z: a is fixed by p = σ(−1)^a, c is free, so ≤ 2. Slot (z−1, z): needs σ_{z−1} = τ_z and fixes (a, c). Slot (z, z+1): needs σ_z = −τ_z and fixes (a, c). Both together need σ_{z−1} = −σ_z. I redid the same computation for the fan of x (its p is σ, its ε for "x − 1" is (−1)^a, ε_{y+2} = 1 because y+2 ∉ Z) and got the stated conditions with τ′.
- Which slots belong to which fan: both slots at z are slots of the fan of y iff z ∈ {y+3..y−3}, and of the fan of x iff z ∈ {y+4..y−2}. The intersection is {y+4..y−3}, exactly the hypothesis. The slot (y, x) is a slot of the fan of z iff z ∈ {y+3..y−2}.
- Step (ii): X = U∖z avoids {z−1, z, z+1} and has k blocks (the pair does not merge with any z′ because of distance ≥ 3). In both maps y and x are negated together and z−1, z, z+1 are untouched, so p = σ_{z−1}, q = σ_z in both, and Lemma M needs p = q.
- Arithmetic: 2[2(V−4−2k) + 2k] + 2k(V−3−k) − 2k = 2kV − 2k² − 12k + 4V − 16 = 2(k+2)(V−4−k). Correct.
- Lower bound: every count is a bound on an absolute value and the conditions are invariant under the global sign change. Correct.
- k = 0 gives |S| ≤ V − 4, the trivial bound (weaker than Theorem A at odd V). k = 1 needs V ≥ 7; at V = 7 the only z is y+4 = y−3 and the bound 3 is attained.

Numerical (`out/t2_thms_*.txt`): every admissible (y, Z) for V ≤ 11, three random y per map for V = 12..14, all twists as base map: 752,094 cases for the theorem, 1,360,864 for step (i), 1,302,759 for step (ii), 0 failures. 456,440 cases have Z touching y+4 or y−3; 263,604 have two vertices of Z at distance exactly 2. Hill-climbing (`out/t3_hill_Q.txt`) reached equality at V = 7 and V = 9 and never exceeded.

### Is Theorem Q's hypothesis sharp?

- **A vertex of Z at distance 2 from the pair.** The bound h(V−2−h)/2 fails on real maps: V = 7, U = {0,1,3,5}: |S| = 3 > 2 (explicit map in `out/t10_witness.txt`); also V = 9, {0,1,3,5,7}: 6 > 5. Both have h > b. For h ≤ b I found no real-map violation (V ≤ 12), but at the level of sign patterns, where the proof lives, 32 of 141 such classes in the survey exceed the bound, the first being {0,1,3,9} at V = 11 (11 > 10). So the hypothesis cannot be dropped from this proof.
- **Two vertices of Z adjacent (two pairs).** No real-map violation found (V = 8..12). At pattern level 2 of 52 classes with h ≤ b exceed, both by half a unit at even V: {0,1,4,5,8} at V = 14 (18 > 17.5) and V = 16 (23 > 22.5); for h > b, 5 of 9 exceed.

(`out/t4_sharp.txt`, `out/t9_sharp_pattern.txt`)

### Section 5: CONFIRMED

All numbers quoted in the text match the logs. Re-runs: `model.py` gives (24765, 0); `beta_sat.py 7 8` gives 0 exceptions; `realchk.py` and `pairfar.py` for 35 s each give 0 failures; `cls.py 13` reproduces `logs/cls_13.txt` exactly. `Enc.fan` treats every 4-subset sign as a free variable, so p_j, q_j, τ_k are independent there, matching the DP model. I recounted the Theorem Q classes in the survey with my own parser: 169 classes, 0 above ⌊h(V−2−h)/2⌋, 50 equal.

### Section 6

**Table: CONFIRMED WITH CORRECTIONS.** Every row matches `logs/cls_15.txt` (and my recount from the raw survey logs). But the footnote is misleading. In `pat.best` the cap is on the deficit, dmax = h(h−1)/2 + 2, so "None" means "no pattern reaches f − 2", i.e. the law holds there with room. I re-ran four such classes with a larger cap: {0,1,2,5} at V = 15 has pattern maximum 15 (f = 18), {0,1,2,3} has 14. So the rows "(2,·), (3,0): 11 classes, 5 true" and "(3,·), (4,0): 11, 10" should read 11 true. The authors' own column "settled by lemmas" already shows this for (3,0) and (4,0).

**"The law fails for patterns only in classes that have both a neighbouring pair and a gap of 2": GAP.** On the stated range (V = 13, 15, h ≤ 5) it is supported, and with the correction above no class is left undecided. In every failing class with h ≤ b in the survey the gap of 2 is beside a pair. But the survey has no file for V = 15, h = 6, which is still inside the depth-law range (b = 6). I ran it: **{0,1,4,5,8,9} and {0,1,4,5,8,12} at V = 15 have pattern maximum 22 > f = 21 and no gap of 2** (`out/t8_pattern_R.txt`). The same shape exceeds at V = 17 (28 > 27). So sets with three pairs at mutual distance 3 also need more than sign patterns, and the headline "the sets on which pattern arguments must fail are located" is too strong.

"For one pair and no gap of 2 the pattern maximum is usually f − 1": supported (40 of 47 classes at odd V; 7 reach f).

**Conjecture R: REFUTED as stated.**

1. No restriction on h, real maps. S(U) = S(complement of U), but h(V−2−h)/2 is not symmetric. U = {0,1,2} at V = 6: |S| = 2 > 1.5 (explicit map). U = complement of an adjacent pair is a single block with bound 0, yet S(U) = S(pair) ≠ 0 in general. In my scan every violation had h > (V−2)/2 (`out/t7_conjR_scan_V6-9.txt`, `out/t7_conjR_more.txt`, V = 6..11).
2. Pattern level, which section 7 names as the target. 33 classes of the authors' own survey with the Conjecture R shape exceed the bound, e.g. {0,1,4,5} at V = 8 (5 > 4), {0,1,4,5,8} at V = 11 (11 > 10) and at V = 14 (18 > 17.5, h = b). `probes.txt` says "at V = 14: ≤ h(V−2−h)/2 in the two cases tried"; the survey file `p_14_5.txt` contains a third case that exceeds. With h ≤ b at odd V: V = 15, h = 6 above.
3. Whether Conjecture R holds for real maps with h ≤ b is open. My real-map searches found no violation, but they are weak at V ≥ 11 (see below).

The remark "(Theorem P: all blocks single …)" is also off: Theorem P allows single vertices at distance 2, which Conjecture R's hypothesis excludes, so R does not contain P.

## Errors, gaps and unclear statements, most serious first

1. **Conjecture R is false as stated** on real maps (large h), and false at pattern level for h ≤ b at odd V (V = 15, h = 6). Section 7 calls it "the pattern-level target".
2. **Section 6 localisation claim** breaks at V = 15, h = 6: pattern failures without any gap of 2. The summary sentence in the header overstates it.
3. **Theorem A is false at V = 5.** Needs "V odd, V ≥ 7".
4. **`probes.txt` / section 6**: "V = 14: ≤ h(V−2−h)/2 in the two cases tried" omits {0,1,4,5,8}, which is in the survey and exceeds.
5. **Table footnote**: "hit the search cap … counted in neither column" hides that these classes satisfy the law; two rows undercount "true".
6. **β closed form** wrong for X = ∅ at even V.
7. Lemma B's proof leans on "exactly as in the proof of Lemma X", which is not in the package. The argument is recoverable (above) but the proof is not self-contained.
8. deg C and w_y are not defined in section 0, contrary to "everything else must be proved in the text".
9. Wording: "an adjacent pair alone costs one more than the law asks" (the bound is one *below* the law); "apex y" for the fan of x.
10. "Each statement and each proof step tested": the authors' scripts test the final bounds of Lemma B and Theorem A, not the slot-type claims or the J_y, J_x identities. I tested those; they hold.
11. The header is stamped "found and written 07:35–08:00". Nothing wrong was found in the proofs, but 25 minutes is short for the unproved section 6 and it shows.

## Stated more strongly than shown; novelty

- Proved results are stated accurately, apart from V = 5.
- Overstated: the localisation of pattern failures, Conjecture R, and "Theorem P′ … usually NOT sharp" (true in the survey, but only shown by data).
- Theorem Q's hypothesis is exactly what the proof needs; I see no slack to remove without a new idea.
- Novelty. Lemma M is Cramer's rule plus sign bookkeeping; in oriented-matroid terms it is the standard description of a cone-membership test by basis-exchange signs. It is a useful reformulation, not a new result in itself. Theorems A and Q are specific to this degree problem on C(V,4); the setting appears to be that of the recent arXiv paper "Topological degree of sparse polynomial maps" (2610.29808), which reduces the degree to that of a piecewise linear map sending triangulation vertices to columns C_s. A brief search turned up no earlier statement of Theorem A or Q, but I did not do a systematic literature search and cannot certify novelty.

## What I could not check, and why

- **Published Theorem P, Lemma X, addenda 7 and 8, "Theorem 5 of the h = 2 proof", "real maps satisfy the law for V ≤ 14".** Not in the package. Taken as given where section 0 allows; my data are consistent with the even-V bound 2b − 1.
- **"Chaining does not work" (`phi.py`, `phi3.py`).** I did not review or re-run these beyond `cls.py` calling `minphi`.
- **Near-extremal real maps for V ≥ 11.** My random and hill-climbed maps reach equality in Theorems A and Q only up to V = 9–11; at V = 12..14 the best |S| stays 2–4 below the bounds, and for Conjecture R shapes at V = 11, 12 they reach 7 of 10 and 9 of 12.5. For large V the real-map tests therefore say little about tightness. The proofs of Lemma B, P′, A and Q use only signs, so the pattern-level SAT results (the authors' 169 classes to V = 16, which I recounted but did not regenerate) are the stronger numerical evidence there.
- **The survey logs themselves** were not regenerated (the larger files took the authors up to 18 minutes each). I ran `pat.best` on 15 classes of my own choosing; where they overlap the survey they agree.
- **`pat.py`'s encoder** was read but not independently re-implemented; my pattern-level findings (items 1 and 2) rest on it.

## Files in the zip

`core.py` (exact integers; fan (W) by Cramer; a separate fraction-based implementation; all 2^V twists tabulated), `beta_own.py`, `shapes.py`, `t0_sanity.py` … `t10_witness.py`, `run_authors.py`, and `out/` with every output quoted above (`out/authors_rerun/` holds the re-runs of the authors' scripts).
