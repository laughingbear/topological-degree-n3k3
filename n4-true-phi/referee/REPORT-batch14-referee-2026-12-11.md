# Referee report — batch 14 (P390–P397), topological-degree project, n = 4

Referee: cold review, Opus 5.5, 2026-12-11. Package `batch14-review-2026-12-11-pkg.zip` (SHA256 f68228bf…c9c83f, verified). Own code, logs and certificates are in `referee-batch14-2026-12-11.zip`. Run `sh run_all.sh <unpacked package folder>` from the unpacked zip, in any folder. It takes about 15 minutes; add `--search` for the time-limited searches.

**Independence.** Everything marked OWN uses my library `ownlib.py`. It computes exact integer determinants from the stored coordinates. It derives the faces, cycles, ports, H names and sharing from the set definitions in CLAIMS §0, not from position tables, and evaluates the game with its own min-plus elimination DP. Only the two reviewed tables (json) are read. The reviewed batch-10 DP (`code/ref10`) and the authors' scripts serve as oracles only.

**In plain words (for Bear).**
- The two new proofs are correct: the "mirror" theorem (Theorem 1) and the "peel off the first two vectors" lemma (Lemma 2).
- But my own search found a real 20-vector path where the grid game comes out **+1**. The whole plan was to prove that the game is never above 0, so that plan cannot work.
- The same path also breaks Conjecture P itself, the statement the game was meant to prove. Its LP value is 82, one more than the allowed 81, and this is checked with exact fractions.
- The 1/8 goal is not disproved. But this way of reaching it is closed as stated, and the next step is a rethink, not more of the same.

---

## 0. The headline: a real path with game = +1, and with parity LP = k² + 1 (k = 9)

My adversarial search for item 3 found real generic paths at **k = 9 (N = 20)** with **exact game value +1**. It found 9 distinct sign vectors in 302 s. Every one survives rounding to **3 decimals** with all 1,140 signs unchanged. One of them (certificate 1, `certificates/kill_k9_game1_3dec.json`), with g₀ … g₁₉ in order:

```
(0.699, 0.705, -0.117) (-0.695, 0.531, -0.506) (0.946, 0.122, 0.304) (-0.898, 0.275, -0.377)
(-0.154, 0.435, 0.888) (-0.151, -0.801, -0.547) (-0.082, 0.770, 0.645) (-0.059, -1.005, -0.093)
(-0.659, -0.426, 0.540) (0.658, -0.381, -0.649) (-0.634, 0.137, 0.754) (0.314, -0.320, -0.923)
(0.315, -0.572, 0.785) (-0.063, 0.873, -0.482) (0.097, -0.854, 0.506) (0.509, 0.786, -0.332)
(-0.663, -0.737, 0.184) (0.676, -0.009, -0.734) (-0.670, -0.709, 0.266) (0.553, 0.747, -0.367)
```

Checks (logs `kill_verify_k9_3dec.log`, `kill_check_cert.log`, `authors_route_check_k9_3dec.log`, `lp_cert_k9.log`, `kill_lp_k9.log`):

| check | result |
|---|---|
| exact signs (decimal-exact rationals) | 1,140 determinants, none zero; min \|det\| of the normalised vectors 9.4·10⁻⁴; the authors' `walk392.exact_signs` and their float route give the same sign vector |
| own DP, row order / column order | game = 1 / 1 |
| reviewed batch-10 DP `item3_game_vs_lp.game_dp` | game = 1 |
| independent MILP (HiGHS), optimal labelling re-costed exactly | 1 |
| the authors' own kill check (`walk392.exact_signs` → `face385.Face` → `I.game_dp`) | game = 1, U0 = 3 |
| reversal, ε = +1 and −1 (Theorem 1) | game 1, U0 3 |
| parity LP Φ_P (reviewed `parity_lp` and my own LP build) | **82.000000 = k² + 1** |
| exact lower-bound certificate for Φ_P | a rational η, verified feasible in exact arithmetic, with objective **82** |

Face data: U0 = 3. The isolated B3 are row 1 (1,3), (1,5), (1,8) (Xup only), corner (1,9) (Xup), **interior (5,8) with no port at all** (a hexagram pair), and column (5,9) with no port. Three of the other certificates also have one at (4,8). (L_iso) holds (slack 5), D (5/2, 5/2), X (3, 3), (C″) fails (2ν₄ − U0 = −1), as it must. Peeling: gP₁ + R₁ = −2 + 3 = 1 and gP_k + R_k = −1 + 2 = 1, gap 0 at both ends. Deleting any two of the 20 vectors gives game ≤ 0 (checked for 3 of the 9 certificates, all 190 pairs each).

**Consequences.**
- The preregistered decision rule (P391, carried through P393): "one real path with exact game > 0 … kills the route as stated." **The route "game ≤ 0 for every generic path" is dead.** It fails at k = 9 on a 3-decimal path.
- Conjecture P, as the project's briefs state it ("the parity LP of every generic open path of N = 2k + 2 vectors in ℝ³ is at most k²"; `fable-brief-P-grid-labelling`, batch-10 register), **is false at k = 9 (V = 21)** for this path: Φ_P ≥ 82 > 81, with an exact certificate. Proposition R is consistent: Φ_P ≤ k² + game = 82, and here it is an equality.
  - I have only the definitions in this package and in the project's briefs. Before this is announced, the authors should confirm that the briefs' statement of P is the one the chain P ⇒ R1* ⇒ 1/8 uses, with no extra hypothesis on the path.
  - The counterexample refutes P and the game route. It does not by itself refute R1* or the constant 1/8, because the chain runs one way.
- CLAIMS 2a stays literally true of the authors' own walks (they found nothing). As evidence for "game ≤ 0 survives to k = 10" it is now void.

Why the authors' walks missed it: their kill-free k = 9 walk (P392, 235,571 steps) used three moves: perturb 85 %, negate 10 %, swap 5 %. My walk adds a move that pushes one vector just across the plane of two others, flipping a few signs at a time. It also seeds from every stored state, not only the exact-zero ones. It found the paths within 5 minutes from the P392 k = 9 seed files. The hits carry an **interior port-free B3**. The census never contains this block type, and the batch-13 register E1 had already seen it on random states.

---

## 1. Theorem 1 (reversal) — **CONFIRMED: PROVED** (small presentational fixes)

**Line-by-line check of the proof (record 5 §1).**
1. *Index arithmetic.* With σ(i) = N−1−i = 2k+1−i: B(s,t) ↦ B(k+1−t, k+1−s), and positions reverse (p ↦ 5−p). W(s) ↦ W(k−s). X(s,t) ↦ Y(k+1−t, k−s). S(j) ↦ S(k+1−j). I verified all of these by applying σ to the label sets on a k = 10 grid: 45/45 X/Y pairs and 10/10 singletons. σ is a bijection on parity faces and on 4-sets.
2. *Face cycles.* The step is correct, and P397 is not needed for it. A 4-set {a<b<c<d} is crossing iff the Cramer tuple (χbcd, −χacd, χabd, −χabc) has one sign. Under χ^rev(x,y,z) = −εχ(σz,σy,σx), the tuple of σ{a,b,c,d} is ε·(x₄, x₃, x₂, x₁), so crossing is preserved. For real paths this is immediate, since crossing is a property of the four vectors and is invariant under reordering and a global sign. P397's exhaustive check (and mine, item a) confirms it.
3. *Names.* The proof needs the full name map, which the record gives only partly. Derived from the set definitions, uniformly over all faces:
   - blocks: ab ↔ a1b1, with ab1 and a1b fixed (so c is preserved); Xlo ↔ Yup, Xup ↔ Ylo.
   - windows: a3 ↔ b4, with a4 and b3 fixed; Sl ↔ Su; Xup ↔ Ylo.
   This agrees with the record wherever the record states it.
4. *Fixed singletons and the corner.* S(1) sits only on W(1), with sl ≡ 1; it maps to S(k), which sits only on W(k−1) with su ≡ 1. B(1,k) maps to itself with Xlo↔Yup and Xup↔Ylo. Both are correct.
5. *Weights.* The proof should state one more line. Setting μ′_{k+1−s} = 1 − μ_s gives sl′(W′(k−s)) = μ′_{k−s} = 1 − μ_{s+1} = su(W(s)) and su′ = μ_s = sl. Hence a window key maps (tile, sing, ports, priced, sl, su) ↦ (mirror, …, su, sl). This is a bijection of labellings.
6. *Partnerless ↦ partnerless.* True, because owner counts are preserved under the bijection. It is also immediate from a lemma that the records do not state but that is useful (see §5): **a port is partnerless exactly when it is Xup in row 1 (B(1,t) or W(1)) or Ylo in column k (B(s,k) or W(k−1)).** This holds because a facet lies on a face's cycle iff its 4-set is crossing, which does not depend on the face. Reversal swaps these two sets.
7. *Conclusion.* Both tables are mirror-invariant (item b), so the costs agree labelling by labelling. Taking minima gives the game; taking minima with all prices 0 gives U0. The proof is correct, and it holds for every uniform chirotope.

**(a) OWN, `item1_reversal.log`.**
- My vectorised 3-term GP enumeration gives **23,808** uniform rank-3 chirotopes on 6 labels.
- A realisation closure built independently (2,794 random configurations, closed under S₆ × Z₂⁶) gives the same 23,808-element set.
- For ε = +1 and ε = −1, the face cycle of χ_rev equals the mirror of that of χ on **23,808/23,808**, and the block and window names on the cycle map by the dictionary on 23,808/23,808 each.
- Cycle lengths: 0 (11,904), 3 (4,800), 4 (5,400), 5 (1,584), 6 (120).

**(b) OWN.**
- The derived name map is uniform over all faces of a k = 10 grid and equals the position mirror.
- Block table: 165/165 keys have their mirror key with equal value (25 self-mirror).
- Window table, with sl↔su swapped: 956/956 (54 self-mirror).
- Both agree with `rev394.log`.

**(c) OWN, on 16,560 states × 2 ε.**

| group | states | k |
|---|---|---|
| census (sign vectors; census coordinates are not shipped) | 14,696 | 4–7 |
| P391b seed reservoir, real coordinates | 500 | 7 |
| p391 | 40 | 8 |
| p392 | 415 | 9–10 |
| p393 stored states | 242 | 10 |
| ref | 651 | 6–11 |
| kill (abstract) | 16 | 6 |

- On every state: game, U0, the H names and ports of every face, and the partnerless status of every port all mirror. **0 failures.** The reviewed DP was run as well on 3,478 of the states.
- For all 1,848 coordinate states, I reversed the coordinates themselves and recomputed the exact signs. The result equals the sign identity χ′ = ε·χ∘σ.

---

## 2. Lemma 2 (peeling) — **CONFIRMED: PROVED.** The "gap 0 or 2" claim is **REFUTED as a general statement**.

**Proof check.**
- The proof is correct. One step is implicit and should be written out: every facet of a non-row-1 face lies in labels ≥ 2. A facet of a row-1 face (W(1), B(1,t)) that avoids the labels 0 and 1 must be the complement of the edge {0,1}, so it is X(1,t) or S(2). Hence no other facet changes its sharing status at the cut.
- I checked this on every tested state: 0 structural problems over 16,060 states, both ends.
- The three changes at the cut are correctly identified:
  - X(1,t) becomes partnerless (it is X′(0,t−1));
  - S(2) becomes the fixed S′(1) (μ₂ = 1);
  - S(k) is fixed in both.
- Keys are equal because the 6-label chirotopes are equal and the ports' sharing status is equal.

**OWN numerics** (`item2_peel*.log`, `cmp_peel.log`).
- I computed R₁ from its definition: W(1) and B(1,3..k) only, Y(1,t) free, X(1,t) := 0, μ₂ := 1.
- The face-by-face identity holds on 2 random labellings per state with 0 mismatches.
- game ≤ gP + R holds at both ends everywhere: 2,836 sampled states, and the full census at k ≥ 4.
- On the 2,272 states that overlap with the shipped `peel395` rows, (game, gP₁, R₁, gP_k, R_k) agree exactly.

**Gap distribution.**

| set | first end | last end |
|---|---|---|
| census, real (all 6,625) | 0: 6,031, 2: 517, **4: 77** | 0: 5,967, 2: 658 |
| census, abstract (8,071) | 0: 8,035, 2: 36 | 0: 8,062, 2: 9 |
| kill | 0: 16 | 2: 16 |
| P391b top (k = 8) | 0: 17, 2: 23 | 0: 40 |
| P392 best + top (k = 9, 10) | 0: 383, 2: 20, **4: 12** | 0: 373, 2: 26, **4: 2, 6: 14** |
| P393 stored (k = 10) | 0: 215, 2: 25, **4: 2** | 0: 242 |
| ref | 0: 651 | 0: 651 |

- Gaps 4 and 6 occur on real paths. The census cases are the 77 real k = 4 states, which P395's k ≥ 5 filter excluded. The P392 cases are in the 'top' lists, which P395 did not load (e.g. `w392_N22_s409.json:top0`, last-end gap 6). The P393 cases had not yet been produced (`w393_N22_s412.json:top24`, first-end gap 4).
- The record's "exact 97 % of the time, and otherwise off by exactly 2" is true of the sample tested. It is not a property of the lemma.

**Is the gap always even, and why?** It is even on every state I have, 16,060 states at both ends, including 50 real census states whose optimum needs odd structures. **It is not proved**, and evenness is not forced in general. Here is the mechanism (`item2_parity_law.log`, exhaustive over both tables):
- *Table parity law.* BT(c, P, π) ≡ BT(c, P, ∅) + |π| (mod 2), except for B2 blocks with all four ports priced.
- WT(…, π, sl, su) ≡ WT(…, ∅, 0, 0) + |π| + [Sl ∉ cycle]·sl + [Su ∉ cycle]·su (mod 2), except for exception windows (tile {a3,b4} or {a4,b3}, both singletons on the cycle, both ports) with **both ports priced and sl = su = 1**.
  - Exactly 1 block key and 2 window keys are "odd". (This refines the parity rule of the batch-13 register: the window case also needs sl = su = 1.)
- Each priced shared facet counts twice, and each singleton S(s) that is not crossing contributes μ_s + (1 − μ_s) = 1. Hence **cost(L) ≡ π(P) + #odd faces(L) (mod 2)**, with π(P) independent of L.
- Therefore **gap ≡ #odd(L\*) + #odd(L_c\*) (mod 2)**, where L\* is the unconstrained optimum and L_c\* the optimum with X(1,·) = 0 and μ₂ = 1.
- Under the constraint, odd faces at the cut are impossible: B(2,t) and W(2) need X(1,·) priced, and W(1) has su = 0. Elsewhere they are allowed.
- An odd gap would therefore need an optimum whose odd faces lie, in odd number, at the cut. Nothing in the tables forbids this.
- 50 real census states (k = 7) have game ≢ U0 (mod 2), i.e. an odd optimum. These are exactly the states with G_row − game = 5 in `sum396.log`. Their gaps are still even.
- My odd-gap searches found **no odd gap**: k = 6, 247,432 steps; k = 7, 257,100 steps; score rewards odd optima and odd gaps (`search/odd_N*.log`). They also never reached a state with an odd optimum, so this is a weak test.
- Verdict: the gap is even on all data, and its parity is exactly the parity mismatch of odd faces between the two optima. **Not proved.** A proof would need a reason why an optimum never needs an odd number of odd faces at the B(2,·)/W(2) cut that cannot be moved elsewhere.

---

## 3. The walk evidence

**(a) OWN, every stored state** (`item3_stored.log`).
- I recomputed all 'best', 'top' and 'kills' entries of out/p391/w391b_*, out/p392 and out/p393: 886 entries, **697 distinct sign vectors**. Exact rational signs from 'g' gave no zero determinant.
- Own game equals the reviewed DP on every entry. U0 equals the recorded value on every entry.
- Every 'exact' or 'exact_big' record equals the exact game.
- Every 'ub' record is ≥ the exact game, and never equal: k = 9: 142 entries, k = 10: 177.
- **No stored state has game > 0.**
- The post-hoc `exact392` outputs (194 states) agree state by state: k = 9: −2 (76) / −4 (38); k = 10: −2 (66) / −6 (14), as recorded.
- out/ and data/ copies of the P391b/P392 files are byte-identical.
- **Distinct sign vectors with exact game 0 among stored states:** k = 8: **17** (30 entries, all in w391b_N18_s397 'top'); k = 9: **8** (s404: 3, s405: 5, U0 = 2, 25–29 shared facets, as claimed); k = 10: **40** (w393_N22_s415: 70 entries, 50 distinct coordinate sets, **40 distinct sign vectors**; the "49" counts walk-time vectors).

**(b) Are CLAIMS 2a–2c stated correctly?**
- **2a: CONFIRMED WITH FIXES.** The step totals are right (307,570, 333,330, 128,110). **"all exact" is wrong:**
  - P391b scored 4,341 steps by the upper bound (1.4 %);
  - P392 scored 72,258 (8,122 at k = 9, 64,136 at k = 10);
  - only P393 is all exact.
  - The bound is ≤ 0 whenever it is used, so "no step of these walks had game > 0" is still certain.
  - The claim that the walks found nothing is correct. Its weight as evidence is void because of §0.
- **2b: CONFIRMED WITH FIX.** The 50 coordinate sets, all with game 0, are right. Add "= 40 distinct sign vectors".
- **2c: CONFIRMED.**

**(c) OWN adversarial search** (`search.py`, logs in `search/`). Annealing on coordinates, score game + 0.15·U0, five move types. Float signs are used during the walk; every hit is re-signed exactly and recomputed.

| k (N) | seeds | time | steps | result |
|---|---|---|---|---|
| 8 (18) | P391b s397 top (game 0) | 600 s | 268,203 | max game 0 (105,745 steps at 0); no kill |
| **9 (20)** | P392 s404/s405 best + top | 302 s (stopped at 20 hits) | 92,753 | **20 hits, 9 distinct sign vectors, exact game +1** |
| 8 (18) | the k = 9 kills with two vectors deleted (54 seeds at game 0 / −1) | 600 s | 294,631 | max game 0; no kill |
| 10 (22) | P393 s415 best + top | 900 s | 164,090 | max game 0; no kill |
| 11 (24) | P393 s415 + 2 inserted points | 600 s | 122,882 | max game −1; no kill |

So far the smallest k with a kill is 9. At k = 8, two searches (about 563,000 steps) found none.

---

## 4. The end laws

**Definitions**, as implemented in `ends394.py` and the P394 prereg, and re-implemented in `endlaws.py`:
- *Isolated B3:* c = 3 and no shared port. Position K = (1,k); R = row 1, t < k; C = column k, s > 1; I = anything else.
- *Sinks:* B1 (weight 1), B0 (weight 2), and runs with e_R ≠ 0 (weight −e_R; negative = run demand). A run is a maximal window interval joined by crossing singletons, e_R = min_μ Σ_{s∈R}(W_s + sl + su) − |R|. net = Σ w = n₁ + 2n₀ − Σe_R.
- **D:** ρ(s,t) = 1, 0 or ½ as s−1 <, > or = k−t. W(s) sits at (s, s+1), and a run takes the mean of its windows.
  - D_row = Σ_sinks wρ + 1 − Σ_iso ρ.
  - D_col is the same with 1−ρ.
  - D_row + D_col = (L_iso) slack, identically.
- **X:** TR = columns of the R-type isolated B3; SC = rows of the C-type; K = the corner is isolated.
  - cross_R = row 1 ∪ columns TR (∪ column k if K); cross_C = column k ∪ rows SC (∪ row 1 if K).
  - A sink counts if any of its cells is in the cross.
  - X_row = net(cross_R) + 1 − (n_R + K), tested only if n_R + K ≥ 1; X_col is the mirror.
  - **Interior (I) isolated B3 are not counted in either test.**
- **L:** only row 1 (resp. column k); a corner block sink counts w/2 in each. L_row = Σ w·[in row 1] + 1 − (n_R + K/2), and the mirror.
- **U-a:** U_R = Σ_blocks ρ·u(c) + Σ_runs ρ·e_R − ½, with u(3,1,0,2,4) = (1,−1,−2,0,0); U-a requires U_R ≤ 2ν₄(R), where ν₄(R) packs the ≤ 4-facet structures with saving ≥ 2 whose faces all have ρ ≥ ½. U_C is the mirror.

**OWN recomputation** (`item45_ends_loc.log`).
- D, X and L, together with n3iso and net, agree with the shipped `ends394` rows on **15,723/15,723** states (census 14,696, kill 16, bound 360, ref 651). I also ran P393's 242 states.
- Named states:

| state | k | game | D (row, col) | X (row, col) | L (row, col) |
|---|---|---|---|---|---|
| x2_clean_k7 | 7 | −13 | (31/2, **−3/2**) | (9, 13) | (15/2, −3/2) |
| census#3454 (real) | 6 | −1 | (**−1/4**, 17/4) | (2, –) | (−1, 2) |
| census#3240 (real) | 6 | −1 | (1, 4) | (2, –) | (0, 1) |

- **"X holds everywhere": CONFIRMED on all data** (census, kill, bound, P393, ref; no failure).
- X is tight on 20 + 21 census states, all of them real.
- **But X holds on the k = 9 kill (slack 3, 3) while game = +1.** X ignores interior isolated B3, and the kill has one. So X cannot be the realisability input that yields game ≤ 0, because game ≤ 0 is false.
- X-break search (OWN, `search/X_N*.log`; 300 s per size; score −min(X_row, X_col) + 0.3·n3iso; seeds from the referee states, the P391b/P392/P393 states and the P391b reservoir): **no violation.** The minimum slack reached was 1 at every size: k = 7, 199,073 steps; k = 8, 95,356; k = 9, 84,267; k = 10, 73,362. The walk never even reached slack 0, which the census does reach (41 tight real states).
- **6a: CONFIRMED.** census#3240: game −1, R₁ = R_k = 1 (gP₁ = gP_k = −2). Kill states: R₁ = 2, R_k = 1, gP₁ = −3, gP_k = 0, game −1 (16/16).
- **6c: CONFIRMED, and stronger.** census#3454: G_row = G_col = +1, row chains (2, 2, −1, 0, −2), column chains (1, 0, 1, 0, −1). Even with the singletons left **free**, pricing only Y facets (resp. only X facets) gives +1 / +1 there. With μ free, both one-direction games are > 0 on **108 real** census states (`item6c_onedir.log`), so the record's "no proof can price only one direction" holds in this stronger form.
- **6b** (min of the two peel bounds ≤ 0 on every tested state) is evidence that the k = 9 kill now refutes: both bounds are +1 there. The record's side remark "the first-end bound alone was ≤ 0 everywhere" also fails off the sample: census#12383 and #12749 (abstract, k = 6), and P393 `w393_N22_s412.json:top24/25` (real, k = 10), have gP₁ + R₁ = +1.
- 5c (L and U-a fail) and 5d (D slack (0,0) on all 302 tight states; 300 abstract + 2 real) are **CONFIRMED** for L and D. 5d is forced by D_row + D_col = (L_iso) slack = 0 once D holds there. **U-a was NOT recomputed by my own code.** The shipped `sum394` reproduces from the shipped json.

---

## 5. P390 — **CONFIRMED.** 1b is trivial; "never interior" is half a theorem.

- **1a** (`item45_ends_loc.log`): census isolated B3 by position: R 15,539 (Xup 15,510, none 29); C 15,390 (Ylo 15,326, none 64); K 1,994 (Xup 1,123, Ylo 720, both 108, none 43); **I 0**. Kill: 48, all R. P390's split, which removes the "hex" class first (row 1 15,510 / column k 15,326 / corner 1,951 / hex 136), is the same data, and so are the per-k splits.
- **Structural lemma** (proved above; checked on all 282,403 cycle ports): partnerless ⇔ row-1 Xup or column-k Ylo. Consequences:
  - an isolated B3 with any port on its cycle is **necessarily** in row 1, column k or the corner, so that part of "never interior" is a theorem, not data;
  - only port-free c = 3 blocks (hexagram pairs) can be interior;
  - "never interior" on the census is therefore exactly "the census has no interior hexagram B3", which is a fact about path-like states.
  - The k = 9 kill has one, at (5,8).
- **1b**: the row-1 law (n₃^iso restricted to row 1 and the corner ≤ net + 2) is **implied by (L_iso)**, since its left side is smaller, so "never fails" adds nothing beyond (L_iso). "Tight on 0 of the 302" follows from every tight state carrying isolated B3 at both ends (confirmed: 302/302).
- **1c**: for x2_clean_k7, decimal-exact and float-exact readings give the same 560 signs, none zero (min \|det\| 7.4·10⁻⁴). U0 = −13; isolated B3 at (1,7), which is the corner K, and at (2,7)…(5,7). (L_iso) slack 14. My own radius-2 matching needs **3** free units with all sink types and 3 with R + B1, and 0 with unbounded radius. **CONFIRMED.** (Wording: CLAIMS 1c calls all five "(1,7)…(5,7)"; (1,7) is the corner.)

---

## 6. Spot checks against the shipped logs

**Reran from the shipped command lines** (after `setup.sh`). Each matches, apart from paths and the elapsed time:
- `check_ce391`;
- `loc390` (only the elapsed time differs);
- `exact392` × 6 (summaries identical);
- `sum394`, `sum395`, `sum396`, `real394`.

`ends394`, `peel395`, `rowgame396`, `rev394` and `rev397` were not rerun. Their outputs were checked state by state against my own code instead (§1, §2, §4).

**Numbers that are wrong or not reproducible** (from the walk json, `item6_walk_numbers.log`):
- **E1.** Record 2: "P391 … 371,246 steps". The six logs sum to **369,246**.
- **E2.** P391 prereg result: "exact game on 98.7 % of steps (UB fallback on 1,687 steps)". 1,687 of 369,246 is 0.46 %, so **99.5 %** of steps are exact.
- **E3.** Record 2 header: "exact game … on 97 % of steps" (P391b). It is 4,341 of 307,570 = 1.4 %, so **98.6 %**.
- **E4.** Fresh-extension ranges quote only the four highest bins of each log line:

  | run | record | json |
  |---|---|---|
  | P391b k = 8 | −8..−14 | −28..−8 |
  | P391b k = 9 | −21..−28 | −45..−21 |
  | P391b k = 10 | −39..−44 | −62..−39 |
  | P392 stage 1 | −11..−15 | −30..−11 |
  | P392 stage 2 | −9..−15 | −35..−9 |
  | P393 | −12..−16 | −37..−12 |

  The conclusion (insertion breaks tightness) only gets stronger.
- **E5.** CLAIMS 2a "all exact" (see §3b).
- **E6.** Record 3: "steps scored by the bound 3–5 %" at k = 9. Per walk it is 2.0–4.7 %.
- **E7.** Record 5 / sum395: "gap 0 or 2"; this holds only on the sample (§2).
- **E8.** CLAIMS 1c: "(1,7)…(5,7)" includes the corner.
- **E9.** CLAIMS 2b: the 50 coordinate sets are 40 sign vectors.
- **E10.** CLAIMS last section (Lemma 2⁺) is false as stated (§8).

Every other number I checked agrees. These are the P390–P397 counts in CLAIMS 1a, 5a–5d, 6a–6d, the P392 and P393 step and U0 tables, the exact392 histograms, and the sum394, sum396 and real394 numbers quoted in record 5.

---

## 7. Process (records vs prereg11-P390-P397.txt)

- **Pre-registration.**
  - P390, P391, P393, P394, P395 and P397: prereg before the result, with predictions, and failed predictions reported as FAILED.
  - Post-hoc steps are labelled before they ran: the P391b redesign, the P392 exact-check addendum (written after stage 2 finished, before the check), the P393 length change (after a smoke test, before the walks), P396 ("post-hoc follow-up"), and the real394 note (run without a prereg, labelled descriptive).
- **The batch-13 part-B CHECK** has its prereg and its result at the same minute (19:10). In effect it was not preregistered. As a reproduction this is harmless, but it should not be listed as preregistered.
- **Prediction reporting.**
  - Mostly honest.
  - P392 stage 2 is reported as "NOT SHOWN" rather than FAILED.
  - P396's "G_row = game on ≥ 80 %" is reported as "MET on census (85 %), bound 57 %, ref 93 %". The prediction did not specify groups; pooled it is 84.9 %, which is fine, but the mixed wording is soft.
- **P395's sample choices** (k ≥ 5; P392 'best' only, not 'top'; before P393) produced the overgeneralised "gap 0 or 2" and "first-end bound ≤ 0 everywhere". Neither was a preregistered claim; both were readings.
- **Timing.** Every result time stamp is consistent with the logged elapsed times (e.g. P394 prereg 21:22, rev394 144 s, ends394 78 s, result 21:28).
- **Decision rule.** The P391–P393 rule ("one real path with game > 0 kills the route") was the right rule. It has now fired, through the referee's search rather than the authors' (§0).

---

## 8. Lemma 2⁺ (optional item) — **REFUTED as stated; a corrected exact form is PROVED**

- **Gamma.** Γ(P′; x, m) = the game of P′ in which the Xup port of B′(1,t−1) (W′(1) for t = 3) is priced iff x_t = 1, and the Sl weight of W′(1) is m instead of the fixed 1.
- **R₁(x, m).** The row-1 chain with X(1,t) := x_t and μ₂ := m.

**Exact form (PROVED).**

  game(P) = min over m ∈ {0,1} and x ∈ {0,1}^{T} of [ R₁(x, m) + Γ(P′; x, m) ],

where T = {t : X(1,t) is crossing}. The proof is Lemma 2's locality: the only facets of row-1 faces that the rest of the path sees are X(1,·) and S(2). Split the minimum over all labels into the boundary labels (x, μ₂) and the two independent sides. Since crossing is a property of the 4-set, "X(1,t) is a shared port of P" ⇔ "B′(1,t−1) has Xup on its cycle", so the authors' range of x is the right one. Checked: equality on 14,981 states with k ≤ 8 (full census, kill, P391b, ref) and on 60 states with k = 9, 10 (`item8_check.log`).

**The authors' form (μ₂ = 1 fixed, implicit in "Γ = P′ with ports forced", since S′(1) is fixed) is FALSE.**
- Real census#2657 and #2660 (k = 6): game(P) = −2, but game with μ₂ = 1 forced is 0, and the authors' formula gives 0.
- It fails on 26 real and 33 abstract census states.

**What it needs beyond Lemma 2:** the second boundary variable μ₂, and nothing else. P398's "(S) is false" is consistent with this, and the k = 9 kill violates (S) as well (R₁ = 3 > −game(P′) = 2).

---

## 9. Verdicts

| claim | verdict | reason |
|---|---|---|
| P390 1a (location split) | CONFIRMED | own counts identical; "interior 0" is forced for B3 with a port (structural lemma) and empirical only for port-free B3 |
| P390 1b (row-1 law) | CONFIRMED, but trivial | implied by (L_iso) |
| P390 1c (check_ce391) | CONFIRMED (wording fix E8) | |
| P391b/P392/P393 2a | CONFIRMED WITH FIXES (E5) | "all exact" false; no stored state > 0 |
| 2b | CONFIRMED WITH FIX (E9) | 40 distinct sign vectors |
| 2c | CONFIRMED | |
| "game ≤ 0 survives to k = 10" (the reason to keep the route) | **REFUTED** | real path, k = 9, game +1, exact (§0) |
| **Theorem 1 (reversal)** | **CONFIRMED: PROVED** | proof correct; add the name map, the μ ↦ 1−μ line, and the 2-line crossing argument (P397 not needed) |
| **Lemma 2 (peeling)** | **CONFIRMED: PROVED** | proof correct; add the "complement of {0,1}" step |
| Lemma 2 gap ∈ {0, 2} | **REFUTED** as general (E7) | gaps 4 and 6 on real states; even everywhere tested, not proved; mechanism in §2 |
| 5a (D fails) | CONFIRMED | |
| 5b (X holds everywhere) | CONFIRMED on all data | but X holds on the game > 0 kill and ignores interior B3 |
| 5c (L, U-a fail) | CONFIRMED (U-a only via the shipped values) | |
| 5d | CONFIRMED (forced by the sum) | |
| 6a, 6c | CONFIRMED (6c stronger with μ free) | |
| 6b | REFUTED by the k = 9 kill (min of the two bounds = +1) | was evidence only |
| 6d | descriptive; reproduced | |
| Lemma 2⁺ (CLAIMS last section) | **REFUTED as stated**; exact form with μ₂ PROVED | §8 |
| Conjecture P (not claimed in this batch) | **counterexample found at k = 9** (exact certificate, Φ_P ≥ 82 = k² + 1) | §0; authors to confirm the statement |

**PROVED:**
- Theorem 1;
- Lemma 2 as an inequality;
- the exact boundary form of Lemma 2⁺ (with μ₂);
- the structural lemma (partnerless ⇔ row-1 Xup or column-k Ylo);
- the table parity law (cost ≡ π(P) + #odd faces).

**Evidence only:**
- the walks;
- X on the data;
- 6b before the kill;
- gap evenness.

**Safe to build on?** Theorem 1 and Lemma 2 are correct, and safe as lemmas. **Their purpose is gone.** "game ≤ 0 for every generic path" is false (k = 9), and Conjecture P as stated in the briefs is false for the same path. No induction or end lemma can prove a false statement. The cross law X is not a sufficient realisability input, since it holds on the counterexample.

## Suggested next path
1. **Authors (Opus, short):**
   - re-verify the certificate with your own code (`certificates/kill_k9_game1_3dec.json`; `lp_cert.py` writes the exact η);
   - confirm the exact statement of Conjecture P and of the chain P ⇒ R1* ⇒ 1/8;
   - record the outcome register.
2. **On this k = 9 path, compute the quantity that P was meant to bound** (the left side of R1*, i.e. the actual count behind the 1/8 constant).
   - If that quantity is still within its target, P was only a relaxation that is too strong. The 1/8 programme then needs a sharper relaxation than the parity LP.
   - If it is not within its target, the consequences reach further and must be checked before anything is published.
3. **Find the smallest counterexample.** Two k = 8 searches (about 563,000 steps, one seeded from the k = 9 kills) found none. A longer or systematic k = 8 search decides V = 19.
4. **Re-plan before more Fable time goes into the grid game.** This is Bear's decision. The cases where the tiling LP is not tight, or a weighted or averaged version of P over the paths that really arise, are the natural candidates.
