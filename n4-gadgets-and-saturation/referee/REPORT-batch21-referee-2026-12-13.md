# Referee report — batch 21 (P428 Fable, P430, P429), 2026-12-13

Package: `batch21-review-2026-12-13-pkg.zip`, SHA256 `e4e1a749bf76273d486cb74e452bc9ffd5c2ec18948c7beb020c528cfd93580d` (computed here; compare with the value sent with the file). `sha256sum -c MANIFEST.sha256`: all 164 files OK.

Referee code and logs: `referee-batch21-2026-12-13.zip`. From the unpacked zip, `PKG=<unpacked package folder> sh run_all.sh` reruns everything in any folder; `sh run_all.sh <stage>` runs one stage (stages listed in its header and in its README). It needs python3 with numpy, scipy and python-sat, plus git, make, a C compiler and bc (the `tools` stage clones and builds CaDiCaL and drat-trim at the commits named below).

**Where it ran:** the Anthropic cloud container (2 cores, 7 GB; python 3.13, numpy 2.5.3, scipy 1.18.1, python-sat 1.9.dev27). Bear's laptop was not used.

**What is my own code** (`code/`, written for this review; it imports nothing from the package):
- `r21lib.py`: chirotope from a mask, Cramer positivity, crossing pairs, cells (built in the **primal** picture: positive 4-subsets of a 6-set joined when they share 3 labels; must be one cycle), rows, minors, 3-term GP test, determinant signs of integer vectors, and an exact LP.
- The exact LP solves the **primal and an explicitly written dual LP separately** (HiGHS), rounds both to rationals, checks the primal point against every row and the box in Fractions, and evaluates the dual bound 2Σ|y| + ‖c − Aᵀy‖₁ in Fractions. A value is called exact only when the two agree. This is a different route from lp20 (which reads the primal's marginals). Every LP in this review was exact.
- `enc21.py` / `lev21.py`: own CNF (triples in **lex** order; enc20 uses colex, b422 lex with another layout), pysat CardEnc cardinality (sequential counter / totalizer, not an own totalizer), own level driver; every model's crossing set is recomputed from the mask and asserted.
- `gadgets21.py`: own gadget lists (blocks, R6 at every shift, end gadgets) and an exact bitmask branch-and-bound packing (cross-checked against scipy `milp` on 400 random tables: 0 differences).
- Item scripts `item1_dend.py`, `item2_r6.py`, `item3_pack.py`, `item4_peel.py`, `item5_split.py`, `item5_n8.py`, `item5b_fb.py`, `item6_maxU14.py`, `validate21.py`, `summ5.py`, `drat21.sh`.
- Third-party: CaDiCaL (built from github.com/arminbiere/cadical, commit `e4d9bd93…`) for the proof-producing solves; **drat-trim** (github.com/marijnheule/drat-trim, commit `2e3b2dc0…`, the same commit as batch 20) as the only proof checker; pysat's CaDiCaL 1.9.5 / Glucose 4 for enumeration.
- Package code was used only as an **oracle** once: lp20 against my LP on 60 N = 12 chirotopes (0 differences, `logs/validate21.log`). Package files were otherwise used as data only (masks, hard-table lists).

**Validation of my library** (`logs/validate21.log`): on random real configurations (N = 6, 8, 10, 12), positivity from my Cramer test equals "one-signed SVD null vector" on all 19,225 four-sets, and every cell is a single cycle (asserted); the Cramer identity Σλ_k g_k = 0 holds numerically with the right σ.

---

## 0. Headline

- **(D-end) is REFUTED, also for real planar paths.** All four P428 chirotopes reproduce exactly with my own code: Φ(γ) = 64/3, (Φ(γ_L), Φ(γ_R)) = (11, 12), (11, 12), (11, 12), (12, 12), so d_L, d_R = 31/3, 28/3 (three) and 28/3, 28/3 (one), all > 9 = n − 2. **The integer vectors from P431 give exactly these four masks** (my own exact integer determinants, 0 differing bits, no zero determinant). So (D-end) fails at both ends on real generic planar paths with N = 12, not only on abstract chirotopes. My random-phase sample found **5 more** both-ends failures (all Φ = 64/3). (E_LP) is not affected (Φ = 64/3 ≤ 25).
- **Lemma R6 and the corner lemma are PROVED** (paper reduction checked; exhaustive part redone with my own brute-force enumeration of the 6-label chirotopes, 11,904, which I also showed to be exactly the realisable set). One wording slip (§2).
- **Table-only packing with R6 gadgets: sound; counts CONFIRMED** (709/793, 22/22, 33,553/36,114), **and by a second route:** my own level enumeration with blocks + R6 gadgets in the blocking clauses leaves exactly the same residue as sets (84 at N = 10, 0 at N = 11, 2,561 at N = 12), and **all its UNSATs are drat-trim VERIFIED** (13 at N = 11, 17 at N = 12).
- **(E_LP) at N = 11 now has a proof with no LP at all:** SAT level formulas with gadget clauses (drat-trim verified), Lemma G and Lemma R6 (an LP-free finite check). Computer-assisted; it uses no N = 9 result and no chirotope list.
- **One real error:** Lemma E′ at N = 8 leaves **8 of 28** hard tables, not 0. P428's W4 cell read the batch-20 referee's N = 8 files (lists of pairs) as 0/1 vectors; its own log even shows Lemma E leaving 0 at N = 8, against the referee's 13. So the W4 prediction "halved at N = 8 and N = 10" **FAILED** at N = 8 (13 → 8). The N = 10, 11, 12 counts (60, 6, 2,484) are right. Nothing proved depends on it.
- **(PEEL), (SUB), (LOCAL) obstructions: CONFIRMED** exactly, and the (PEEL) one more strongly: on all 30 chirotopes, **no end LP saves anything at any state reachable by removing 1 or 2 end vertices at a time from either end**, not just along the orders tested.
- **(SPLIT) survives my kill tests:** no failure on all 28,985 N = 8 chirotopes with U ≥ 10 (own complete enumeration) and on 6,911 + 1,058 random-phase N = 12 chirotopes chosen differently from P428's (7,948 of them not in P428's samples). **Not proved.** It implies (E_LP) at N **without** any hypothesis at N − 2 (via Lemma E), so it is not an induction step by itself (§5c).
- **P429:** the wrapper uses the referee's code unchanged; the max-U search is right; my own encoding gives max U = 61 at N = 14 with **Σy ≥ 62 UNSAT, drat-trim VERIFIED**; my own enumeration reproduces P429's hard counts at u = 61…53 exactly. With R6 gadgets in the level clauses, the N = 14 levels u = 61…50 leave **326 hard tables instead of 32,088** (11,855 models instead of 40,806), and only **64** of them also fail Lemma E′.
- **Process:** P428 misreports one prediction (W4 at N = 8, from the data bug); otherwise the records match the prereg. P429's disclosed errors are as described, and the corrected totals are right (I re-added them). P430: as preregistered, confirmed.

---

## 1. Item 1 (OWN) — the (D-end) counterexamples and their realisation

Script `item1_dend.py`, log `logs/item1_dend.log` / `.json`. For each mask: 3-term GP (my own test), crossing pairs, cells, minors (my own `restrict`), exact LPs (primal point = dual bound in Fractions), and the P431 vectors.

| mask (prefix) | U | Φ(γ) | a_L, ℓ_L | U(γ_L), Φ(γ_L) | a_R, ℓ_R | U(γ_R), Φ(γ_R) | d_L | d_R | GP | vectors → mask |
|---|---|---|---|---|---|---|---|---|---|---|
| 0xaa95c535a9f0e751d652… | 26 | 64/3 | 11, 11 | 15, 11 | 10, 10 | 16, 12 | 31/3 | 28/3 | ok | **identical** |
| 0xaa95c535a9f0e751d652…d4da… | 26 | 64/3 | 11, 11 | 15, 11 | 10, 10 | 16, 12 | 31/3 | 28/3 | ok | **identical** |
| 0xaa95c535a9f0e7519652… | 26 | 64/3 | 11, 11 | 15, 11 | 10, 10 | 16, 12 | 31/3 | 28/3 | ok | **identical** |
| 0xaa954d35a9b0e755ba52… | 28 | 64/3 | 12, 10 | 16, 12 | 12, 10 | 16, 12 | 28/3 | 28/3 | ok | **identical** |

- Every value is exact (dual bound = exactly feasible primal point). d_e is also bounded rigorously as (exact primal value of Φ(γ)) − (exact dual bound of Φ(γ_e)), so the failure does not depend on any rounding.
- U = a_e + U(γ_e) at both ends on all four (a check of the minor map).
- The first three share one table, equal to P428's listing for W7 index 818. The fourth has another table (U = 28).
- (SPLIT) holds on all four: min_e (ℓ_e + Φ(γ_e)) = 22 ≤ 25.
- **Realisability:** for the P431 integer vectors, det(g_a, g_b, g_c) was computed exactly (Python integers) for all 220 triples. None is 0, and the sign pattern equals the mask bit for bit on all four. So each mask is the chirotope of a real generic planar path g_0 … g_11.

**Verdict: (D-end) is REFUTED at both ends at N = 12, for abstract chirotopes and for realisable ones (real planar paths).**

---

## 2. Item 2 (OWN) — Lemma R6, the corner lemma, Lemma E′

### 2a. The reduction to six labels (on paper): correct
Fix 0 ≤ a ≤ n − 5 and W = {a, …, a + 5}. For 1 ≤ i, i + 2 ≤ j ≤ 5 the 4-set of the pair (a + i, a + j) is {a + i − 1, a + i, a + j − 1, a + j} ⊂ W.
- Positivity of a 4-set S and σ_S (hence ι_S) use only χ on the four triples inside S.
- The cell of W is the set of positive 4-subsets of W. Its cycle structure ("share 3 labels") is computed from those members alone. So the cell, its cyclic order and ι on its members depend only on γ|W.
- The order-preserving relabelling W → {0, …, 5} keeps χ on sorted triples and sends the pair (a + i, a + j) to the pair (i, j) of the 6-label path (same 4-set).
- If γ|W has χ(a, a+1, a+2) = −, use −γ|W: positivity and the cell are unchanged, σ and ι change sign, and the row condition is symmetric under a global sign (rows come with both signs). Rotating or reflecting the cyclic order keeps "alternating along the cycle" (up to the global sign).
- A row with coefficients ±ι on the four sets gives Σ ι η ≤ 2 on Q(γ) for every chirotope with those four pairs crossing.

So an exhaustive check of the 6-label chirotopes with χ(012) = + is a proof for every n and every shift. **The reduction is correct.**

### 2b. Exhaustive part (`item2_r6.py`, `logs/item2_r6.log`)
- **Own enumeration:** all 2¹⁹ sign vectors with χ(012) = +, filtered by the 30 three-term GP relations (numpy): **11,904**.
- **Independent check that this is the right set:** 200,000 random real configurations of 6 vectors, normalised to χ(012) = +, realise **exactly** these 11,904 (every one is hit; none outside). So at N = 6 the GP set equals the realisable set, as it should.
- For each of the 15 four-subsets E of the six pairs {13, 14, 15, 24, 25, 35}: the number of chirotopes with all of E crossing, an LP-free test (are the four sets one alternating row of the cell with coefficients ±ι?), and my exact LP of Σ_E ι η.

| E | all cross | single row, coefficients ι | LP values |
|---|---|---|---|
| **G1 {13,14,15,25}** | 12 | 12 | 2 (12) |
| **G2 {13,15,24,25}** | 12 | 12 | 2 (12) |
| **block {14,15,24,25}** | 60 | 60 | 2 (60) |
| **G2′ {14,15,24,35}** | 12 | 12 | 2 (12) |
| **G1′ {14,15,25,35}** | 12 | 12 | 2 (12) |
| {13,14,15,35} | 2 | 1 | 2 (1), 4 (1) |
| {13,15,24,35} | 2 | 1 | 2 (1), 4 (1) |
| {13,15,25,35} | 2 | 1 | 2 (1), 4 (1) |
| {13,14,25,35} | 2 | 0 | **4 (2)** |
| {13,14,15,24}, {13,14,24,25}, {13,14,24,35}, {13,24,25,35}, {14,24,25,35}, {15,24,25,35} | 0 | — | — |

- **Lemma R6: CONFIRMED and PROVED.** Exactly the five sets G1, G2, block, G2′, G1′ are table-only gadgets, each a single alternating row with coefficients ι on every chirotope containing it. Counts 12, 12, 60, 12, 12 as claimed.
- **Mirror:** x → 5 − x sends G1 to G1′ and G2 to G2′ (checked).
- **Corner lemma: CONFIRMED.** No chirotope has all five of (1,3), (1,4), (1,5), (2,4), (2,5); (1,3), (1,4), (2,4) never all cross. The five 4-subsets of the corner pairs are: two contain {13, 14, 24} (never), and the other three are exactly G1, G2 and the block. "The end LP on them is exactly 2": ≤ 2 by the row; ≥ 2 because η = ι on two of the four sets and 0 elsewhere is always in Q.
- **Wording slip (E2):** the record says the remaining four sets "depend on the chirotope (value 2 on some, 4 on others)". In fact {13, 14, 25, 35} has value 4 on **both** of its chirotopes. Three are chirotope-dependent and one never saves. P428's own notebook output (cell W6a) shows `{'4': 2}` for it. No effect.

### 2c. Lemma E′ (on paper): correct
ℓ_e is the max over Q(γ) of Σ_{E_e} ι η. Take a family of pairwise crossing-disjoint gadgets made only of end pairs: band blocks and at most one corner gadget (G1 or G2 at a = 0 on the left; G1′ or G2′ at a = n − 5 on the right; these are end pairs, i ≤ 2 resp. j ≥ n − 1). Each gadget is one row with coefficients ±ι, so its four terms sum to ≤ 2. Every other end term is ≤ 1. So ℓ_e ≤ a_e − 2b′_e. G1 and G2 overlap (13, 15, 25), so at most one corner gadget fits per end. P428's rule "blocks next to a corner gadget start at j ≥ 6" is the same as pair-disjointness (a block at j = 4 or 5 shares (1,5) or (2,5) with G1 and G2). **Lemma E′ is PROVED.** With (E_LP) at N − 2 it settles every table with min_e(a_e − 2b′_e) ≤ n − 2.

---

## 3. Item 3 (OWN) — table-only packing with R6 gadgets; Lemma E′ counts

### 3a. Soundness: yes
Let a table T have k ≥ need(U) = ⌈(U − B(n))/2⌉ pairwise crossing-disjoint gadgets. Each is a Lemma-G block (j ≥ i + 3) or one of G1, G2, G1′, G2′ at some shift. Then, for every chirotope with table T and every η ∈ Q, Σ ι η ≤ 2k + (U − 4k) = U − 2k ≤ B(n): each gadget's four terms are one row with coefficients ±ι, and the rest are ≤ 1. Disjointness is needed only so that the 4k pairs are distinct. **Sound.**

### 3b. Hard-table lists used
- N = 8, 9, 10, 11: **my own level enumeration** (blocks only): 28, 0, 793, 22 hard tables. N = 10 and 11 are **equal as sets** to the package's lists. (`logs/lev_N*_blocks.log`)
- N = 12: the package's union `w7_N12_x{0,1,2}_tables.json` (33,630 + 2,478 + 6 = 36,114). Its sorted-set sha256, computed as in batch 20, is **5e19485a…fc25 = the batch-20 referee's (drat-verified) hard set**.

### 3c. Counts (`item3_pack.py`, `logs/item3_pack.log`)

| N | hard (blocks only) | certified with R6 gadgets | still hard | Lemma E leaves | **Lemma E′ leaves** | P428 says (E′) |
|---|---|---|---|---|---|---|
| 8 | 28 | 23 | 5 | 13 | **8** | 0 ✗ |
| 10 | 793 | **709** | 84 | 237 | **60** | 60 ✓ |
| 11 | 22 | **22** | 0 | 22 | **6** | 6 ✓ |
| 12 | 36,114 | **33,553** | 2,561 (2,559 short by 1, 2 by 2) | 11,109 (10,905 + 204) | **2,484** (2,478 + 6) | 2,484 ✓ |

- Packing counts: **CONFIRMED** at N = 10, 11, 12.
- Lemma E′ counts: **CONFIRMED at N = 10, 11, 12; WRONG at N = 8** (8, not 0). The 8 tables all have U = 10 and a_L = a_R = 6 with no band block and no corner gadget at either end (listed in `logs/item3_pack.log`). Cause, from P428's cell W4 (notebook cell 18): at N = 8 it read `lev8_u*_hard.json`, which the batch-20 referee wrote as lists of pairs (`levels20.py` line 64), and zipped them with the pair list as if they were 0/1 vectors. Its own log line for N = 8 shows `old_excess_0: 28`, i.e. Lemma E leaving 0 of 28, against the referee's `band20.log` (13). At N = 10, 11, 12 it read `own_hard_N*.json` (0/1 vectors) and is right.

### 3d. A second route: level enumeration with R6 gadgets in the blocking clauses
`lev21.py N r6`: level u gets the clause ¬(all pairs of need disjoint gadgets) when a model's table has them (blocks or R6 gadgets), and the exact-table clause otherwise.

| N | hard tables left | equal as a set to the packing residue | UNSATs drat-trim verified |
|---|---|---|---|
| 10 | 84 | **yes** | (not proof-logged) |
| 11 | **0** | yes | **13/13** (u = 21…32 and Σy ≥ 33) |
| 12 | 2,561 | **yes** | **17/17** (u = 26…41 and Σy ≥ 42) |

At N = 12 the whole enumeration took about 5.5 minutes in Python: 3,283 gadget clauses + 2,561 hard tables = 5,844 models, against 2,405 + 36,114 = 38,519 models with blocks only (the batch-20 referee's run, from its level table). (`logs/lev_N12_r6.log`, `logs/drat_N12_r6.log`)

### 3e. Is (E_LP) at N = 11 now proved with no LP? **Yes (computer-assisted).**
- Every chirotope with χ(012) = + on 11 labels and U = u > B(10) = 20 satisfies the base CNF and "Σy = u". At every level u = 21…32 the formula plus the added clauses is UNSAT (drat-trim verified), and Σy ≥ 33 is UNSAT (verified). So every such chirotope violates an added clause, i.e. its table contains need(u) disjoint gadgets. No table was left hard.
- Each gadget is certified by Lemma G (proved, batch 17) or Lemma R6 (proved above by a finite combinatorial check: one alternating row with coefficients ι; no LP).
- So Φ(γ) ≤ U − 2·need(U) ≤ B(10) for every chirotope on 11 labels, with no LP, no chirotope list and no N = 9 input.
- Caveats: the CNF is my code (read it: `enc21.py`, `lev21.py`); the 3-term GP clauses are necessary conditions only (a superset, which is the safe direction). N = 11 is odd and is not needed by the direct route, which uses even N = 2k + 2.

---

## 4. Item 4 (OWN) — (PEEL), (SUB), (LOCAL)

Script `item4_peel.py`, log `logs/item4_peel.log`. State (l, r) = the minor on labels l … N − 1 − r. At every state with ≥ 5 labels, for each end and k ∈ {1, 2}: a^(k) and ℓ^(k) (exact local LP on the pairs whose 4-set meets the k end vertices). Ψ (two-vertex) and Ψ_mix (one or two) by recursion, base Φ = U for 4 labels and 0 for 3.

- **The chirotope given in full,** `0xaa752ada…13a`: U = 26, **Φ = 94/5** (exact), Φ(γ_L) = 13, Φ(γ_R) = 12. All **16** two-vertex orders give 26 (listed; LLLL = 11 + 7 + 4 + 3 + 1). **Ψ = Ψ_mix = 26.** At **every one of the 55 reachable states, for both ends and both k, ℓ = a**: no band has any saving anywhere, in any order, one or two vertices at a time. **CONFIRMED**, more strongly than claimed (P428 checked the orders; this checks every state).
- **All 30 shipped (PEEL) chirotopes** (masks used as data): 30 distinct, on **14** tables, all satisfy GP; Φ ∈ {164/9, 56/3, 94/5, 19, 252/13} (fractional on 16), **Ψ = Ψ_mix = 26 = U** on all 30, and the same "no saving at any state, k = 1 or 2" on all 30. **CONFIRMED.**
- **(SUB) at N = 8,** `0xab4b9968caccca`: U = 13, Φ = 7, and with objective ι on T′ = {13, 14, 15, 16, 17, 26, 35, 37, 47, 57} only, the exact value is **10 > 9 = B(7)**. **CONFIRMED.**
- **(LOCAL) at N = 10,** `0xaa56934a9a36cb54592c7d6ac54ec6`: GP ok, U = 17, Φ = 13, a_L = a_R = 8, ℓ_L = ℓ_R = 8 > 7, Φ(γ_L) = Φ(γ_R) = 7. (LOCAL) fails at both ends; (SPLIT) holds (15 ≤ 16). **CONFIRMED.**

---

## 5. Item 5 — (SPLIT)

### 5a. Kill tests (OWN), chosen differently from P428
Chirotopes drawn as **random-phase SAT models** (Glucose 4 with fresh random phases on every draw; distinct models only), my own CNF, my own exact LPs. (SPLIT) margin = B(n) − min_e (ℓ_e + Φ(γ_e)), computed with exact values (all were exact).

| set | how drawn | chirotopes | new (not in P428's samples) | (SPLIT) failures | min margin | (LOCAL) both ends fail | (D-end) both ends fail |
|---|---|---|---|---|---|---|---|
| A: the 2,484 Lemma-E′ tables at N = 12 | ≤ 3 per excess-1 table, ≤ 30 per excess-2 table | 6,911 (all 2,484 tables) | 5,890 | **0** | 1 | 1,545 (margin ≥ 8/3 on them) | **5, all new** |
| B: levels u = 26…41 at N = 12, any table | ≤ 80 per level | 1,058 (951 on block-certified tables, 107 on hard ones) | 1,058 | **0** | 3 (also 3 on block-certified) | 0 | 0 |
| N = 8, complete | every chirotope with U ≥ 10 (own enumeration) | 28,985 | — | **0** | 1 | 1 (`0xa9654c75463ec6`) | 0 |

- The only margin-1 chirotope in set A is also in P428's sample (`0xaaaad535…ab52a`, U = 26, Φ = 24, ℓ_L = ℓ_R = 8, Φ(γ_L) = Φ(γ_R) = 16).
- The 5 new (D-end) both-ends failures all have Φ = 64/3 and Φ(γ_e) ∈ {11, 12} (`logs/item5_split_A.summary`). Every (D-end) failure seen in this round has Φ = 64/3.
- Max Φ: 24 (set A), 22 (set B) — consistent with batch 20.

- The N = 8 run (`item5_n8.py`, `logs/item5_n8.log`) also gives: 110,074 chirotopes with U = 9 and 27,997 / 823 / 164 / 1 with U = 10 / 11 / 12 / 13 (total 28,985 with U ≥ 10, as batch 20); max Φ 8; (PEEL) holds with Ψ ≤ 9, Ψ = 9 on exactly 2; (D-end) never fails at both ends; **exactly 3 saturated chirotopes** (Φ = U = 9): `0xaab56a952ab52a`, `0x554aad6aa556aa`, `0x55556d552ab52a`. With N = 6 (exactly 2 saturated, tables {13,14,25,35} and {13,15,24,35}; `logs/item5_sat6.log`) this **confirms 1i's saturated counts**.

**Verdict on 1h: CONFIRMED as evidence** (no failure on all 28,985 at N = 8, nor on 6,911 + 1,058 random-phase chirotopes at N = 12). **Not proved.**

### 5b. Proof attempt
**No proof of (SPLIT), nor of "no chirotope with U = B(n) + 1 is free".** What I can say:
- **"Free passes to end minors" (1i): proved, correct.** If Φ(γ) = U, an optimal η has ι η = 1 on every crossing set (each term ≤ 1 and the sum is U). Its restriction to 4-sets avoiding D_e lies in Q(γ_e) (the 6-sets avoiding D_e have the same cells — Lemma E's projection) and has value U(γ_e) there. The same holds for any interval minor.
- **The excess-1 reduction (§2.4) is correct:** if ℓ_e ≤ n − 1, then Φ ≤ ℓ_e + Φ(γ_e) ≤ B(n) unless Φ(γ_e) > B(n − 2) − 1.
- **Reading of 1i "for U = B(n) + 1 the step needs exactly that the minor is not free":** with a_e = n − 1 and ℓ_e = a_e, U(γ_e) = B(n − 2), and (SPLIT) at e needs Φ(γ_e) ≤ U(γ_e) − 1. That is "a saving of at least 1", which is **stronger** than "not free" (Φ can be fractional in (U − 1, U)). Likewise "no chirotope with U = B + 1 is free" is a **necessary consequence** of (E_LP) at that level, not equivalent to it (it rules out Φ = U, not B < Φ < U).
- **A clean reduction of "free ⇒ U ≤ B(n)" for every n.** By inheritance, it would follow, by a one-line induction, from **(FB): every free chirotope has a_e ≤ n − 2 at some end.** (Then U = a_e + U(γ_e) ≤ n − 2 + B(n − 2) = B(n), since γ_e is free.) (FB) holds at N = 6: a free 6-label chirotope has U ≤ 4, and four pairs lying in both bands form the block, which is not free.
- **Probe of (FB)** (`item5b_fb.py`; a free chirotope contains no full gadget, so it suffices to look at chirotopes with a_L, a_R ≥ n − 1 and **no** block or R6 gadget, and test each for freeness by the exact LP):

  | N | candidates (both bands ≥ n − 1, no gadget) | free |
  |---|---|---|
  | 7 | 0 (complete) | — |
  | 8 | 223 (complete) | **0** |
  | 9 | 3,000 (complete) | **0** |
  | 10 | not complete: 160,000 in SAT order (stopped) + 1,868 random-phase draws | **0** |

  So (FB) holds for N ≤ 9 and on everything tested at N = 10. (At N ≤ 12, "free ⇒ U ≤ B(n)" is already a consequence of (E_LP); the point of (FB) is that it is a statement about free chirotopes and two end bands only, which might be provable for every n.) It is evidence, not a proof; it is the natural first lemma toward the smallest open piece.
- Why I did not get further: freeness couples the η values of non-crossing 4-sets across all 6-sets that contain them, and the end band of the left end spans the whole path ((1, j), (2, j) for every j), so no finite window argument of the R6 kind reaches it.

### 5c. Does (SPLIT) plus (E_LP) at N − 2 give (E_LP) at N?
**Yes, and (E_LP) at N − 2 is not even needed for this step:** Lemma E gives Φ(γ) ≤ ℓ_e + Φ(γ_e) at each end, so (SPLIT) at N alone gives Φ(γ) ≤ B(n). The record's §1 line "(LOCAL) ⟹ (SPLIT) ⟹ Φ(γ) ≤ B(n), given (E_LP) at N − 2" needs the hypothesis only for the first arrow (wording, E5).

This is also why (SPLIT) is not an induction: it is a statement at N that is **stronger** than (E_LP) at N, and it refers to Φ(γ_e) itself, not to anything bounded by the hypothesis at N − 2. Using only (E_LP) at N − 2 to bound Φ(γ_e) turns (SPLIT) into (LOCAL), which fails. An induction through (SPLIT) needs a strengthened hypothesis H(N − 2) that bounds Φ(γ_e) **below** B(n − 2) by an amount the end band can see, i.e. H(N) of the form Φ(γ) ≤ B(n) − s(γ) with:
- s ≥ ℓ_e − (n − 2) at some end, for the minor, whenever the band of γ at that end is heavy;
- s computable from data the step can control (the table near that end, or band LPs), since end-band LPs alone cannot supply it ((PEEL) fails with zero band savings everywhere);
- H checked at N ≤ 12 and provable from H at N − 2.

The data say the needed slack is there with room to spare (min margin 8/3 on the 1,545 both-ends (LOCAL) failures in set A), but no such s has been identified.

---

## 6. Item 6 — P429 (sizing)

**By reading.**
- `size429.py` imports `enc20.Enc`, `om20.Struct/Bn/need`, `levels20.max_packing` and `dend20.band_blocks` from `$REF` unchanged. The package's `tree/referee-batch20/code/` files have the same sha256 as P428's copies (om20, enc20, lp20, dend20). I cannot check the batch-20 zip hash itself (the zip is not in the package).
- Level mode: Σy = u by the totalizer outputs; block clause from `max_packing`; full exact-table clause for hard tables; Lemma E by `band_blocks`. Correct. The cap is now checked after each model (NOTE 2), so a partial level is cut at a model boundary: partial counts are rates only, as stated.
- Stop mode: a binary search that jumps past a SAT model's own U (lo = max(u, U) + 1), with an explicit final line that names only a solved stop formula. On the logged run (51 SAT, 59 SAT, 63 UNSAT, 61 SAT, 62 UNSAT) it correctly concludes 61. **Right.**
- The record's totals equal the driver's per-level rows (I re-added them: finished levels 40,806 models, 32,088 hard, 25,984 passing Lemma E; all levels 93,650 / 66,993 / 52,809 = 78.8 %; excess-1 failures 14,153 and excess-2 31 over all levels run).

**Own checks.**
- **Max U at N = 14 (`item6_maxU14.py`):** my own CNF + pysat totalizer: **Σy ≥ 62 UNSAT, drat-trim VERIFIED** (proof 138 KB, 0.5 s); Σy ≥ 61 SAT with a model whose crossing set I recomputed (U = 61, GP ok). So **3a is CONFIRMED** with a checked proof.
- **Hard counts at the top N = 14 levels (own driver, blocks only):** u = 61…53 give 1, 4, 23, 89, 333, 386, 1,652, 1,092, 5,288 hard tables, **exactly P429's** at every level (`logs/lev_N14_blocks.log`).
- **With R6 gadgets** (own driver, u = 61…50; `logs/lev_N14_r6.log`, `logs/n14_r6_lemmaEprime.log`):

| u | 61 | 60 | 59 | 58 | 57 | 56 | 55 | 54 | 53 | 52 | 51 | 50 | total |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| hard, blocks only (P429; mine equal for 61…53) | 1 | 4 | 23 | 89 | 333 | 386 | 1,652 | 1,092 | 5,288 | 2,448 | 13,868 | 6,904 | 32,088 |
| hard, blocks + R6 (mine) | 0 | 0 | 0 | 0 | 0 | 0 | 13 | 4 | 69 | 10 | 188 | 42 | **326** |
| models, blocks only (P429) | 1 | 5 | 25 | 97 | 347 | 462 | 1,840 | 1,488 | 6,172 | 3,730 | 16,557 | 10,082 | 40,806 |
| models, blocks + R6 (mine) | 1 | 3 | 13 | 26 | 81 | 144 | 356 | 528 | 1,310 | 1,637 | 3,787 | 3,969 | **11,855** |

  Of the 326, **72 fail Lemma E and 64 fail Lemma E′**; only those would need an LP (P429's route: 32,088 − 25,984 = 6,104).

**Comment on the estimate (3c).** It is labelled an estimate and its assumed ratios are printed; that is fair. Two remarks: (i) the per-model time in P429 is dominated by the clause set growing (most models are hard tables, each adding a full exact-table clause); (ii) R6 gadgets attack exactly that: at N = 12 they cut the level enumeration from 38,519 to 5,844 models and the hard set from 36,114 to 2,561; at N = 14, u = 61…50, from 40,806 to 11,855 models and from 32,088 to 326 hard tables (64 needing an LP after Lemma E′). Model counts fall about 3.4× at the measured N = 14 levels, and the growth of models per level is still steep at u = 51, 50 (3,787, 3,969), so the level part of a full N = 14 run remains a long job (a guess, not a measurement: several times shorter than P429's mid case); the LP part almost disappears. An N = 14 run should put blocks **and** R6 gadgets in the level clauses, use a cheap crossing-set check (my driver recomputes only the 66 domino sets per model), and send only tables that fail both the packing and Lemma E′ to the LP.

**3a CONFIRMED (with a DRAT proof); 3b CONFIRMED where rerun (u = 61…53); 3c: an estimate, fairly labelled; it will be too pessimistic once R6 gadgets are used.**

---

## 7. Item 7 — process

**P428 (Fable).**
- Prereg at 09:02 PT lists T1–T4 and K1–K4 only. W1–W10 are each labelled in a NOTE before they run: the command log's (UTC, end-of-cell) stamps put every W-cell after the NOTE that labels it (NOTE 1 17:05:29 → W1 17:05:54; NOTE 2 17:09:58 → W4 17:10:21, W5 17:13:38; NOTE 3 17:13:42 → W6a 17:14:06, W7 from 17:16:18; NOTE 4 17:18:26 → W8 17:20:36; NOTE 5 17:21:24 → W8b/W9 17:24:27; NOTE 6 17:27:34 → W10 17:27:57). End-of-cell stamps cannot rule out a cell started a few seconds before its NOTE; nothing suggests it.
- The biased samples ("first SAT models per table") are disclosed in the prereg, NOTE 3 and §4.1. My random-phase samples (§5a) found nothing they missed on (SPLIT); they did find 5 more (D-end) failures.
- **Misreported prediction: W4, first part.** "Missed tables halved at N = 8 and N = 10 (70 %)" is reported MET; it **FAILED** at N = 8 (13 → 8, not ≤ 6), because of the data bug in §3c. Met at N = 10 (237 → 60).
- Other predictions: I checked K1 (holds), K2 (as reported), K3 (as reported, and the post-hoc W7 failure is real), K4 (failed, side prediction met), W1, W6, W7, W10 against my own results: as reported. T1-P1/P2/P3 (certificate classes, §3 of the record) were NOT CHECKED (descriptive; LP duals are not unique).
- Deviations listed in the RESULT (N = 11 sample, N = 12 sample sizes, W9 at N = 10 dropped) are disclosed before running where they had to be.

**P429 (Opus).**
- NOTE 1: the wrong range [37, 55] (there are 66 pairs) and the print bug that claimed "Σy ≥ 56 UNSAT" untested are both real, disclosed before any result, and the run is correctly voided (`void_*`, not used). The fixed stop logic is right (§6).
- NOTE 2: the 900 s cap did not work (CaDiCaL has no interrupt); levels 48/49 were cancelled and rerun with a per-model check. Disclosed before the rerun.
- Hand-typed totals: NOTE 2's 40,756 / 31,594 / 25,931 are wrong; the RESULT corrects them to 40,806 / 32,088 / 25,984, which I re-added from the per-level rows. The "2 on 30" → 31 correction is also right. Predictions (1) FAILED, (2) UNDECIDED, (3) MET, (4) FAILED: reported correctly.
- *Same slip in my own driver, disclosed:* my first ranged N = 14 run printed a "max U … UNSAT" line in ranged mode without solving it (the value was proved separately in item 6). I stopped it, fixed the print, and reran; the voided log is kept as `logs/void_lev_N14_blocks_first_attempt.log`.

**P430 (Opus).** Prereg at 10:06, RESULT at 10:07, as preregistered; both predictions MET; my own code reproduces everything it claims (§1, §2).

---

## 8. Verdicts

| claim | verdict | reason |
|---|---|---|
| 1a (D-end) false at N = 12 | **CONFIRMED** | own exact LPs; both ends on all four; **also realisable** (P431 vectors give the masks exactly); 5 more found |
| 1b Lemma R6 | **CONFIRMED (proved)**, with a wording fix (E2) | paper reduction correct; own enumeration of 11,904 (= the realisable set); LP-free row test and own LP |
| 1c corner lemma | **CONFIRMED (proved)** | own enumeration |
| 1d Lemma E′ | **CONFIRMED WITH FIXES** | proof correct; counts right at N = 10, 11, 12; **N = 8 is 8 of 28, not 0** (E1) |
| 1e packing with R6 gadgets | **CONFIRMED** | sound; counts reproduced; second route (level enumeration with R6 clauses, drat-trim verified) gives the same residue as sets |
| 1e "(E_LP) at N = 11 with no LP" | **CONFIRMED (computer-assisted proof)** | 13 drat-verified UNSATs + Lemma G + Lemma R6 |
| 1f (PEEL) fails | **CONFIRMED**, stronger | no saving at any reachable state, k = 1, 2, on all 30 |
| 1g (LOCAL) at N = 10; (SUB) at N = 8 | **CONFIRMED** | exact |
| 1h (SPLIT) survives | **CONFIRMED as evidence; NOT PROVED** | 0 failures in my random-phase kill tests at N = 12 and on all 28,985 at N = 8 |
| 1i small facts | **CONFIRMED WITH FIXES** | free passes to minors (proved); saturated: exactly 2 at N = 6 and 3 at N = 8 (own complete enumerations); "not free" vs "saving ≥ 1" (§5b, E4) |
| 1j descriptive (§3) | **NOT CHECKED** | certificate classes depend on the LP solver's dual |
| 2 P430 | **CONFIRMED** | reproduced with independent code |
| 3a max U = 61 at N = 14 | **CONFIRMED** | own encoding, drat-trim verified |
| 3b level counts | **CONFIRMED where rerun** (u = 61…53) | own driver, equal hard counts at every level |
| 3c estimate | evidence only; fairly labelled | will be too pessimistic with R6 gadgets |
| 4 process | **CONFIRMED WITH FIXES** | E1 misreports W4 at N = 8 |

## 9. Errors (with locations)

- **E1** (real, no effect on any proof). P428 record §2.2 table, row N = 8: "left by Lemma E′: 0" → **8**. Also prereg NOTE 3 and the P428 RESULT ("Lemma E' … N = 8: 0/28"), CLAIMS 1d, and record §7 W4 ("met") → **FAILED at N = 8**. Cause: notebook cell 18 (W4) read the batch-20 referee's `lev8_u*_hard.json` (lists of pairs) as 0/1 vectors.
- **E2** (wording). P428 record §2.1: "4 depend on the chirotope (value 2 on some, 4 on others)" → 3 are chirotope-dependent; {13, 14, 25, 35} has value 4 on both of its chirotopes.
- **E3** (update, not an error). Record §0, §4.3, §8, CLAIMS 1a: "Realisability was not tested" → the four are realisable (P431's vectors, checked here).
- **E4** (wording). Record §2.4 / CLAIMS 1i, and the prompt's "smallest open piece": for U = B(n) + 1 the step needs a saving of at least 1 in the minor, which is stronger than "not free".
- **E5** (wording). Record §1: "(LOCAL) ⟹ (SPLIT) ⟹ Φ(γ) ≤ B(n), given (E_LP) at N − 2": the hypothesis is needed only for (LOCAL) ⟹ (SPLIT).
- **E6** (cosmetic). `jobs428.cmd` cell16 says "all 32 orders"; there are 16 two-vertex orders (the record says 16).

## 10. Plain answers

- **Is (D-end) refuted?** Yes, for abstract chirotopes **and** for realisable ones: four real generic planar paths with 12 vectors (P431's integer vectors, checked here exactly) have Φ(γ) − Φ(γ_e) > n − 2 at both ends.
- **Is Lemma R6 proved?** Yes: the reduction to six labels is correct, and the finite check is redone with independent code and an independently enumerated (and realisation-checked) list of 6-label chirotopes.
- **Best remaining proof route to (E_LP) for all N:**
  1. **Computation now goes further, cheaply.** With R6 gadgets in the level clauses, N = 12 needs only 2,561 tables for the LP (all already done in batch 20), and N = 11 needs none. For N = 14 (k = 6), put blocks + R6 gadgets in the level clauses and use Lemma E′ as a second filter: on the twelve top levels this already leaves 64 tables for the LP instead of 6,104. This is the surest way to add k = 6.
  2. **For every k, (SPLIT) is the statement to prove, but it is not inductive by itself.** It needs a strengthened hypothesis carrying the minor's slack (§5c). The data say the slack is large where it is needed (margin ≥ 8/3 on every both-ends (LOCAL) failure sampled), but end bands cannot see it ((PEEL) fails with zero band savings).
  3. **A small, clean first target:** (FB) "every free chirotope has a_e ≤ n − 2 at some end". With inheritance it gives "free ⇒ U ≤ B(n)" for every n, hence the necessary piece "no chirotope with U = B(n) + 1 is free". It holds for N ≤ 9 (complete) and on everything tested at N = 10 (§5b).
  4. Look for more table-only gadgets on longer windows (7–8 consecutive labels; and windows that are not intervals, e.g. {0, 1, j − 1, j, k − 1, k}) by the same exhaustive method: each one found shrinks the LP part and may suggest the slack function s.
