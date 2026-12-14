# Referee report — batch 22 (P433 Fable; P435, P431, P432, P434 Opus), 2026-12-13

**Package:** `batch22-review-2026-12-13-pkg.zip`, SHA256 `52f665c1f2b1f4d54c18ff74e7d9637e2c768004767c8cd79597e07227c1b84e` (computed here; compare with the value sent with the file). `sha256sum -c MANIFEST.sha256`: every file OK.

**Referee code and logs:** `referee-batch22-2026-12-13.zip`. From the unpacked zip, `sh run_all.sh` reruns everything (stages are listed in `run_all.sh` and `README.txt`). It needs python3 with numpy, scipy and python-sat only. It does not need the package: the few data files used (masks, integer vectors, the batch-21 referee's residual tables, P433's saturated lists) are copied into `data/`.

**Where it ran:** the Anthropic cloud container (2 cores, 7 GB; python 3.13, numpy 2.5.3, scipy 1.18.1, python-sat 1.9.dev27). Bear's laptop was not used.

**Who reviewed:** Opus 5.5 in a fresh context. P431, P432, P434 and P435 were written by Opus 5.5 too, so for those records this review is a cold read by the same model, not an independent model. Everything marked OWN below was recomputed with code written for this review.

**My own code** (`code/`; it imports nothing from the package):
- `rlib22.py`: chirotope from a mask, the 3-term GP test, Cramer positivity, crossing pairs, cells (built in the primal picture: positive 4-subsets joined when they share 3 labels; asserted to be one cycle), rows, minors, mirror image, exact integer determinants, and an exact LP. The LP solves the primal and an explicitly written dual (min 2‖y‖₁ + ‖c − Aᵀy‖₁) separately with HiGHS. Both are rounded to rationals. The primal point is checked against every row and box in exact integers. The dual bound is evaluated in Fractions; it is a valid upper bound for any y. A value counts as exact only when the two agree.
- `enc22.py`: own CNF. It uses one variable per sorted triple, every 3-term GP relation (16 forbidden sign patterns each), domino-positivity indicators, and pysat sequential-counter cardinality. It also lists the gadgets: Lemma-G blocks, R6 and R7 at every shift.
- Item scripts: `item1_cex.py`, `item2_family.py`, `item2_types.py`, `sat22.py`, `count22.py`, `tables22.py`, `fb22.py`, `cmax22.py`, `freecmax22.py`, `item4_core.py`, `item5_r7.py`, `ext22.py`, `realise22.py`, and validation `validate22.py`, `valenc22.py`.
- **Validation** (`logs/validate22.log`, `logs/valenc22.log`):
  - positivity equals "one-signed SVD null vector" on 6,900 four-sets of random real configurations;
  - the Cramer identity holds;
  - every cell is a single cycle (lengths 3, 4, 5, 6);
  - the vectorised brute force gives **11,904** six-label GP chirotopes, and `gp_ok` agrees with it on 3,000 random masks;
  - the CNF gives 192 and 11,904 models at N = 5, 6, with the y-indicators equal to the library's crossing pairs;
  - 200 random real N = 8 configurations satisfy the CNF.
- Package code was used only by reading (items 3a, 5, 7) and as data (masks, vectors, residual tables). No package code was run.

---

## 0. Headline

- **(FB) is REFUTED, also for real planar paths.**
  - All four P433 counterexamples (N = 11, 11, 12, 13) reproduce exactly with my own code. 3-term GP holds; U, a_L = a_R = n − 1 are as stated; Φ = U exactly, with a ±1 primal point checked on every row.
  - The P435 integer vectors give exactly these masks: my own exact determinants, no zero, 0 differing bits.
  - So (FB) fails for real generic planar paths at N = 11, 12, 13. One-sided (FB), (DEG1) and (DEG2) also fail for real paths (N = 7, 7, 8; realised the same way).
  - (FB) holds at N ≤ 9 (own complete runs) and at N = 10 (own complete run: 9,784 models, 0 free, 639 s).
- **Theorem S is PROVED (computer-assisted).**
  - The table of C_t is T_t, with U = k². I checked the case analysis on paper.
  - **The type argument is correct.** I redid it **abstractly, with no N at all**: all 7 · 64 = 448 six-set types pass every row, and all 8 positive domino 4-set types have η = ι. That is a finite proof for every k and t, independent of which N the types first occur at.
  - With the vectors g_i = (−1)^i (1, x_i, x_i²), the stated rule gives **η = +ι** for every t at every N ≤ 24, and in the type check.
  - Freeness was also confirmed with my own exact LP for all 27 members at N ≤ 16.
- **C_max is REFUTED at N = 9 (confirmed, OWN), and the free case already fails.**
  - The addendum mask `0x2b416ac5a4a9b4ac346ea` has: GP ok; U = 11 ≤ B(8) = 12; a_L = 8 = n, a_R = 6; Φ = U = 11 exactly (free); ℓ_L = 8. So Φ + ℓ_L = 19 > B(8) + n − 2 = 18. The given integer vectors realise it exactly.
  - My own search realised the other three masks too.
  - A complete own enumeration shows **exactly 69 free chirotopes (χ(012) = +) violating C_max at the left end at N = 9**. All have U = 11, a_L = 8, a_R = 6, three crossing corner pairs. There are **none at N = 10 or N = 11** (both complete).
  - Every one of them is a **core-case instance** of P433's step (κ = 3, x_L = 2, x_R = 0) sitting on a **tight** C_max(7) minor. The core case therefore contains genuine failures, and the step can never be closed there.
- **Classification at k ≤ 5 is established; k = 6 rests on P433's class blocking, which I find sound by reading.**
  - My own runs give exactly k saturated chirotopes, all C_t, and no saving in (0, 1), at N = 6, 8, 10 and 12. At N = 12 the run is complete: 4,835 models, smallest saving seen 2.
  - P431's counts reproduce exactly (55 / 795; 1,123 / 177,449), and so does P432's table count (19,673).
  - I did not rerun N = 14 (too slow for 2 cores with my LP-based certificates; see §3).
- **Lemma R7 is PROVED** (own enumeration: 20, 10, 24, 14 chirotopes per gadget, each mirror the same, exact LP 4 on all). **Packing counts confirmed** (2/84, 348/2,561, 16/326).
- **Errors found** (§9):
  - **E1:** P433's U = B(n) + 1 extension table runs the member t = k − 1 of the N-level family on N − 2 labels. That chirotope is −C_0 (out of range), so every last row duplicates t = 0, and **at N = 14 only C_0 was checked, not "the two outer members"**.
  - **E2:** P433 §3.1's remark that the free case of C_max survives, and next step 4 ("replace (FB) by U + a_e ≤ B(n) + n − 2"), are false at N = 9.
  - **E3:** jobs433.cmd lacks the command lines of the N = 8, 10 extension runs.
  - Minor wording points E4–E6.
- **Nothing that was proved before is affected.** The proved range is still R1\* at k ≤ 5 ((E_LP) at N ≤ 12).

---

## 1. Item 1 (OWN) — the (FB) and (DEG) counterexamples and their realisations

Script `item1_cex.py`, log `logs/item1_cex.log`. For each mask: 3-term GP, crossing pairs, arc degrees c_1…c_n, a_L, a_R, an exact LP for Φ (rational primal point and dual bound in Fractions), an exact free point (η = ι on every crossing set, checked on every row), band LPs ℓ_L, ℓ_R, and the integer vectors → mask by exact determinants.

| claim | N | mask (prefix) | GP | U | B(n) | a_L, a_R | degrees | Φ (exact) | free point | ℓ_L, ℓ_R | vectors → mask |
|---|---|---|---|---|---|---|---|---|---|---|---|
| (FB) | 11 | 0x152ada56… | ok | 15 | 20 | 9, 9 | — | 15 | ±1 | 9, 9 | **identical**, no zero det |
| (FB) | 11 | 0xad4aab55… | ok | 18 | 20 | 9, 9 | — | 18 | ±1 | 9, 9 | **identical** |
| (FB) | 12 | 0x5694ab4b… | ok | 18 | 25 | 10, 10 | — | 18 | ±1 | 10, 10 | **identical** |
| (FB) | 13 | 0x34addb6a… | ok | 21 | 30 | 11, 11 | — | 21 | ±1 | 11, 11 | **identical** |
| (DEG1) i = 1 | 7 | 0x34ae306e2 | ok | 5 | 6 | 5, 3 | 2,3,0,2,1,2 | 5 | ±1 | 5, 3 | **identical** |
| (DEG2) | 7 | 0x2873e308a | ok | 6 | 6 | 4, 4 | 3,1,2,2,0,4 | 6 | ±1 | 4, 4 | **identical** |
| (DEG1) i = 2 | 8 | 0x6b3599d4caccda | ok | 7 | 9 | 4, 4 | 2,2,4,0,2,1,3 | 7 | ±1 | 4, 4 | **identical** |

- Every value is exact, and every claimed number agrees (U, a_e, degrees). The free point is a ±1 vector in all seven cases. The dual bound is the trivial U, which suffices since Φ ≤ U always.
- The integer vectors (P435's `p435_d*.log` / `p435_e*.log`; data copy `data/p435_vectors.jsonl`) give **exactly** these masks: 0 differing bits, no zero determinant.
- **(FB) at N ≤ 10 (OWN, `fb22.py`):**
  - Candidates are chirotopes with a_L, a_R ≥ n − 1 and no block or R6 gadget. Non-free models are blocked with their class, using my own LP-restricted certificate with saving > 0.
  - N = 7: 0 candidates. N = 8: complete, 0 free (70 class models). N = 9: complete, 0 free (674). **N = 10: complete, 0 free** (9,784 models, with translate/mirror/negation variants of each certificate; 639 s).
  - The batch-21 referee had N ≤ 9 complete by another route.

**Verdict.**
- **(FB) is false for real planar paths** (N = 11, 12, 13), and holds at N ≤ 10.
- **One-sided (FB) is false for real paths** (N = 7). The N = 9 C_max masks below are further real examples with a_L = n.
- **(DEG1) is false for real paths** (N = 7 at i = 1, N = 8 at i = 2), and so is **(DEG2)** (N = 7).

---

## 2. Item 2 — Theorem S

### 2a. The table of C_t (on paper): correct
- **Positivity on a signed conic.** Four points in convex position on a conic have Radon partition {diagonals}. So the linear dependency of the unsigned vectors (1, x, x²) has signs + − + − in circular order. With signs ε the 4-set is positive iff ε alternates around the circle. The record's rule is right.
- **The linear order L = 0…2t, n…2t+1.** Labels of B = {0…2t} come first, ascending, then the rest, descending. For the pair (i, j), with S = {i−1, i, j−1, j}:
  - **both arcs in B (j ≤ 2t) or both outside (i ≥ 2t+2):** the circular order is monotone, so ε alternates iff ε_i ≠ ε_{j−1}, i.e. j − i is even;
  - **i ≤ 2t, j ≥ 2t+2:** the order is i−1, i, j, j−1, so it alternates iff ε_i ≠ ε_j, i.e. j − i is odd;
  - **i = 2t+1:** the order is 2t, j, j−1, 2t+1, and alternation forces j odd, so j − i is even;
  - **j = 2t+1:** the order is i−1, i, 2t, 2t+1, and alternation forces i odd, so j − i is even.

  This is exactly T_t.
- **The count.** The checkerboard on 1 ≤ i < j ≤ 2k+1, j − i even ≥ 2, has C(k+1, 2) + C(k, 2) = k² pairs. The flip block has 2t rows and 2k − 2t columns, both even, so half of its cells have each parity and the flip keeps the count. **U = k².**
- **OWN numbers** (`item2_family.py`, `logs/item2_family.log`). For every t at N = 6, 8, …, 24 (65 members), from the vectors with exact integer determinants:
  - table = T_t and U = k²; GP ok (checked to N = 14);
  - the mirror image of C_t is C_{k−t}, and C_0 is its own mirror (all N);
  - normalised masks equal P433's saturated lists at N = 6…14 (equal sets).

### 2b. The type argument: correct, and it closes for every N
- **The type determines everything that is checked.** B is an initial segment, so T ∩ B = the |T ∩ B| smallest labels of T.
  - T's labels appear in L as l_1…l_b (ascending), then l_6…l_{b+1} (descending). So (b, parities) fixes the relative positions on the conic and the signs.
  - So it fixes the chirotope of C_t restricted to T, relabelled in order. It is the chirotope of (−1)^{p_a}(1, x_a, x_a²) with those positions.
  - That fixes T's positive 4-sets, its cell and cyclic order, ι on its 4-subsets, and η: f(S) is the first member of S in L, and b(S) its number of B labels. All of these depend only on the type.
- **Crossing sets.** η = ι is a statement about single 4-sets. A domino set {i−1, i, j−1, j} has one of 16 types:
  - b ∈ {0, 2, 4}, with any parities of i − 1 and j − 1;
  - b ∈ {1, 3}, where i − 1 = 2t or j − 1 = 2t forces one parity.
- **OWN, abstract (no N)** (`item2_types.py`, `logs/item2_types.log`):
  - all **448** six-set types: 0 row violations (cell lengths: 224 with no positive 4-set, 84 of length 3, 126 of length 4, 14 of length 6);
  - all 16 domino types: **8 are positive and all 8 have η = ι**.

  This is a finite verification that does not depend on which N the types first appear at. So the rule lies in Q(C_t) and equals ι on every crossing set, **for every k and every t**, and C_t is free.
- **Is the set of types finite and covered?** Yes: at most 448 six-set types and 16 domino types. All of them are realisable at some N; P433 found all 448 at N ≤ 16. P433's own route (concrete N = 6…20) is also complete, because the per-type check does not depend on N. My abstract check makes this explicit.
- **Global sign.**
  - For the **vector** chirotope (no normalisation), the record's formula η_S = −(−1)^{f(S)} s(b(S)) gives **η = +ι for every t and N** (abstract check; concrete N ≤ 24).
  - The stored masks are normalised to χ(012) = +, and for t ≥ 1 the vectors have χ(012) = −1. On the stored masks the same rule therefore gives −ι for t ≥ 1. That is harmless, since −η ∈ Q too.
  - P433's cell S6 printed "η = c·ι, c = −1". That is a convention inside that cell (cell S5 tested both global signs). The record's formula, as written, is right for the vector chirotope.
- **No gap found.**

### 2c. Exact freeness for N ≤ 16 (OWN)
My own exact LP with η fixed to ι on every crossing set (not using the rule) finds a rational feasible point, checked on every row, for all **27** members at N = 6…16. In every case it is a ±1 point.

**Verdict: 1c CONFIRMED; 1d Theorem S CONFIRMED and PROVED** (computer-assisted, a finite N-independent check).

---

## 3. Item 3 — class blocking, the classification and the gap

### 3a. Soundness of class blocking (by reading `p433lib.py`, `gap433.py`, `lev433.py`, `cmax433.py`): sound
- **The certificate.**
  - A dual vector y touching the cells of a set W of 6-sets proves Φ ≤ Σ|c| − s_W, with s_W = Σ_{touched S}(|c_S| − |c_S − (Aᵀy)_S|) − 2‖y‖₁ (`local_saving`).
  - Equivalently, the LP restricted to W's cells gives the exact local saving used in `gap433`/`lev433`.
- **What s_W depends on.**
  - The rows of W, their cells and cyclic orders: these depend only on χ restricted to the 6-sets of W.
  - The positivity, domino-ness and ι of every 4-set inside W: these depend only on its own four labels' triples.
  - So any χ′ agreeing with χ on all triples inside the 6-sets of W has Φ(χ′) ≤ U(χ′) − s_W, **at any level**.
- **Levels.** In `lev433`/`cmax433` a clause made at level u needs s_W ≥ u − τ. At a lower level u′ < u this gives Φ′ ≤ u′ − s_W < τ. So **certificates are valid at every lower level**, and keeping the clauses is sound.
  - For C_max (levels K = U + a_L): Φ′ + ℓ_L′ ≤ U′ − s_W + a_L′ = K′ − s_W ≤ τ.
- **Translates.** Domino sets are translation-invariant, so a translated pattern has translated rows and crossing sets with the same saving.
- **Mirror.** x ↦ n − x maps the domino set of (i, j) to that of (n − j + 1, n − i + 1).
  - The reversed chirotope is χ′(a, b, c) = det(g_{n−a}, g_{n−b}, g_{n−c}) = −χ(n−c, n−b, n−a), because reversing three labels is an odd permutation.
  - So **v2 = v · (−1 if mir) is the right rule.** Moreover, `variants` also adds the negation of every pattern, and a global negation keeps positivity, cells and the LP value. So soundness would hold even with the opposite mirror sign.
- **Propagation** (`propagate`) is interval bound propagation on the rows with η fixed at ±1 on crossing sets. It is sound, and integral throughout. Provenance collects exactly the 6-sets whose rows were used. A conflict proves "not free" for every chirotope agreeing inside those 6-sets.
- **The gap test.** `gap433` blocks a class only when the restricted LP **saves ≥ 1 exactly**; propagation alone (which only proves "not free") is not used to block. So the gap claim is supported.
- **Gadget exclusion** (no block or R6 gadget at level U = B(n)) loses nothing: such tables save ≥ 2.

### 3b. Own enumeration at U = B(n) (`sat22.py`, `count22.py`, `tables22.py`)

| N | k | gadget-free tables (own) | chirotopes (own count) | mode | solver models | free | free = C_t | saving in (0, 1) | min saving seen | time |
|---|---|---|---|---|---|---|---|---|---|---|
| 6 | 2 | 4 | 5 | all (every chirotope, exact LP) | 5 | 2 | yes | 0 | 2 | 0.5 s |
| 8 | 3 | **55** | **795** | all | 795 | 3 | yes | 0 | **2** | 8 s |
| 10 | 4 | **1,123** | **177,449** | class (own LP certificates) | 2,537 | 4 | yes | 0 | 2 | 158 s |
| 10 | 4 | | | class + translate/mirror/negation | 713 | 4 | yes | 0 | 2 | 160 s |
| 12 | 5 | **19,673** | — | class + translate/mirror/negation | 4,835 | 5 | yes | 0 | 2 | 1,370 s |

- **Counts.** The table and chirotope counts equal P431 (55 / 795; 1,123 / 177,449) and P432 (19,673 tables at N = 12).
- **Free lists.** They equal P433's / P431's / P432's masks and my C_t (as sets).
- **N = 8, every chirotope.** Every non-free gadget-free chirotope with U = B(n) saves **at least 2** (Φ ∈ {7, 17/3, 6}), which is stronger than the claimed gap.
- **My class certificates** are my own: the support of my dual, shortened to the shortest heaviest-first prefix whose restricted LP still saves ≥ 1 exactly.
- **N = 14 not rerun.** My LP-certified class blocking is much slower than P433's propagation-first driver: at N = 12 it took 4,835 models and 1,370 s, against P433's 1,571 models and 59 s. P433's N = 14 run took 46 minutes, so mine would take many hours on two cores. I did not attempt N = 14 here. **N = 14 (k = 6) therefore rests on P433's class blocking**, which I find sound by reading (3a), and on its log: 4,093 models, 6 free = C_t, 0 gap, 0 undecided.

### 3c. P432's class blocking (by reading `p432.py`): sound
- **Propagation rules:**
  - a row whose fixed members give |f| − (#free members) > 2, or |f| > 2 with nothing free, is a conflict;
  - a row with |f| = 3 and one free member forces it to the value with c·η = −sign f, exactly ±1.
- **Provenance** is the union of the rows' 6-sets and the provenances of the forced values.
- **Use.** The class clause is added inside the per-table solver, and the table is fixed by assumptions.
- **Free** needs an exactly checked rational point. **Not free by LP** uses lib420's certificate (reviewed in batch 19).
- The `abs(f) == 3 and len(free) == 0 and False` branch is dead code and harmless.

**Verdict:**
- **1e:** CONFIRMED for k ≤ 5 by my own computation. For k = 6, sound by reading but NOT rerun.
- **1f:** no gap CONFIRMED for N ≤ 12 (own); N = 14 not rerun.
- **Rigidity at N = 8:** confirmed by combining two complete enumerations. Mine at U = 9: every gadget-free chirotope off the family has Φ ≤ 7, and gadget tables save ≥ 2. The batch-21 referee's (reviewed) at U ≥ 10: max Φ = 8. So Φ > 8 only on the three C_t. **Rigidity at N = 10** was not rerun.
- **4a (P432):** CONFIRMED.

---

## 4. Item 4 — C_max, and the addendum

### 4a. The step (on paper): the algebra is right
With c the number of crossing corner pairs ((1, n−1), (1, n), (2, n−1), (2, n)) and κ = c for c ≤ 3, κ = 2 for c = 4:
1. **ℓ_L(γ) ≤ ℓ_L(γ_R) + κ.** The left band of γ minus the corner pairs is the left band of γ_R. η restricted to 4-sets inside 0…n−2 lies in Q(γ_R) (Lemma E's projection). The corner terms are ≤ c, and ≤ 2 when all four cross: they form a Lemma-G block, since j = n − 1 ≥ i + 3.
2. **The minor's bound.** C_max(N−2) at the left end of γ_R gives Φ(γ_R) ≤ B(n−2) + n − 4 − ℓ_L(γ_R) ≤ B(n−2) − (x_L + 2 − κ). With Φ(γ_R) ≤ B(n−2) this is Φ(γ_R) ≤ B(n−2) − (x_L + 2 − κ)⁺.
3. **Lemma E at R.** Φ(γ) ≤ Φ(γ_R) + ℓ_R ≤ B(n) + x_R − (x_L + 2 − κ)⁺, since B(n) − B(n−2) = n − 2.

**Consequences.**
- **κ ≤ 2:** Φ ≤ B(n). Take x_R ≤ x_L without loss. If x_L + 2 − κ ≥ 0 the bound is ≤ B − (2 − κ). Otherwise x_R ≤ x_L < 0.
- **κ = 3:** Φ ≤ B(n) can fail only if x_L, x_R > 0 and |x_L − x_R| < 1. Correct.
- **Heavy end at L** (x_L > 0, needs Φ ≤ B − x_L):
  - "through R" works if x_R ≤ 2 − κ, provided x_L + 2 − κ ≥ 0;
  - "through L" works if x_R ≥ 2x_L + κ − 2.

  Both are sufficient conditions. When κ = 3 and x_L < 1, the exact condition through R is x_R ≤ −x_L, which is weaker than x_R ≤ −1. That is wording (E5), not an error.
- **Core case at L:** 2 − κ < x_R < 2x_L + κ − 2, as the record says. "Unlike (SPLIT), the hypothesis used on the minor is the statement itself": right.

### 4b. The core case cannot be closed: it contains counterexamples
`item4_core.py` (`logs/item4_core.log`) on the four addendum masks gives:
- U = 11; Φ = 11; ℓ_L = 8, ℓ_R = 6, so x_L = 2 and x_R = 0;
- crossing corners (1, 7), (1, 8), (2, 8), so **κ = 3**;
- core case at L: 2 − 3 < 0 < 2·2 + 3 − 2. **Yes.**
- The minor γ_R (7 labels) has Φ(γ_R) = 5 and ℓ_L(γ_R) = 5: **C_max(7) holds with equality** (10 = B(6) + 4).
- The step's bound is Φ ≤ 12 + 0 − (2 + 2 − 3) = 11, attained. The heavy-end target is Φ ≤ 10.

So the step is exact here. A tight minor plus three corner pairs produces a violation of exactly κ − 2 = 1. The core case is not a gap in the argument: it contains genuine failures, so no argument can close it for C_max as stated.

### 4c. C_max runs (OWN, `cmax22.py`): no failure at N ≤ 8; margins

| N | τ = B + n − 2 | mode | models (levels K = U + a_L > τ) | violations | min margin, exactly evaluated | notes |
|---|---|---|---|---|---|---|
| 6 | 7 | all (every chirotope with K > τ, exact Φ and ℓ_L) | 84 | 0 | **2** | margins {2: 1, 3: 83} |
| 7 | 10 | all | 2,426 | 0 | **1** | margins {1: 282, 2: 1,822, 3: 322} |
| 8 | 14 | class (certificate s_W ≥ K − τ; others exact) | 1,967 | 0 | **1** | 1,965 classes blocked, so their margin is ≥ 0; 2 exact singles, margins 3 and 1 |

- Chirotopes with K ≤ τ satisfy C_max trivially, and **tight cases exist there**: P433's free N = 7 chirotope `0x34ae306e2` has K = Φ + ℓ_L = 10 = τ, margin 0.
- So P433's complete N = 6, 7, 8 runs (0 violations) are **CONFIRMED**.
- P433's "partial N = 9 run" covered only the top levels: K = 28…24 finished and K = 23 partly. The violations sit at K = 19.

### 4d. The addendum: C_max is FALSE at N = 9 (OWN)
- **The given mask** `0x2b416ac5a4a9b4ac346ea` (`logs/item1_cex.log`): GP ok; U = 11 ≤ B(8) = 12; a_L = 8 = n, a_R = 6; **Φ = 11 = U exactly** (free; ±1 point); ℓ_L = 8, ℓ_R = 6. So **Φ + ℓ_L = 19 > 18 = B(8) + n − 2**.
  - The given integer vectors produce exactly this mask (no zero determinant).
  - The other three masks have the same numbers. I realised all four with my own search (`realise22.py`, `logs/realise22_N9.log`, exact determinants). The addendum supplied vectors only for the first.
- **Complete own enumeration of the free violators** (`freecmax22.py`):
  - N = 9: **exactly 69** free chirotopes (χ(012) = +) with U + a_L > τ. All have U = 11, a_L = 8, a_R = 6, 3 crossing corners. They include all four addendum masks. By mirror there are 69 at the right end.
  - **N = 10: none** (complete, 1,472 models).
  - **N = 11: none** (complete, 12,460 models).
  - N = 7, 8: none.
  - So among N ≤ 11 the free case of C_max fails only at N = 9.
- **So C_max as stated is dead**, already on free chirotopes, and already below the first (FB) failure. P433 §3.1's remark "the free case of C_max survives where (FB) fails", and next step 4 ("replace (FB) by the free case of C_max, U + a_e ≤ B(n) + n − 2"), are **false**: E2.

### 4e. What weaker hypothesis survives?
Write H_δ(N): Φ + ℓ_e ≤ B(n) + n − 2 + δ at each end.
- **Constant slack δ ≥ 1** survives the data: it holds at N ≤ 8, and on the N = 9 violators with δ = 1. **It cannot carry the step.**
  - Step 2 becomes Φ(γ_R) ≤ B(n−2) − (x_L + 2 − κ − δ)⁺, and step 3 becomes Φ(γ) ≤ B(n) + x_R − (x_L + 2 − κ − δ)⁺.
  - With κ = 2 (two corners, or all four) and x_L = x_R = x ≥ 1, this gives only Φ ≤ B(n) + δ.
  - So H_1 does not even yield (E_LP) at N in the symmetric two-heavy-ends case.
- **Corner-corrected slack**, δ(γ) = 1 if exactly three corner pairs cross (else 0), fits every failure seen: all 69 have κ = 3 and Φ + ℓ_L = τ + 1. But in the step the minor's own δ(γ_R) enters the bound: Φ(γ) ≤ B + x_R − (x_L + 2 − κ − δ(γ_R))⁺. With κ = 2, x_L = x_R and δ(γ_R) = 1 this again gives B + 1. **Not closed either.**
- **One-end form** ∃e: Φ + ℓ_e ≤ B + n − 2. It holds on all 69 (at the right end, 11 + 6 = 17). But it is not inductive: the step needs the minor's left end specifically, and "some end" of γ_R does not supply it.
- **Restricting to large U** (e.g. C_max for U ≥ B(n)) is not refuted by any data (complete at N ≤ 8; the referee's N = 8 and N = 12 data; every N = 9 violator has U = B − 1). But applying it to γ_R needs U(γ_R) = U − a_R ≥ B(n−2), i.e. a_R ≤ n − 2. That is exactly the case Lemma E′ already settles. So it adds nothing to the step.
- **A slack depending on U as well as ℓ_e.** For free chirotopes Φ = U, so any slack must be ≥ U + a_e − (B + n − 2) on free γ. That is 1 at N = 9 and ≤ 0 at N ≤ 8 and N = 10, 11 (complete free enumerations here).

  The surviving, non-inductive statements are "free ⟹ U ≤ B(n)" (all data) and (SPLIT) (not refuted, not inductive). **I see no inductive hypothesis of the C_max shape that survives and closes.**

  The structural reason is visible in the step. It must bound Φ(γ_R) below B(n−2) by the excess x_R of γ's right band, which γ_R cannot see. C_max tried to get that slack from γ_R's left band. The N = 9 chirotopes show the corner pairs can supply the whole difference while γ_R is tight.

**Verdict:**
- 1h step algebra CONFIRMED (one wording point, E5).
- **C_max REFUTED** (N = 9, free, realisable).
- The core case is exactly where it fails.
- Runs at N = 6, 7, 8 CONFIRMED (margins above).

---

## 5. Item 5 (OWN) — Lemma R7

### 5a. Exhaustive part (`item5_r7.py`, `logs/item5_r7.log`)
Own CNF on 7 labels (χ(012) = +) with the six pairs as unit clauses gives **every** chirotope with the six crossing. My exact LP of max Σ_H ιη is taken over Q of the 7-label chirotope.

| H | pairs | chirotopes | LP value | mirror |
|---|---|---|---|---|
| H1 | 13, 14, 15, 16, 26, 36 | 20 | 4 (all 20) | H1′ |
| H2 | 13, 14, 16, 25, 26, 36 | 10 | 4 (all) | H2′ |
| H3 | 13, 14, 16, 26, 35, 36 | 24 | 4 (all) | H3′ |
| H4 | 13, 15, 16, 24, 26, 35 | 14 | 4 (all) | H4′ |
| H1′–H4′ | as listed in the record | 20, 10, 24, 14 | 4 (all) | H1–H4 |

The reduction to 7 labels is the same as R6's, which was reviewed in batch 21:
- the six 4-sets lie in 7 consecutive labels;
- Q(γ) projects into Q(γ|window);
- the global sign is free.

So **Lemma R7 is PROVED** (computer-assisted).

### 5b. Completeness of the gadget search (by reading `gad433.py`, `gadall433.py`)
- **What it tests.** For each window type (composition of M labels into runs, up to mirror), candidate pair sets E are taken by increasing size. A candidate is skipped if it contains a gadget or a "never" set, or lies inside a "dead" set.
- **Dead sets.** If η = ι on E is feasible for some chirotope (exact point), E is dead. The greedily grown free part F_z is dead too: its subsets are feasible on the same chirotope.
- **Clauses.** A non-free certificate on W gives the clause NOT(pattern on W) OR NOT(all z_p, p ∈ E_W). This is valid for every candidate E′ ⊇ E_W:
  - propagation is monotone in the fixed set;
  - for the LP path, adding a ±1 objective term on a touched set S changes its contribution from −|a_S| to 1 − |ι − a_S| ≥ −|a_S|, so the saving can only grow.
- **Minimality and completeness.** Minimality follows from the size order. Undecided raises an assertion, so a finished window has none. All 10 six-label and 23 seven-label window types report `complete: true`, and the counts of types are right.
- **Scope.** The search is complete for **minimal gadgets of ≤ 7 pairs whose saving is certified by the cells inside the window**. A set that saves only through cells reaching outside its 7-label support is not covered, as the record says ("windows of 8 labels were not searched").

### 5c. Packing counts on the batch-21 referee's residues (OWN; exact max disjoint packing by `milp`)

| N | residue | certified by blocks + R6 (control) | **with R7 added** | still hard | short by |
|---|---|---|---|---|---|
| 10 | 84 | 0 | **2** | 82 | 1: 82 |
| 12 | 2,561 | 0 | **348** | 2,213 | 1: 2,211, 2: 2 |
| 14 (u = 61…50) | 326 | 0 | **16** | 310 | 1: 308, 2: 2 |

**Verdict: 1i CONFIRMED** (lemma proved; completeness claim correct as scoped; counts exact). P435 (c) CONFIRMED.

---

## 6. Item 6 — the U = B(n) + 1 step

**The reading is right.**
- Let U = B(n) + 1 and a_e = n − 1. Then U(γ_e) = B(n − 2).
  - If γ_e is not free, the gap at N − 2 gives Φ(γ_e) ≤ B(n−2) − 1. Lemma E gives Φ(γ) ≤ (n − 1) + B(n−2) − 1 = B(n).
  - If γ_e is free, it is saturated, hence ±C_t (classification at N − 2). Then the extension check at N gives Φ(γ) ≤ B(n) − 1.
- The level U = B(n) + 1 has three cases:
  - **some a_e ≤ n − 2:** Lemma E′ (or Lemma E) with (E_LP) at N − 2 settles it;
  - **some a_e = n − 1:** the reduction above;
  - **a_L, a_R ≥ n:** open.
- **Needs.** The reduction needs the classification and the gap at N − 2 (known for N − 2 ≤ 14, the k = 6 part via P433's class blocking), and the extension check at N.

**The case a_L, a_R ≥ n.**
- Here U(γ_e) ≤ B(n−2) − 1 at both ends, and Lemma E gives only Φ ≤ ℓ_e + Φ(γ_e) ≤ U.
- One needs a total saving ≥ 1 at some end, i.e. (a_e − ℓ_e) + (U(γ_e) − Φ(γ_e)) ≥ 1: either a band saving, or a non-free minor that saves a whole unit.
- So it needs at least "no chirotope with U = B(n) + 1 is free", plus a gap statement for minors **below** B(n−2) ("a non-free minor with a heavy band saves ≥ 1"), which is not known.
- The N = 9 free chirotopes with a_L = n show that free chirotopes with a band of n pairs exist (at U = B − 1). The case is not vacuous in general.
- At N ≤ 12 the whole level is already covered by (E_LP), so the reduction adds nothing new there. It would matter at N ≥ 14.

**Extension counts (OWN, `ext22.py`).** Minor fixed to the vector chirotope C_t on N − 2 labels; one representative per ± pair.

| N | t (on N − 2 labels) | extensions | free | max Φ | Φ histogram | (SPLIT) fails at L | at R | both | min B − Φ | min (SPLIT) margin |
|---|---|---|---|---|---|---|---|---|---|---|
| 8 | 0 | 2 | 0 | 8 | 8: 2 | 0 | 0 | 0 | 1 | 1 |
| 8 | 1 | 39 | 0 | 8 | 6: 38, 8: 1 | 12 | 0 | 0 | 1 | 1 |
| 10 | 0 | 3 | 0 | 15 | 15: 3 | 0 | 0 | 0 | 1 | 1 |
| 10 | 1 | 599 | 0 | 15 | 13: 598, 15: 1 | 12 | 0 | 0 | 1 | 1 |
| 10 | 2 | 184 | 0 | 41/3 | 13: 173, 11: 10, 41/3: 1 | 79 | 0 | 0 | 7/3 | 1 |

These equal P433's rows exactly, including the Φ histograms and the (SPLIT) counts.

**Error E1.** P433's rows "N = 8, t = 2", "N = 10, t = 3", "N = 12, t = 4" and "N = 14, t = 5" run t = k − 1 of the **N-level** index on N − 2 labels. There the order 0…2t, then M − 1 is monotone, and that circular order is the reverse of C_0's. So it is **−C_0**.
- I checked C_{k′} = −C_0 for M = 6, 8, 10, 12, and that P433's own `ext_N{8,10,12}_t{last}.jsonl` equal the t = 0 files as sets.
- At N ≤ 12 every genuine member was also run, so completeness there holds; the table has one duplicated row per N.
- **At N = 14, "t = 0 and t = 5" is one member, C_0, run twice.** The outer member C_4 (and its mirror C_1) and C_2, C_3 were not checked. The record's "complete for … the two outer members at N = 14" (§3.4) and CLAIMS 1g's "at N = 14 only t = 0, 5" should read "at N = 14 only C_0".

**Verdict: 1g CONFIRMED WITH FIXES** (reading right; counts right at N = 8, 10; E1 at N = 14).

---

## 7. Item 7 — P431, P432, P434 (by reading, plus counts)

- **P431** (`p431b.py`): correct as a complete enumeration.
  - Gadget clauses; per-table chirotope enumeration with exact blocking on the triple variables; lib420 certificate < U means not free; free needs an exact point; 0 undecided.
  - **My counts equal its counts**: 55 / 795 at N = 8; 1,123 / 177,449 at N = 10. My saturated sets equal its sets.
  - 3a (the (D-end) realisations) was already confirmed by the batch-21 referee.
- **P432:** class blocking sound (3c). 19,673 tables at N = 12 reproduced exactly; 5 saturated = C_t reproduced (5).
- **P434** (`lev434.py`):
  - **Band clause.** NOT(band at e equals the current band) is added only when a_e − 2b′_e ≤ n − 2.
    - a_e and b′_e are functions of the band pattern alone, since `end_gadgets` uses only band pairs.
    - So every chirotope with that band has ℓ_e ≤ n − 2 (Lemma E′), and Φ ≤ ℓ_e + Φ(γ_e) ≤ B(n) by (E_LP) at N − 2 (proved for N − 2 ≤ 12).
    - The clause is level-independent. **Sound.**
  - **Gadget and hard clauses:** as in the reviewed lev21.
  - **Cubes.** They fix K y-variables to each of the 2^K patterns, and c % 2^K == c selects exactly one pattern. So **cubes partition a level**, and a table lies in exactly one cube.
  - **The N = 12 control** is set-equality with a separately computed expected residue: batch-20 hard ∩ no block/R6 packing ∩ E′ fails at both ends. An over-blocking bug would lose tables and break the equality, and the even/odd split matches too. **This supports the implementation.**
  - **The estimate** (~70 Instabox core-hours, ~12 h wall) is fairly labelled. It is heavy-tailed, and seven levels are not sampled.
  - Two changes now look worth testing before a full run: R7 in the gadget clauses (it certified 16 of 326 at the top levels) and class blocking with local LP certificates. P433's N = 10 (E_LP) re-proof took 4,866 models.

**Verdict:**
- 3b: CONFIRMED.
- 4a: CONFIRMED (tables, saturated list).
- 5a, 5b: CONFIRMED (by reading, plus the control).
- 5c: an estimate, fairly labelled.

---

## 8. Item 8 — process (prereg file against the records)

- **P433.**
  - T1–T4 were preregistered at 12:17 PT (20:17 UTC). NOTE 1 (20:27:40) says gap433 N = 12/14 was launched about a minute before; jobs433.cmd shows it at 20:27:17. **Disclosed.**
  - Cells S2–S4 (20:23–20:25) ran before NOTE 1 and S5–S6 (20:32–20:33) before NOTE 3 (20:34:53). Both are labelled post-hoc there and in the record. **Disclosed.**
  - Every other post-hoc run follows its NOTE in time: lev433 after NOTE 2; DEG after NOTE 4; P1/P2 after NOTE 5; cmax after NOTE 6; fb N = 12/13 after NOTE 7.
  - The re-check cells D1 and G1 ran shortly before NOTE 5. They re-check found objects, with no prediction attached.
  - **E3: jobs433.cmd has no command line for the ext433 runs at N = 8 and N = 10.** NOTE 2 (20:29:56) already reports their outcome, so they ran unlogged. The record says every command was logged.
  - **Predictions.**
    - NOTE 6 "C_max at N = 9, 10 (50 %)": reported "undecided". It is now **FAILED at N = 9** (P436; confirmed here).
    - T2b "(SPLIT) through the other end (70 %)": reported "met (N = 14 only for t = 0, 5)". The N = 14 part covers only C_0 (E1).
    - All others are as reported, where I checked them: FB, DEG, T2a, T2c, R7 control and counts, C_max N ≤ 8.
- **P431.** The RESULT's first archive checksum `a2b15b4b…a3c0` "was not computed from anything". It is corrected in a correction line by the same session. That is a real slip, correctly disclosed. It does not affect any number, but a placeholder checksum should never be written.
- **P432.** One void launch (wrong folder), logged and not used. The predictions are as reported.
- **P434.** The slips in the record (summary crash, wrong-folder launch, overlapping-scheduler harness) are logged. B1c and the side test are labelled post-hoc. The circular first version of the side test is marked void. **Fine.**
- **P435.**
  - The first (d) launch is void (IndentationError; nothing ran; files in `void/`).
  - NOTE 1's patch (p435e) was labelled before running. It explains why `p435_d11.log` / `p435_d13.log` show `found: false` with `fewest_wrong_signs_seen: 0`: a float configuration with all signs right occurred, but p431a-style rounding was only tried at margin ≥ 0.02.
  - Prediction (c) "counts match up to a factor 2 (60 %)": they match exactly.
  - **Fine.**

---

## 9. Verdicts, errors, and plain answers

| claim | verdict |
|---|---|
| 1a (FB) false at N = 11, 12, 13; holds N ≤ 10 | **CONFIRMED** (OWN; realisable, so false for real paths); N ≤ 9 own complete, N = 10 own complete too (0 free) |
| 1b one-sided (FB), (DEG1), (DEG2) false | **CONFIRMED** (OWN; realisable) |
| 1c C_t, table T_t, U = k² | **CONFIRMED** (paper + OWN) |
| 1d Theorem S | **CONFIRMED — PROVED** (computer-assisted; abstract type check, N-independent; own LP to N = 16) |
| 1e classification k ≤ 6 | **CONFIRMED for k ≤ 5** (OWN); k = 6 sound by reading, NOT rerun |
| 1f no gap at U = B(n); rigidity N = 8, 10 | **CONFIRMED for N ≤ 12** (OWN; N = 8 even saves ≥ 2); N = 14 not rerun; rigidity CONFIRMED at N = 8 (own U = 9 + batch-21 U ≥ 10), N = 10 not rerun |
| 1g U = B(n) + 1 reduction and extension check | **CONFIRMED WITH FIXES** (E1: at N = 14 only C_0 was checked) |
| 1h C_max | step algebra **CONFIRMED** (E5 wording); **C_max REFUTED at N = 9** (addendum, OWN, 69 free violators, all core case); N ≤ 8 runs CONFIRMED |
| 1i Lemma R7 | **CONFIRMED — PROVED**; completeness claim correct as scoped; counts exact |
| 1j lev433 | soundness **CONFIRMED** by reading (same certificate logic as 3a); runs NOT rerun |
| 2 P435 | **CONFIRMED** (all checks reproduced with my code; realisations exact) |
| 3a P431 (D-end) realisable | **CONFIRMED** (batch 21) |
| 3b P431 saturated N = 6, 8, 10 | **CONFIRMED** (OWN, including the counts) |
| 4a P432 N = 12 | **CONFIRMED** (OWN tables; saturated 5 = C_t, no gap, own complete run) |
| 5a–5b P434 | **CONFIRMED** by reading + control; 5c estimate fairly labelled |
| 6 process | **CONFIRMED WITH FIXES** (E3; P431 checksum slip, disclosed; NOTE 6 prediction now failed) |

**Errors and their locations:**
- **E1** (real, no effect on anything proved). P433 §3.4 table, RESULT T2b, CLAIMS 1g, `ext433.py`. The last t at each N (t = k − 1 of the N-level family) on N − 2 labels is −C_0, not a family member. At N ≤ 12 it only duplicates t = 0. At N = 14 "t = 0 and t = 5" is **one** member, so "complete for the two outer members at N = 14" is wrong.
- **E2** (real). P433 §3.1 bullet ("so the free case of C_max survives where (FB) fails"), §4 item 1 and §7 next step 4. The free case of C_max fails at N = 9 (69 free violators). Here, U + a_L = B + n − 1.
- **E3** (process). `jobs433.cmd` has no lines for `ext433.py` at N = 8, 10, which ran before NOTE 2.
- **E4** (wording). P433 §3.5 "No failure … on a partial N = 9 run": that run covered only levels K ≥ 23 (K = 23 partly). The failures are at K = 19.
- **E5** (wording). P433 §2.3: "holds if x_R ≤ 2 − κ (through R)" is sufficient only when x_L + 2 − κ ≥ 0. When κ = 3 and 0 < x_L < 1 the exact condition is x_R ≤ −x_L. Harmless.
- **E6** (presentation). P433 cell S6 prints "η = c·ι with c = −1", while the record's formula gives η = +ι for the vector chirotope. These are two sign conventions; the record's statement is right.

**Plain answers.**
- **Is (FB) refuted for real paths?** Yes, at N = 11, 12 and 13. The counterexamples have explicit integer vectors, checked exactly. It holds at N ≤ 10.
- **Is Theorem S proved?** Yes (computer-assisted). The type argument is sound and closes for every N; I checked all 448 types abstractly. C_t is free with U = k² for every k and t, so saturated chirotopes exist at every k.
- **Is the classification at k ≤ 6 established?** For k ≤ 5, yes: three independent codes agree (P431/P432, P433, mine), and the gap holds too. For k = 6 it rests on P433's single run with class blocking. I find that sound by reading but did not rerun it. "Exactly these for every k" is open.
- **Is C_max viable?** No. It is false at N = 9 on free, realisable chirotopes, exactly in the core case κ = 3, on a tight minor.
  - No constant-slack, corner-corrected or one-end variant closes the step.
  - The step needs slack in γ_R proportional to γ's right-band excess, which γ_R cannot see.
  - What remains true and unproved: "free ⟹ U ≤ B(n)", (SPLIT), the saturated classification for every k, and the no-gap / rigidity statements.
- **Best remaining route to (E_LP) for all N.** In my judgement there is no live inductive hypothesis at present.
  1. **Extend the proved range: (E_LP) at N = 14 by computation** (R1\* at k = 6). Use P434's levels with blocks + R6 + **R7** gadget clauses, Lemma E′ band clauses, and P433-style **class blocking with local LP certificates** (translate / mirror / negation). Send to an exact LP only what survives.
  2. **For all N, look for a non-end induction.** The end-minor route (Lemma E) has now failed in five forms ((D-end), (PEEL), (LOCAL), (FB), C_max). The successful objects so far are finite local certificates (Lemma G, R6, R7, cells) and an explicit global ±1 point (Theorem S). That suggests a direct dual construction.
     - First step: describe the chirotopes with Φ = B(n) − 1 (P433's stability idea).
     - Then test whether the dual certificates at N ≤ 12 can be assembled from a bounded set of window types. That would be a "local certificate covering" statement, checkable at small N and provable by a finite type argument like Theorem S's.
  3. **Collect complete data at N = 9, 10 before proposing any new slack function:** max(Φ + ℓ_e − τ), split by (U, a_L, a_R, corner count). The free part is done here: N = 9 has 69 violators; N = 7, 8, 10, 11 have none. Any new candidate H must at least survive these.

---

## 10. Reproducing
- `sh run_all.sh` (all stages, several hours on 2 cores, dominated by the N = 12 saturated run), or `sh run_all.sh <stage>`.
- Stages: `validate`, `item1`, `item2`, `item3` (N ≤ 10), `item3_12`, `item4`, `item5`, `item6`, `count`.
- Logs from this review are in `logs/`. Every number above is copied from them.
