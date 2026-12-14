# Batch-15 referee report — P398 kill, P400–P405 (topological-degree project, n = 4, constant 1/8)

Referee: Claude (Opus 5.5), cold session, 2026-12-12. Package `batch15-review-2026-12-12-pkg.zip`, SHA256
`e2e3611aa913f45582c06666d3027ca2d42cd2865c036897914a52d3ba0a60d0`; `MANIFEST.sha256` checks clean. My code and logs:
`referee-batch15-2026-12-12.zip` (SHA256 a3da177dc97b3774245507fb72198b5d60e6583c404fbf0cdbf956acd4ee08c4; `sh run_all.sh` from the unpacked folder; every number below is in `out/`). Everything I mark
OWN is my own code (`code/lib15.py` and drivers). The reviewed batch-10/14 game DP and tables (`oracle/`) are used **only** for
game values and U0, as the prompt allows. `context/referee-batch4-model2d.py` is used for `planar_data` in the positive control and
as a cross-check of the pair formula.

## 0. Verdicts at a glance

| claim | verdict | one line |
|---|---|---|
| 1a game 2, 2, 3 on g2cert_k7, g2cert_k8, g3cert_k9; all stored hits | **CONFIRMED WITH FIXES** | Reviewed DP on my exact signs: 2, 2, 3 in all four orientations; U0 = game on all 317 stored hits. All paths are generic. Fix: 7 of the 277 k = 8 hits have 4-decimal coordinates, not 3, and their 3-decimal roundings have game 0 (E1). |
| 1b Φ_P = k² + 2, k² + 2, k² + 3 exactly | **CONFIRMED** (stronger) | My own LP pins Φ_P from **both** sides with exact rational certificates: η for the lower bound, a dual vector for the upper bound. So it does not need Proposition R or the game DP. Same on all 317 hits. |
| 1c game ≤ 1, ≤ 2; Φ_P ≤ k² + 1, ≤ k² + 2 false | **CONFIRMED** | From 1b and Proposition R: game ≥ Φ_P − k² = 3 on the k = 9 path, without the DP. |
| 2a logic of the flip bound | **CONFIRMED** | X = U − 2·#flips for generic h. Non-generic h do not matter (§2.1). Gordan's lemma is applied correctly. |
| 2b Φ_true bounds (K6, k7, k8, k9, s911, K9c0, s914) | **CONFIRMED** (stronger) | My own certificates with a different algorithm, rechecked with no LP solver. The bound also holds on s912, s913 (not run by the authors) and on all 317 stored hits. |
| 2c sign conventions / positive control | **CONFIRMED** | The pair formula equals the R⁴ count pair by pair (291 random (g, h), 1,676 map vertices). Theorem C, k = 3..9: X(h) = x_v = k² and the flip method does not certify < k². |
| 2d "R1\* holds on every known violating path" | **CONFIRMED WITH FIXES** | When claimed, it had been checked on only 7 paths (E17). I have now checked the 317 hits, s912 and s913 as well. **New:** on K6, Φ_true = 21 **exactly**, against k² = 36. |
| 3 Φ_P = k² + 1 on the four P401 paths | **CONFIRMED** | Exact both sides by my own LP (101, 101, 122, 122). Game 1 in all orientations. |
| 4 reduction x_v ≤ k² + 1 ⇒ deg ≤ D(V) | **CONFIRMED** (minor wording fix) | The proof is correct line by line, and so is the chain. "\|deg\| by the mirror map" needs the hypothesis for the mirror too, which the universal form gives. |
| 5 no table-only proof of game ≤ C, C ≤ 3 | **CONFIRMED** (stronger) | +m exactly on every subset tried. All at once gives game 1 → 10 on s911, so the no-go holds for every C ≤ 9. For C ≤ 2 it is moot (false outright). |
| 6 peeling numbers at the ends | **CONFIRMED** | Recomputed with my own driver. `peel404_k7.log` has no command line (E10). |
| 7 evidence (searches, P402) | **CONFIRMED as evidence**, with fixes | Step counts and P402 table reproduced. Some P404 search-table cells cannot be reproduced from the shipped files (E7, E8). |
| 8 process | see §7 | Preregistration was mostly honest. The P404c–d stamps cannot be checked and one is impossible (E14). The P404c prereg contained a factual error (E6). |

**What is PROVED** (exact, checked here, resting on the reviewed results named in CLAIMS §0):
- Real generic paths with game 2 (k = 7, 8) and game 3 (k = 9) exist. Φ_P = k² + 2, k² + 2, k² + 3 on them, exact from both sides by my own LP.
- Hence Φ_P ≤ k² + 2 is false, and game ≤ 2 is false (via Proposition R).
- Φ_true ≤ k² on all of these paths, by exact certificates.
- Φ_true(K6) = 21.
- The reduction x_v ≤ k² + 1 ⇒ deg ≤ D(V).
- The mutation no-go, as a statement about the tables.

**Evidence only:** that the game grows with k, that game ≤ O(k), all search statistics, and "R1\* everywhere".

**Are the flip certificates safe to build on?** Yes. They are exact and verified, the conventions pass a first-principles check and the positive control, and I reproduced them with a different algorithm and a solver-free re-check.

There is one strategic caution (§2.6). On these paths Φ_true is far below k² (K6: 21 against 36; elsewhere exact lower bounds 29–55 and exact upper bounds 41–95, against k² = 49–100). The one- and two-flip certificates only certify the top corner of pattern space. Their supports spread over the whole path, not over the isolated-B3 stack. So they say little about *why* R1\* holds, and a local lemma "isolated B3 ⇒ few-flip patterns unrealisable" is not suggested by what they look like.

---

## 1. CLAIMS 1 (OWN; reviewed DP as oracle for the game)

`code/item1_paths.py` → `out/item1_single.log`, `out/item1_hits.log`, `out/item1_game1.log`.

How each path is checked:
- Exact chirotope from the stored rational coordinates (strings read as written; floats as their exact binary value). Every 3 × 3 determinant is nonzero, and every pair's four dependence coefficients are nonzero.
- U, and the winding w = −Σι.
- The game, from the reviewed `game_dp` fed with my chirotope, on four orientations: the path, its reversal, its mirror image (x ↦ −x) and the reversed mirror.
- U0 = the oracle tables' cost at τ = 0, minimised over μ by brute force.
- The isolated B3 blocks.
- My **own parity LP**: faces W(s), B(s, t); cycles from my crossing test; |η| ≤ 1; all cyclic 4-term relations. It gives:
  - a rounded exact feasible η, which is a lower bound;
  - an exact rational dual vector y ≥ 0 with bound 2Σy + ‖c − Aᵀy‖₁, which is an upper bound valid for any y ≥ 0.

| path | k | U | w | game (4 orientations) | U0 | Φ_P (own, exact both sides) | min \|det\|/norms | isolated B3 |
|---|---|---|---|---|---|---|---|---|
| g2cert_k7 | 7 | 53 | 1 | 2/2/2/2 | 2 | **51 = k² + 2** | 5.1·10⁻⁴ | (1,4) (1,5) (3,7) (4,7) (5,7) |
| g2cert_k8 | 8 | 68 | 0 | 2/2/2/2 | 2 | **66 = k² + 2** | 1.6·10⁻⁴ | (1,8) (4,8) (5,8) |
| g3cert_k9 | 9 | 86 | 2 | 3/3/3/3 | 3 | **84 = k² + 3** | 1.0·10⁻⁴ | (1,9) (2,9) (5,9) (6,9) |
| p404_certs_k7, all 10 | 7 | 51 or 53 | | all 2 | 2 | 51 on all | ≥ 2.3·10⁻⁴ | |
| p404_certs_k8, all 277 | 8 | 66 or 68 | | all 2 | 2 | 66 on all | ≥ 1.4·10⁻⁶ | |
| p404_certs_k9, all 30 | 9 | 86 | | all 3 | 3 | 84 on all | ≥ 3.6·10⁻⁵ | |

- Stored `game` fields match on 317/317. U0 = game on 317/317.
- **Generic: yes.** No zero determinant on any path.
- The construction claims hold at the level of signs:
  - g2cert_k7 minus its first two vectors has the same chirotope as reverse(K6);
  - g2cert_k8 minus its two end pairs has the same chirotope as K6;
  - g3cert_k9 minus its first pair is exactly g2cert_k8.

**Consequence (1c), stronger than claimed.** Φ_P = 84 on the k = 9 path is pinned by my exact primal and dual, so Φ_P ≤ k² + 2 is refuted without the game. With Proposition R (reviewed), game ≥ Φ_P − k² = 3 follows without the DP. The DP's value 3 then gives equality.

## 2. CLAIMS 2 — the flip certificates

### 2.1 Logic (2a): correct
- **X(h) = U − 2·#flips for every generic h.** Each crossing pair contributes ι·sign ℓ = ±1, and it is −1 exactly when sign ℓ ≠ ι. So X ≡ U (mod 2).
- **Φ_true over generic h; non-generic h do not matter.** An actual vertex of a map in general position gives a generic planar path and crossing-generic heights: det = −σℓ ≠ 0. The realisable sign patterns are open cells, so the maximum is attained.
  - If one extends X to non-generic h with sign 0 ↦ 0, perturbing h by ±εd keeps every nonzero term. The zero terms get contributions that average to 0 over ±d, so one side is ≥ 0. Hence the supremum over all h equals the maximum over generic h.
  - Any generic cell also contains fully generic heights (every 4 × 4 determinant nonzero), so the maximum is attained by a real vertex map (Theorem 29.1).
- **Unrealisable within m flips ⇒ Φ_true ≤ U − 2(m + 1).** This is correct. Every generic h realises some pattern, which must then have ≥ m + 1 flips.
- **(2b) Gordan.** The system {s_p α_p·h > 0 for all crossing p} with h ∈ ℝ^N free (heights are free, Theorem 29.2(a)) has no solution iff there is λ ≥ 0, λ ≠ 0 with Σλ_p s_p α_p = 0. This is correct.
- One useful remark: Φ_true is invariant under ι ↦ −ι, because X(−h) = −X(h). So a *global* sign error in ι would be invisible to Φ_true. A *pairwise* inconsistency between α and ι would not be invisible, and the checks below rule it out.

### 2.2 Conventions from first principles (OWN; `t0_model_check.log`, `item2c_control.log`)
- `check_4d` lifts (g, h) to ℝ⁴ with M = e₄, C_l = (g_l, h_l), so that det[B; M] = +1. It recounts x = Σ s_t [±M ∈ cone(C_t)] from exact 4 × 4 determinants and exact cone membership (the Addendum-28 definition).
- On 291 random rational (g, h) with N = 6–12, the pair formula agrees with this recount on X, and pair by pair:
  - s_t = ι·η;
  - +M ∈ cone ⇔ α·h > 0;
  - non-crossing pairs never hit.
- `model2d.pair_table` agrees on the crossing set, the sign of α and ι (291/291).
- On 150 perturbed-Theorem-C and random maps (k = 3–5), **x_v computed in ℝ⁴ directly equals X(h) from `planar_data`** at 1,676/1,676 vertices.
- Negative control: dropping σ from α (α = raw dependence) gives X = k instead of k² on Theorem C, so the check has teeth.

### 2.3 Positive control (2c): passes; the conventions are right
- Theorem C maps, k = 3..9, vertices v = 0, 1, k:
  - x_v computed in ℝ⁴ (exact, binary-rational coordinates) = k²;
  - planar path by `planar_data`: U = k² and X(h) = k² with the package's pair formula;
  - the flip tree finds the all-ι pattern **realisable** at depth 0, i.e. Φ_true = k² exactly, and certifies nothing below k².
- Theorem C has U = k², so I added controls with U > X:
  - 54 map vertices with x_v ≥ k² − 2 and U > x_v;
  - 25 perturbed-Theorem-C planar paths with X ≥ k² − 6 and U > X.
  - In all of these the tree's first realisable depth is ≤ the actual flip count, never a certificate below a realised value. One case found Φ_true = 12 > X = 10.
- A control with X = k² **and** U > k² cannot exist at k ≤ 3: Theorems 29.5 and 29.7 force U = k² at equality. My hill-climb at k = 3, 4 (`search_tight.py`) found none either. So "Φ_true = k² forces U = k²" may be a true pattern, worth a look.

### 2.4 Recomputed bounds (2b; OWN). Two independent methods, plus a solver-free recheck
- **(i) Brute force** (`item2_flip.py`): every pattern with ≤ m flips gets an exact certificate. HiGHS finds the support; λ is then recomputed by exact rational null space and verified exactly.
- **(ii) A hitting-set tree (my own algorithm).** A certificate with support S for flip set G also kills every F with F ∩ S = G ∩ S. So a realisable F ⊇ G must flip some p ∈ S ∖ G: branch on those p. All nodes to depth d certified ⇒ every pattern with ≤ d flips is unrealisable. A realisable node found by exact h at depth d ⇒ Φ_true ≥ U − 2d.
- **(iii) `item2_certs.py check`**: from the stored supports alone, with **no LP solver**, recompute every λ exactly and rerun the covering DFS.

| path | k | U | U − k² | authors | brute force (≤ m flips) | tree (deeper) | solver-free recheck |
|---|---|---|---|---|---|---|---|
| K6 (P398) | 6 | 37 | 1 | ≤ 35 | 1/1 → ≤ 35 | depth 3 → **≤ 29** | 1 cert, ok |
| g2cert_k7 | 7 | 53 | 4 | ≤ 49 | 54/54 → ≤ 49 | depth 5 (51,845 LPs) → **≤ 41** | 13 certs cover all 54, ok |
| g2cert_k8 | 8 | 68 | 4 | ≤ 64 | 69/69 → ≤ 64 | depth 5 (55,760 LPs) → **≤ 56** | 11 certs, ok |
| g3cert_k9 | 9 | 86 | 5 | ≤ 80 | 3,742/3,742 → ≤ 80 | depth 3 → **≤ 78** | 190 certs cover all 3,742, ok |
| s911 | 10 | 103 | 3 | ≤ 99 | 104/104 → ≤ 99 | depth 3 → **≤ 95** | |
| K9 cert 0 | 9 | 86 | 5 | ≤ 80 | 3,742/3,742 → ≤ 80 | depth 3 → **≤ 78** | |
| s914 | 11 | 126 | 5 | ≤ 120 | 8,002/8,002 → ≤ 120 | depth 3 → **≤ 118** | |
| **s912** | 10 | 107 | 7 | not run | — | depth 3 (2,451 LPs) → **≤ 99 < 100** | |
| **s913** | 11 | 128 | 7 | not run | — | depth 3 (5,008 LPs) → **≤ 120 < 121** | |
| all 317 stored P404 hits | 7–9 | | | not run | — | claimed depth → **≤ k²** on 317/317 | |

Certificates found:
- Root certificates (the all-ι pattern) have supports of 11, 12, 10 and 14 pairs for K6, k7, k8 and k9. Their pairs are listed in `item2_main.log`, with exact λ in `item2_main.json`; the deeper trees are in `item2_deep.log` and `item2_deep5.log`.
- My K6 support is the same 11 pairs as P403's. Across all certificates, supports run 7–18 at k ≤ 9 and up to 22 at k = 11.
- The supports range over the whole path. For example k9: (1,5), (1,17), (1,18), (2,14), (2,17), (5,9), (5,16), (6,9), (6,18), (7,14), (8,10), (8,16), (9,14), (10,15). They are not concentrated at the column-k stack of isolated B3.
- The authors' reruns reproduce exactly (`gordan403_k6`, `gordan404_k8`, `flip404_k9`, `chk405_k7/k8`). Only the known wording difference shows in `flip404_k7`, and timings in `chk405_k9`.

### 2.5 Exact Φ_true (item 8(a), OWN; `item8_k6.log`)
A new exact method (`exact_phi` + `verify_cuts_exact`):
- **Lower bound.** A big-M MILP over heights plus an exact greedy give rational h. X(h) is computed exactly, and the same h is lifted to ℝ⁴ and recounted, so it is a real vertex value.
- **Upper bound.** Combinatorial cutting planes over sign patterns. Each MILP optimum pattern is tested: either it is realisable (then it is optimal), or its exact Gordan certificate becomes a no-good cut, together with its negation.
- **Solver-free recheck.** A DFS over flip sets with the stored certificates shows that no pattern with X ≥ lower + 2 survives. (X ≡ U mod 2, so lower + 1 is impossible.)

| path | k² | Φ_P | Φ_true | status |
|---|---|---|---|---|
| K6 | 36 | 37 | **21 exactly** | 392 certificates; DFS over 56,109 flip sets of size ≤ 7; h realising 21 rechecked in ℝ⁴ |
| g2cert_k7 | 49 | 51 | 29 ≤ Φ_true ≤ 41 (both exact) | the cutting-plane MILP had reached ≤ 35 (solver-dependent) when I stopped it after about 1,000 iterations (> 40 min; `item8_p404_partial.log`) |
| g2cert_k8 | 64 | 66 | 36 ≤ Φ_true ≤ 56 | |
| g3cert_k9 | 81 | 84 | ≥ 42; ≤ 78 | |
| K9 cert 0 | 81 | 82 | ≥ 46; ≤ 78 | P399 had 42–44 |
| s911 | 100 | 101 | ≥ 55; ≤ 95 | |

### 2.6 What this means for the plan (my reading)
- The relaxations are loose by far more than the game suggests. On K6, Φ_P − Φ_true = 16, and R1\* has slack 15.
- The flip certificates prove Φ_true ≤ k² by excluding only the patterns within one or two flips of ι. That is a tiny corner: the realisable optimum sits 8 flips away on K6.
- So "read a local lemma off the supports of the one-flip certificates" (records/3 §7 item 2) is not what the data point to.
- More promising, and computable now: exact Φ_true on many paths, including near-tight ones, with the cutting-plane method. Then study the structure of the *optimal* realisable patterns, i.e. where the flips are, rather than the certificates at the top.

## 3. CLAIMS 4 — the reduction: CONFIRMED (proof read line by line)

Against `context/add28-README.md`:
- Lemma 28.7 gives x_v + w_v = 2·deg at every vertex. It is an identity and holds in either orientation.
- Lemma 28.8 gives |w_v| ≤ ⌈(V − 4)/2⌉. With V = 2k + 3 this is ⌈(2k − 1)/2⌉ = k.
- So x_v ≤ k² + 1 gives 2·deg ≤ k² + k + 1.
- 2·deg is even and k² + k = k(k + 1) is even, so 2·deg ≤ k² + k and deg ≤ k(k + 1)/2.
- With b = ⌊(V − 3)/2⌋ = k, this is D(V) = b(b + 1)/2.
- It is sharp: on Theorem C, x_v = k² and w_v = k (§4 of Add 28). Corollary 28.10(a, b) is the k² case. ✓

The chain x_v ≤ Φ_true ≤ Φ_P ≤ k² + game:
- x_v = X_π(h_v): Theorems 29.1 and 29.2, reviewed. A map in general position gives a generic path and generic heights (§2.1), so x_v ≤ Φ_true(π).
- Φ_true ≤ Φ_P: every realisable pattern satisfies the parity-face relations (Addendum 30, reviewed).
- Φ_P ≤ k² + game: Proposition R.

So **"Φ_true ≤ k² + 1 for every generic planar path of 2k + 2 vectors ⇒ deg ≤ D(V) at odd V" is correct.**

Two fixes:
- "|deg| by the mirror map" (records/2) needs the hypothesis for the mirror map. Its vertex values are −x_v, so the hypothesis there reads x_v ≥ −(k² + 1) at some vertex. The universal path hypothesis supplies this, because the mirror's vertex paths are generic paths too. As a one-vertex statement it gives only deg ≤ D.
- Worth adding (not claimed): the even-V consequence of Corollary 28.10(c), via Lemma A from V − 1, needs only deg ≤ D at odd V − 1. So the weaker hypothesis Φ_true ≤ k² + 1 already gives the constant 1/8 at every V.

## 4. CLAIMS 3 — the four P401 paths: CONFIRMED (OWN)

- s911 and s912 (k = 10): game 1 in all four orientations, U0 1 and 3; my own Φ_P = **101** exact from both sides.
- s913 and s914 (k = 11): game 1, U0 7 and 3; Φ_P = **122** exact from both sides.
- The `.hits.jsonl` floats (exact binary) and the `g1cert_*` rationals give identical results.
- K6: Φ_P = 37 exact both sides, game 1, U0 1.
- K9 cert 0: Φ_P = 82 exact both sides, game 1, U0 3 (`item1_game1.log`).

## 5. CLAIMS 5 — mutation no-go: CONFIRMED, and it extends further (`item5_mutation.log`)

I used the oracle's abstract data. A "port-free" block is a block with an empty port set on its cycle; it touches no shared facet. I changed c ↦ 3 on it. The table key (3, ∅, ∅) exists, with value +1 against 0 for B2/B4. Then I recomputed the reviewed DP.

- Port-free B2/B4 counts: K6 2, K9c0 7, s911 9, s912 7, s913 7, s914 8, matching anat404. Also g2cert_k7 4 and g3cert_k9 4.
- Every subset tried (m = 1, 2, 3; up to 60 subsets each) raises the game by exactly m.
- Mutating **all** of them at once raises it by their number: s911 1 → 10, s914 1 → 9, g3cert_k9 3 → 7.

The stated consequence is right but understated:
- For C ≤ 2, "a proof needs a realisability fact" is moot, because game ≤ 2 is false on real paths.
- The content is that table-consistent abstract data have game C + 1 for every **C ≤ 9**. So no proof from face types, shared facets and tables alone can give game ≤ C for any C ≤ 9.
- Wording fix: "mutating one gives game 2, two 3, three 4, on every path" is impossible on K6, which has only two mutable blocks.

## 6. CLAIMS 6–7 — peeling and evidence

**Peeling (OWN driver, `item6_peel.log`)** — reproduced:
- K6, g₀ end: no X(1, t) shared; game(P′) = −1; game(P) − game(P′) = +2. The far end also gives −1.
- k = 7 path, g₀ end: game(P′) = 1, U0(P′) = 1; isolated B3 of P′ at (2,6), (3,6), (4,6); X(1, 3) shared.
- k = 7 path, far end: game(P′) = 0; isolated B3 at (2,6), (3,6); no shared X.

All of these match `peel404_k7.log`. The R₁ / Γ split itself I did not recompute, beyond its consistency with game(P) and game(P′).

**Shipped reruns** (`setup.sh`, then the README command lines; outputs compared with `shipped/`):
- Identical: gordan403_k6, lpcert403_p401, verify401, wind402, gordan404_k8, lpcert404_k7, anat404, chk405_k7, chk405_k8, lpcert405, flip404_k9.
- flip404_k7 differs in wording only. chk405_k9 differs in timing only.

**My own recomputation.** P402's table is reproduced:
- U = 103, 107, 128, 126, 37, 86;
- w = −1, −1, 2, −2, 1, 0;
- U − k² odd on all six.

P401 step counts (1,707,440 / 1,628,528 / 2,660,465 / 1,460,776; histogram maximum 1) match the logs.

**Not reproducible from the shipped command lines and files (E7–E10):**
- the round-3 cells;
- the G8 prepend s3 counts;
- `lpcert404.log`, whose command line now points at an overwritten file;
- `peel404_k7.log`, which has no command line.

## 7. Process (prereg vs records)

- **P398:** prereg 21:47 before any computation; addendum 21:55 after smoke tests. The budgets and the post-hoc calibration group were labelled before the main run. The cancelled partial run was disclosed, the kill checks were labelled post-hoc, and the failed predictions were reported as FAILED. Good.
- **P399, P400, P401:** in order. P400's "k = 10 game ≥ 1: MET" rests on an unshipped log line whose coordinates were lost. It should read "unverified" (P401 later stored such paths).
- **P402:** descriptive, labelled.
- **P403:** prereg 07:57, result 07:58.
  - Part (1)'s result is written inside the prereg entry itself ("RESULT recorded below with this prereg"), so it was not preregistered. This is the same issue batch 14 flagged.
  - The "07:55 note" cited in records/2 is not in the prereg file.
  - The label slip was disclosed.
- **P404:**
  - The prereg (08:10) precedes the first jobs (`jobs404.cmd`: 16:13 UTC = 08:13 PT). The mid-run change to `stack404.py` (HITCAP/HITLEVEL/saving) was disclosed.
  - **Deviations not flagged as such:** (d) asked for ≥ 3 random seeds per (seed, op); the first batch used 1–2, and K9, K9r and S911 never ran. K6 prepend s2 finished with best **0** and is missing from the table. G7 prepend s3 and G8 both s3 were started but are not listed.
  - P404b prereg at 08:19 precedes its jobs (08:20:35) ✓.
- **P404c/c′/d stamps:** these are estimates, corrected at 08:38.
  - One of them, "08:40", is later than the correction note itself, so it cannot be a record of when it was written.
  - "Logs carry their own times" is false: `gordan404_*`, `flip404_*` and `flip404d*` contain no time stamps, and the package's file times are packaging times.
  - So whether c/c′/d were registered before their computations **cannot be verified**. Their results are deterministic exact certificates that I reproduced independently, so validity is unaffected. Only the prediction record for these three steps is unverifiable.
- **P404c prereg factual error (E6):** it states that the LP optimum is η = ι on every pair, with "51 = |H|". In fact |H| = U = 53 (`lpcert404_k7.log`: H 53). The RESULT entry reported the weaker outcome honestly.
- **P405:** independent code (imports only ref10), a fair spot check; its four flags are correct (E3–E5, E14).

Predictions are reported honestly throughout, including failures. The main weaknesses are the stamps and the table omissions.

## 8. Item 8 (optional)

(a) Done (§2.4–2.5).
- No realisable pattern above k² on any of the 9 single paths or the 317 hits.
- s912 and s913 (m = 3) are now covered.
- K6 has Φ_true = 21 exactly.
- The exact lower bounds 29, 36, 42, 46 and 55 come from heights that I recounted in ℝ⁴.
- Deeper trees give exact upper bounds well below k²: ≤ 41 (k = 7), ≤ 56 (k = 8), ≤ 78 (k = 9, both paths).

(b) Game 4: **NOT CHECKED** beyond reading the shipped round-3 partial logs. G9 prepend s1 reached best 2 at 5,000 evaluations; G9r has no data. I ran no game-4 search of my own.

## 9. Errors and their locations

- **E1** (records/3 §0 item 1; CLAIMS 1a; `verify404.log`): "the 3- and 4-decimal roundings have game 2 too" is false for 7 of the 277 k = 8 hits (#131–#137 of `st404_K6_both_s1.json`): their 3-decimal copies have game **0**. `verify404.py` then stored the 4-decimal copy, so `p404_certs_k8.json` holds 270 three-decimal and 7 four-decimal paths. All 277 stored paths do have game 2.
- **E2** (records/3 §0 item 1): "min normalised |det| ≈ 10⁻³". verify404's own log gives 1.6·10⁻⁴ and 8.2·10⁻⁵; over the stored k = 8 hits it goes down to 1.4·10⁻⁶. This is harmless for exact signs, but wrong as stated.
- **E3** (records/3 §0 item 3): "nor any fixed constant" overstates (P405 flag 1). Agreed.
- **E4** (records/3 §2): "one unit per end" contradicts §0 and the k = 9 path (P405 flag 2). Agreed.
- **E5** (records/3 §5; P404d prereg "iff"): d = (U − k² + 1)/2 is right only for odd U − k² (P405 flag 4). CLAIMS 2a's form is the correct one.
- **E6** (prereg P404c): "51 = |H|" is wrong; |H| = U = 53, and at k = 8 it is 68, not 66. So the stated consequence Φ_true ≤ U − 2 = k² was wrong at prereg time.
- **E7** (records/3 §4): these cells disagree with the shipped data:
  - G8 prepend s3 "5,250+, 46 / 536 / 16": the shipped snapshot has 10,000 evaluations, 193 / 1,627 / 16.
  - G9 prepend s1 "8,000, 573 / 189": the snapshot has 5,000 evaluations, 540 / 189.
  - G9r prepend s1 "5,000+, 243 / 318": no data shipped.
  - CLAIMS 7c says round 3 is not in the package, yet the record quotes numbers from it.
- **E8** (records/3 §4): K6 prepend s2 (20,000 evaluations, best 0), G7 prepend s3 and G8 both s3 were started (`jobs404*.cmd`) but are missing from the table.
- **E9** (`lpcert404.cmd`): the input `p404/out/p404_certs.json` was overwritten by verify404 (277 → 10 → 30 certificates) and now holds 3. So `lpcert404.log` (277 certificates) is not reproducible from its command line. The equivalent input is `p404_certs_k8.json`, on which I confirm 66 on all 277.
- **E10** (`peel404_k7.log`): an inline run with no command line. The numbers are reproduced by `item6_peel.py`.
- **E11** (CLAIMS 5; records/3 §0 item 4): "m ≤ 3 on every path" cannot hold on K6, which has 2 mutable blocks. The consequence is also understated: C ≤ 9 (§5).
- **E12** (records/3 §1, §3): the support sizes are quoted inconsistently ("10–12", "10–15", "7–18"). Actual: root certificates have 10–14 pairs; all certificates 7–18 at k ≤ 9.
- **E13** (CLAIMS 7a): "about 7.5 M steps at k = 9–11, P400/P401". The 7.46 M are P401 alone (k = 10, 11). P400 adds about 0.39 M plus s902.
- **E14** (prereg P404c/c′/d; time correction): the stamps cannot be checked, one stamp (08:40) is impossible, and "logs carry their own times" is false (§7).
- **E15** (prereg P400 result): the prediction is marked MET on an unshipped, unreproducible log line.
- **E16** (records/2): "|deg| by the mirror map" needs the hypothesis for the mirror (§3).
- **E17** (CLAIMS 2d; records/3 §0 item 3, §3): "every relaxation-violating path checked exactly / R1\* holds on every known violating path". At package time this covered 7 paths. s912, s913, the 317 stored hits and batch-14 K9 certs 1–8 had not been run. I have now covered s912, s913 and the 317 hits; certs 1–8 are not in the package.

## 10. Suggested next steps

1. Use the exact Φ_true machinery (`lib15.Flip.exact_phi` + `verify_cuts_exact`). The method is generic: it is the authors' Gordan test turned into a complete solver. Run it on many more paths: the game-1/2/3 paths, census states, and near-tight paths with large x_v. Then study the optimal realisable patterns, which are far from ι, rather than the one-flip certificates.
2. Make "Φ_true = k² ⇒ U = k²?" an explicit test. It is true at k ≤ 3 (Theorems 29.5 and 29.7). If it held in general, R1\* would reduce to the U = k² case plus a strict deficit elsewhere.
3. Before publishing an erratum to Addenda 30–31:
   - correct E1, E2, E6, E7 and E8 in records/3;
   - state Φ_P exactly from both sides (no Proposition R needed);
   - state the no-go for C ≤ 9.
4. The O(k) game bound remains open and is evidence-only. Exact Φ_true is a better target, given the 16-unit gap on K6.
