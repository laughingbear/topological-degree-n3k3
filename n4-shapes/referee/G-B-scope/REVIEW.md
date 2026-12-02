# Cold review of `review-gap2thm-scope-thmB-2026-12-01.zip` (Theorem G, Theorem B, covering scoping)

Referee: Claude (Fable 5.1), 2026-12-01. Everything below was checked from the definitions in the published addenda
7–9 (cloned from `laughingbear/topological-degree-n3k3`), with my own code in `referee-code.zip` (nothing from the
bundle's encoder `pat.py` or `exact.py` is used by my checks; `pat.py` was used only to rerun the bundle's own logs and
once to recompute an unlogged survey value). All bundle logs were rerun; every rerun output is identical to the shipped
log (timings aside) unless stated.

## 1. Verdict table

| # | Claim | Verdict | Where / note |
|---|---|---|---|
| G.0 | Setting, notation, Lemma M twist rules, Lemma B | CONFIRMED | matches addendum 9 |
| G.1 | Step 0: 4S = Q_y + Q_x + 2B₃ + 2B₋₂ (four orderings) | CONFIRMED | by hand; exact on 360 random + climbed real maps (`refG_real.py`, `refG_climb.py`) |
| G.2 | Step 1: Q_y ≤ 2V − 11 − e₃ (slot analysis, Z-slots (2,3),(3,4),(−3,−2)) | CONFIRMED | by hand; exact maximum of the slot model by brute force = bound, V = 9, 11 (`refG_model.py`) |
| G.3 | Step 2: Q_x ≤ 2V − 11 − e₋₂ (τ′₃ = −σ₂, slot (3,4) contribution ρ₃τ′₄σ₃) | CONFIRMED | same |
| G.4 | Step 3: B₃, B₋₂ ≤ V − 6 + e (Lemma B pieces, block slot (0,1)) | CONFIRMED | legitimate use of Lemma B's proof structure (see §2.4); brute force = bound |
| G.5 | (a): 4S ≤ 8V − 46 + e₃ + e₋₂, S ≤ 4b − 5 at odd V | CONFIRMED | arithmetic rechecked; pattern-level 4S ≥ 16b − 19 UNSAT with my own encoder, V = 7..17 (`refG_sat.py`) |
| G.6 | L4, L4′ (tight B forces σ₂ = σ₃ = +1, branches (A)/(B)) | CONFIRMED | brute force: every tight assignment satisfies them, both branches occur |
| G.7 | L5, L5′ (tight Q_x, Q_y: ρ₃τ′₄σ₃ = +, σ₄ = −τ′₄; σ alternates on 4..−4, σ₋₄ = τ₋₃, σ₋₄ = −σ₄) | CONFIRMED | brute force; note L5′'s "τ₋₃ = −p₋₃" uses σ₋₃ = +1 from L4′ (as the text says) |
| G.8 | Signs of the windows (five λ identities per window, row permutations) | CONFIRMED | each permutation parity rechecked by hand; numerically on 90 random maps (`refG_misc.py`) |
| G.9 | Final case analysis ((A) or (A′); (B)&(B′) impossible by parity) | CONFIRMED | own 13-sign brute force: exactly 2 assignments, each with a totally cyclic all-plus window |
| G.10 | (b) at pattern level: 4S = 16b − 20 ⇒ W₁ or W₂ totally cyclic (all +) | CONFIRMED | own encoder: UNSAT with both windows non-cyclic for V = 9..17; SAT at V = 7; each window alone insufficient |
| G.11 | Corollary G: |deg C| ≤ 4b − 6 for a half-space set of shape {−2,0,1,3}, odd V ≥ 9 | CONFIRMED | deg L = 0 and the "no totally cyclic 5-set in a closed half-space with one strict vector" step are right |
| G.12 | Remark: bound attained at V = 9 (`data/sharp_V9.json`) | CONFIRMED | own exact code: U is a half-space set, deg = −6 (two generic u); the map has depth 3 |
| G.13 | Remark: relaxation maxima 3, 6, 9, 12, 16 at V = 7..15 | CONFIRMED (rerun) | computer result only, as stated |
| G.14 | Remark: "At V = 11 the climb reached 7" (lifted) | CONFIRMED WITH CORRECTIONS | `logs/climb2.txt` seed 14 reached 8, not 7 |
| G.15 | Remark: V = 7 excluded, "the proof breaks" | CONFIRMED WITH CORRECTIONS | only part (b) breaks; part (a) still gives S ≤ 3 = 4b − 5 at V = 7 (my encoder: 4S ≥ 16b−19 UNSAT at V = 7). Whether |deg| = 3 is attained by a half-space set of this shape at V = 7 is not shown anywhere (my climb found only 2) |
| G.16 | §5 checks 1–5 (lemmas, final, logic, realchk, sharp logs) | CONFIRMED (rerun) | all five logs reproduced identically; every log is backed by a script in `logs/COMMANDS.txt` |
| B.0 | Step 0: 4S = Σ_j Q_j + 2 Σ_z B_z | CONFIRMED | by hand; exact on real maps, 9 shapes (`refB_real.py`) |
| B.1 | L1 (end vertex y₁): fold sequence of ℓ − 2 slots ≤ 2c, free ≤ 2, Z-slots ≤ 2 − [σ equal] | CONFIRMED | by hand; brute-force exact maxima equal the bound for every e₁ in 10 cases (`refB_model.py`) |
| B.2 | L1′ (end vertex y_ℓ) | CONFIRMED WITH CORRECTIONS | the (b′) covering condition is misstated: p is **unchanged** (p ↦ p·ε_apex·ε_{y₀}·ε_{y₁} = p), not pA; the correct condition is p = τ′_{y₁}, q = −τ′_{y₀}. The contribution 2τ′_{y₁}, the fold property and the bound are unaffected (brute force: referee formula agrees on 100 % of assignments, CLAIMS formula on 75 %) |
| B.3 | L2 (interior vertex): p = −q, net-0 inner slots, boundary values, Z values, fold list, cuts, independent-set bound, Σ = n − inner_j − (k−1) | CONFIRMED | each twist line rechecked by hand (§2.6); exact maxima = bound in all cases tested (k = 0 and k ≥ 1) |
| B.4 | L3: B_z ≤ V − 3 − k − d_z | CONFIRMED | brute force for every d |
| B.5 | Coupling: loss ≥ 2 per far vertex | CONFIRMED | by hand (ℓ ≥ 3 makes edges 1 and ℓ−1 distinct); SAT maxima: joint loss exactly 2k in all 14 cases with k ≥ 1 (`refB_sat.py`) |
| B.6 | Conclusion and rounding: F ≤ 4⌊q⌋ + 3 ⇒ S ≤ ⌊q⌋; at odd V "E ≤ 3" | CONFIRMED | S integer; at odd V h(V−2−h) is even |
| B.7 | Closed form E = 4c + 3k(ℓ−2) + ℓ² − (ℓ−2)n − 6 | CONFIRMED WITH CORRECTIONS | algebra redone by hand (§2.7) and numerically; but "checked symbolically, `reach.py`" is inaccurate — `reach.py` is a numeric table, no symbolic check exists in the bundle |
| B.8 | Sufficient condition V ≥ 3k + ℓ + 8 | CONFIRMED | gives E ≤ 4c − 2ℓ + 2 ≤ 0 |
| B.9 | Reach list (unproved (ℓ,k) at V = 9..15) | CONFIRMED (rerun) | |
| B.10 | §4 checks (lemB, grid, realB) | CONFIRMED (rerun) | identical; my own SAT maxima of the four-ordering sum agree with `log_grid.txt` for V = 9..13 |
| S.1 | Covering reformulation: deg = S(U) for every half-space set; complements; depth ≤ b at odd V; all sizes from depth to V − depth occur; depth ≤ 2 covered | CONFIRMED | proofs sketched in §2.9 (the "all sizes occur" step needs a generic rotation path; fine) |
| S.2 | `hs.py` finds ALL half-space sets | CONFIRMED | extreme-ray argument proved in §2.10; three-way agreement (hs.py = own enumeration = exact LP over all subsets) on 9 maps incl. trig 9/11 and the V = 9 witness; random functionals ⊆ hs.py (`ref_hs.py`) |
| S.3 | Trig map: depth b, degree D, size-b sets = sparse b-sets, (b+1)-sets of the listed shapes | CONFIRMED (rerun `t1.py`) | counts 30/55/91 equal the number of sparse b-subsets of the cycle |
| S.4 | Exhaustive V = 9, 11: all labelings of all listed configurations covered by h ≤ 2 + P + Q | CONFIRMED (rerun) | `chk.py` on trig, confs_9_3_2 (27), confs_11_3_3 (15), confs_11_4_4 (5): 0 uncovered |
| S.5 | Ablations at V = 11 (8804 / 706 / 0), min #covering sets = 3, controls | CONFIRMED (rerun) | the "negative controls" lines have no script in the bundle (inline, per COMMANDS) |
| S.6 | §4 table, V = 13 without B: 19 families, bound D+1, |deg| 0–3, "all contain {0,1,2,3,8}" | CONFIRMED WITH CORRECTIONS — **no log in the bundle** | my rerun (`uncov.py 13 100 7`): 13 families, all excess 1, |deg| ≤ 3; 12 of 13 contain {0,1,2,3,8}, one does not; all contain some Theorem-B shape. The "what they all contain" column is a greedy hitting-set output, not a universal statement |
| S.7 | §4 table, V = 15 and 17 rows | CONFIRMED (logs present) | "pattern maximum 22 > 21" for {0,1,2,5,6,9,10} is **not in any log or in the survey** (h = 7 > 5); I recomputed it with `pat.best`: 22 (182 s) |
| S.8 | "300 random labelings at V = 13, 15 all covered" | CONFIRMED (rerun) — no log in bundle | `gapdist.py`: excess ≤ 0 for all 300 at both V |
| S.9 | §5 survey tables (B: 137 classes/0 fails; dB = 2: 34 fails; B*: 23 classes; even V: 2 of 183) | CONFIRMED (rerun) | but the survey's range at V = 15 is h ≤ 5, not h ≤ b + 1 = 7 as §5's heading says |
| S.10 | §6 conclusions | CONFIRMED with caveats | they follow from the data as exploratory statements; B* is unproved; "no geometry is needed" is an extrapolation from V ≤ 15 and partially contradicted by Theorem B's own gaps (§3 of CLAIMS-B) |
| N | Novelty | see §4 | nothing found in the literature for Theorem G / B or the shape-wise depth law; the covering reformulation is the standard Tukey-depth / k-set picture, not new as a concept |

No claim was refuted. No step is a GAP. Three items are stated without the log that backs them (S.6, S.7, S.8), all three reproduced by me.

## 2. Details

### 2.1 Theorem G, Step 0
Expanding the four orderings (y,x,z₁,z₂), (x,y,z₁,z₂), (z₂,z₁,x,y), (z₂,z₁,y,x) under (A1) gives y-terms w_y(C), w_y(C^x), w_y(C^{Z∪x}), w_y(C^Z); x-terms symmetric; z₁-terms w₃(C^{0,1}) ×2 and w₃(C^{−2}) ×2; z₂-terms w₋₂(C^{0,1,3}) ×2 and w₋₂(C) ×2. Correct. On real maps I computed all four ordering sums separately and the piece sum; all equal deg C − deg C^(U) (two independent generic u).

### 2.2 Step 1 (fan of y = 0)
Twists in C^(x^a Z^c): ε_{−1} = 1, ε₁ = A, ε₃ = ε₋₂ = Γ. p_j ↦ p_jε_jε_{j+1}, q_j = σ_j ↦ σ_jAε_jε_{j+1}, τ_k ↦ τ_kAε_k — matches Lemma M. Free slots: j = 4..V−4 (count V−7; at V = 7 the list is empty, which is harmless). Slot (2,3): p₂Γ = σ₂AΓ = τ₃AΓ = −τ₂A ⇒ σ₂ = τ₃, A = p₂σ₂, Γ = −τ₂σ₂. Slot (3,4): ⇒ σ₃ = −τ₃, so both need σ₂ = −σ₃. Slot (−3,−2): σ₋₃ = τ₋₂, A = p₋₃σ₋₃, Γ = −τ₋₃σ₋₃, contribution p₋₃Γ = −p₋₃τ₋₃σ₋₃. Total 2(V−7) + (2−e₃) + 1. Brute force over all 2^17 (V=9) and 2^23 (V=11) assignments of (p, σ, τ): max Q_y = 7/6 at V = 9 and 11/10 at V = 11 by e₃ — equal to the bounds.

### 2.3 Step 2 (fan of x = 1)
τ′₃ = [0,1,3,2] = −σ₂ (one transposition) is right and is what couples the two fans. Slot (3,4): σ₃AΓ = ρ₃Γ = τ′₄A = −τ′₃AΓ ⇒ σ₃ = σ₂, A = ρ₃σ₃, Γ = τ′₄σ₃, contribution ρ₃τ′₄σ₃. Slots (−3,−2), (−2,−1): σ₋₃ = τ′₋₂ and σ₋₂ = −τ′₋₂. Brute force confirms the maxima.

### 2.4 Step 3 and the use of Lemma B's tightness
Lemma B's hypothesis X ∩ {y−1,y,y+1} = ∅ holds for both fans when V ≥ 7. The point that needed care: the CLAIMS use not Lemma B's statement but its proof — that the slots are partitioned into (segments with attached one-X-vertex slots) and (block-internal slots), each part bounded in absolute value, so (i) a block slot that never covers lowers the bound by 1 and (ii) equality forces every part to its signed maximum. The partition in the published proof is a genuine partition of all slots, so both uses are legitimate. The block slot (0,1) has p = σ₂, q = σ₃ in both maps because 0 and 1 are negated together (−2 is not in that facet), and τ_k = [2,3,k,4] for k ∈ {0,1} is unchanged in C^(−2) and negated in C^(0,1); this gives exactly (A)/(B). Brute force over the fan-of-3 model (2^16 / 2^22 assignments) confirms: max B₃ = V−5 iff σ₂ = σ₃, else V−6, and every tight assignment has p = q = +1 and τ₁ = −τ₀ at the block slot, with both signs of τ₁ occurring.

### 2.5 Equality case and the windows
With e₃ = e₋₂ = 1 and all four pieces tight, L4–L5′ follow as stated. The ten λ identities: λ₀ = [1,2,3,4] = [2,3,1,4] (3-cycle, even), λ₁ = −[0,2,3,4] = −[2,3,0,4] (even), λ₂ = σ₃, λ₃ = −[0,1,2,4] = [0,1,4,2] = τ′₄, λ₄ = σ₂; λ′₀ = σ₋₂ (pair swap), λ′₁ = −[−3,−1,0,1] = −τ₋₃ (3-cycle), λ′₂ = σ₋₃, λ′₃ = [−3,−2,1,−1] (transposition), λ′₄ = [−3,−2,−1,0] = p₋₃ = −[−3,−2,0,−1]. All verified numerically. The parity step: V−7 free slots of y, even at odd V, so σ₋₄ = −σ₄; (B) gives σ₄ = +1 and (B′) gives σ₋₄ = +1 — contradiction. My own enumeration of the 12 relevant signs under the hypotheses finds exactly two assignments, one with W₁ = (+,+,+,+,+), one with W₂ = (+,+,+,+,+). Note: "totally cyclic" in the corollary only needs all λ_i of one sign; the theorem's stronger "all +" is what the mirror image turns into "all −".

### 2.6 Theorem B, slot bookkeeping
L1: in the map Z^c ∪ R₁ the direction vertex y₂ and the path vertices y₃..y_ℓ are negated, so A = −1 there; (a) slots (both ends in R₁) see p, qA, τ unchanged; (b) slot (y_ℓ, y_ℓ+1) sees pA, q, τ_{s+1}A, τ_s; the values 2τ_{s+1} and −2τ_s alternate as claimed; ⌈m/2⌉ runs of a fold sequence over m slots each sum to ≤ 2. Z-slots exactly as in Theorem Q.

L1′: apex y_{ℓ−1} ∈ K gives A on p and on τ′. (a′) correct. **(b′)**: the slot (y₀, y₁) has ε_{y₀} = 1, ε_{y₁} = A, so p ↦ p·A·1·A = p (CLAIMS: pA), q ↦ qA, τ′_{y₁} ↦ τ′_{y₁}, τ′_{y₀} ↦ τ′_{y₀}A. Covering: p = qA = τ′_{y₁} = −τ′_{y₀}A ⇔ p = τ′_{y₁}, q = −τ′_{y₀}, A = pq (one map, both c), contribution 2τ′_{y₁}. CLAIMS' "p = q = −τ′_s" is wrong as a condition but the value and the fold step ((a′) at y₁ needs τ′_{y₂} = −τ′_{y₁}) are right, so L1′'s bound stands. Brute force over all assignments at (V,ℓ) = (7,3), (8,3), (8,4): my condition matches the slot's actual total in 100 % of cases, CLAIMS' in 75 %.

L2: with ε_aε_d = −1 the covering condition is pε_aε_sε_{s+1} = qε_dε_sε_{s+1} = −τ_{s+1}ε_{s+1} = τ_sε_s, forcing p = −q and contribution −τ_{s+1}ε_{s+1}. I rechecked every slot type (free; right boundary for j ≤ ℓ−2; left boundary for j ≥ 3; right/left inner with net 0 per c; (z−1,z) → τ_{z−1} and (z,z+1) → −τ_{z+1}, each in exactly one (type, c)), all six fold relations, that the first/last non-inner slots are never Z-slots (z ≥ y_ℓ+3, z ≤ y₁−3), and the three independent-set values 2⌈m/2⌉, m, m−1. For j = 2 and j = ℓ−1 the boundary slots are absent and the end slots are free — consistent with inner_j. The sum (n − inner_j) − (k−1) for k ≥ 1 is right. Σ_j inner_j = (ℓ−3)(ℓ−4). Exact maxima (brute force, V = 9, 11; SAT, V ≤ 13) equal the bound in every case.

L3: X = U∖z has k blocks; the ℓ−1 block edges lie on z's path (distance ≥ 3); p = σ^i_{z−1}, q = σ^i_z in both maps; never covers if p ≠ q. Brute force: max B_z = V−3−k−d for every d.

Coupling: loss [1 ∈ E_z] + [ℓ−1 ∈ E_z] + 2(ℓ−1−|E_z|) ≥ 2 — needs ℓ ≥ 3 so that edges 1 and ℓ−1 are distinct (for ℓ = 2 the loss is 1 + 0 + 2d and Theorem Q's argument applies). With my encoder the joint maximum of Q₁ + Q_ℓ + 2ΣB_z is exactly (sum of separate maxima) − 2k in all 14 cases with k ≥ 1, so the coupling argument captures the whole interaction between end fans and far vertices.

### 2.7 Closed form of E
F = 2[2c + 2(n−ℓ+2−2k) + 2k] + Σ_{j=2}^{ℓ−1}(n+1−k−inner_j) + 2k(n+1−k) − 2k
= 4c + (ℓ+2)n + 2kn + 4ℓ − 6 − ℓ² − (ℓ+2)k − 2k².
2h(V−2−h) = 2(ℓ+k)(n+2−ℓ−k) = 2ℓn + 2kn + 4ℓ + 4k − 2ℓ² − 4ℓk − 2k².
E = F − 2h(V−2−h) = 4c − (ℓ−2)n + ℓ² − 6 + (3ℓ−6)k. ✓ With n = 3k + ℓ + 4: E = 4c − 2ℓ + 2 ≤ 0 since 4c ≤ 2ℓ − 2. The table of E and of F − 2h(V−2−h) (which is ≤ E, using the ceiling form at k = 0) for V = 9..19 is in `out/` of my zip; the boundary cases at odd V are E = 3: (11,3,1), (15,5,1), (17,3,3); E = 4: (9,4,0), (13,3,2), (15,4,2).

Rounding: 4S ≤ F ≤ 4⌊q⌋ + 3 ⇒ S ≤ ⌊q⌋ + 3/4 ⇒ S ≤ ⌊q⌋ for integer S, at both parities. At odd V, h and V−2−h have opposite parity so q is an integer and the condition reads E ≤ 3.

### 2.8 Attacks on Theorem B
- Boundary E = 3, (11,3,1): pattern maximum of the four-ordering sum = 40 = 2h(V−2−h) exactly (F = 43); E = 4 cases (9,4,0), (13,3,2): maxima 22 and 58, below 2h(V−2−h) = 24, 60. So at pattern level the four-ordering sum never exceeds the target in V ≤ 13, including the cases the proof does not reach (as §3 of CLAIMS-B says).
- Real maps: 180 random maps (half lifted with U negated) and 36 hill climbs for 9 shapes: identity, L1–L3 with their e/d terms, coupling loss ≥ 2, and |deg| ≤ ⌊q⌋ on lifted maps — no failure. Climbs on general maps reach S = 7..11 against targets 10..15, i.e. the sign bounds are far from tight on real maps, as the authors note.

### 2.9 Covering reformulation (SCOPING §1)
- deg C = S(U) for every half-space set U is (A2). Complement: if ℓ > 0 on U and ℓ ≤ 0 off U, perturb −ℓ on the ≤ 3 linearly independent vectors where ℓ = 0 to get strict signs; so U^c is a half-space set. Hence sizes ≤ b+1 suffice.
- Depth ≤ b at odd V: the 2b vectors off a 3-vector hyperplane split into two open sides, one of size ≤ b; that side is a half-space set. (Depth 0 is possible and gives deg = 0.)
- All sizes from depth to V − depth occur: rotate ℓ to −ℓ along a generic path in R⁴∖0; the strict positive set changes by one vertex at each hyperplane crossing (two simultaneous crossings have codimension 2), so every intermediate size is hit.
- Depth ≤ 2 covered: h = 1 gives |deg| = |w_y| ≤ b (Lemma W); h = 2 is Theorem H2; both ≤ D. And f_b(h) ≤ f_b(b) = f_b(b+1) = D for h ≤ b+1, so every "proved bound f_b(h)" is ≤ D. Correct.

### 2.10 `hs.py` finds all half-space sets
Claim: every half-space set is pos(r) ∪ S with r the normal of a hyperplane through 3 vectors T and S ⊆ T. Proof: K = {ℓ : ℓ(C_u) ≥ 0 on U, ℓ(C_k) ≤ 0 off U} is a pointed polyhedral cone (the C's span R⁴) containing a nonzero ℓ, so it has an extreme ray r; r has at least 3 linearly independent tight constraints and by general position at most 3 vectors lie on any hyperplane, so r vanishes on exactly 3 vectors T and is strict elsewhere with the signs of K; hence U = pos(r) ∪ (U ∩ T). Conversely pos(r) ∪ S is a half-space set by perturbing r on T. `hs.py` enumerates exactly these (both ±r, all 8 subsets), with a harmless hmax filter. Verified against an exact-LP enumeration over all 2^V subsets on 9 maps (`ref_hs.py`).

### 2.11 Scoping data
All logged computations rerun identically (`t1`, `chk` on all four configuration files, 7 ablations, `mincov`, 3 controls, `survey`, `survey2`). The unlogged statements: (i) V = 13 adversarial without B — my rerun gives 13 families (100 restarts), all with excess 1 and |deg| ≤ 3, 12 of 13 containing {0,1,2,3,8}, all containing a block-of-4-plus-far-vertex shape; (ii) the pattern maximum 22 of {0,1,2,5,6,9,10} at V = 15 — recomputed, 22; (iii) 300 random labelings at V = 13, 15 — recomputed, all covered. The even-V survey statement (2 of 183 classes, V = 12 h = 5) is not produced by `survey.py` as shipped (it skips even V); I reproduced it with a three-line variant. Note the survey has h ≤ 5 at V = 15 and h ≤ 6 at V = 13, so "h ≤ b+1" in §5's heading is only right for V ≤ 13.

Do the §6 conclusions follow? (1) Theorem B as the next target: yes, directly from the V = 13 adversarial result and the survey. (2) "No uncovered labeling up to V = 15 with P, Q, B(proved region), B*": yes per `log_uncovBpBs15.txt`, with B* unproved and the search adversarial, not exhaustive, over the trig configuration only (the caveats in §7 say so). (3) V = 17 needs a block–gap-2–block shape: follows from `log_uncovBs17.txt` (which used the survey family B, not the proved region Bp; with Bp the count could be higher — not run). (4) Fine.

## 3. Checks that did not look at what they name / other remarks
- `realchk.py` and `climb*.py` check the piece bounds in absolute value on random maps that are far from equality (max |S| = 3 at V = 9..13), so they test the identity and sign conventions, not the bounds. The hill climbs do reach the bounds (S = ±(4b−6), pieces tight). My climbs behave the same; no real map with S = 4b−5 was found by either side, so Theorem G(b) was exercised only at pattern level (which is where the proof lives — the pattern model is a relaxation of real maps, so this is sound).
- CLAIMS-B §2 "checked symbolically, `reach.py`": not symbolic. CLAIMS-B §4.1 "all 155 L1/L2 bounds attained": true, and my brute force shows the L3 bounds are attained too for every d.
- `log_exhaustive.txt` "NEGATIVE CONTROL" lines: no script in the bundle produces them.
- SCOPING §4, V = 13 first row: no log; §4 "pattern maximum 22": no log; "300 random labelings": no log (all three reproduced here).
- Theorem G, CLAIMS §4 "V ≥ 9: so that the free slots exist" — part (a) does not need them; only (b) does. Suggest stating (a) for odd V ≥ 7.

## 4. Novelty (brief)
A quick search (arXiv/Google) finds nothing on bounds for the topological degree of maps on cyclic polytopes by half-space sets of a given cyclic shape; the only directly related literature is Bihan's "Descartes' rule of signs for the topological degree" (arXiv:2611.34336, merged into arXiv:2610.29808), which supplies the facet-sum formula and the question of the maximal degree, not the depth law or its shape-wise theorems. Theorem G and Theorem B are new as far as I can tell, within the project's own framework (Lemma M / twist cost are the project's tools; Lemma M itself is classical Cramer-rule bookkeeping, as the addendum-9 referee noted). The covering reformulation is the standard Tukey (half-space) depth of the origin with respect to the vector configuration, and "every size from the depth to V − depth occurs" is the usual level/k-set continuity argument; the reformulation is not new as a concept but its use here is just a clean restatement, not a claimed result. This was a short search, not a literature review.

## 5. Files in `referee-code.zip`
- `ref.py` — own exact toolkit (determinants, deg, w_y, slot model, half-space sets, LP test).
- `refG_real.py`, `refG_climb.py`, `refG_misc.py` — Theorem G on real maps, witness check, climbs, identities, V = 7 and even-V probes.
- `refG_model.py` — brute force of every piece of Theorem G in the slot model, V = 9, 11; final sign logic.
- `refG_sat.py` — own SAT encoder; Theorem G at pattern level with/without the window conditions, V = 7..17.
- `refB_model.py` — brute force of L1, L1′, L2, L3 (exact maxima by e/d), and the (b′) condition test.
- `refB_sat.py` — four-ordering sum maxima, piece maxima and coupling loss for all (V,ℓ,k) with V ≤ 13.
- `refB_real.py` — Theorem B on real maps (random + climbs).
- `ref_hs.py` — half-space-set enumeration cross-check.
- `out/` — outputs of all of the above; `rerun/` — my reruns of every bundle log (G, B, scope), plus the three previously unlogged scope computations.
