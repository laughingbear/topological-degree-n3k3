# CLAIMS for cold review: Theorem B, one block of any length plus far vertices (2026-12-01, 15:35–17:00 PT, Opus)

**Status: hand proof plus computer checks of every lemma, from one session. NOT cold-reviewed, NOT published.**
Theorem Q (addendum 9) is the case ℓ = 2. Code and logs: folder `thmB/` of the review bundle (`COMMANDS.txt` gives the
command for each log).

In one sentence: **for a block of ℓ ≥ 3 consecutive vertices plus k isolated vertices far from it, Theorem Q's four
orderings give |S(U)| ≤ h(V−2−h)/2 whenever 4⌈(ℓ−2)/2⌉ + 3k(ℓ−2) + ℓ² − (ℓ−2)(V−4) − 6 ≤ 3 (in particular whenever
V ≥ 3k + ℓ + 8). At odd V this is the depth law for half-space sets of that shape.**

## 0. Setting (published addenda 7–9; what may be assumed)
Same as the Theorem G claims file §0: C(V,4), maps, [a,b,c,d] := sign det(C_a, C_b, C_c, C_d), s{i,i+1,j,j+1} =
[i,i+1,j,j+1], deg, w_y, C^(N), S(U) := deg C − deg C^(U), (A1), (A2), the fan of y (apex y−1, direction −C_{y+1}),
its slots (j, j+1), j = y+2, …, y−3, on the path y+2, …, y−2. **Lemma M** with its twist rules:
in C^(N), y ∉ N, ε_k = −1 for k ∈ N, +1 otherwise,
 p_s ↦ p_s ε_{y−1} ε_s ε_{s+1}, q_s ↦ q_s ε_{y+1} ε_s ε_{s+1}, τ_k ↦ τ_k ε_{y−1} ε_{y+1} ε_k,
and slot s covers iff p = q = τ_{s+1} = −τ_s (twisted values), contributing the twisted p. **Lemma B** and its proof
structure (segments contribute at most their length; each slot with both vertices in X contributes at most 1, as it
never covers in both maps). n := V − 4, the number of slots of every fan.

**The shape.** K = (y_1, …, y_ℓ) with y_{i+1} = y_i + 1, **ℓ ≥ 3**. Z = {z_1, …, z_k}, k ≥ 0, pairwise non-adjacent, each
in {y_ℓ+3, …, y_1−3} (cyclic distance ≥ 3 from K). U := K ∪ Z, h := ℓ + k. Write y_0 := y_1 − 1 and y_{ℓ+1} := y_ℓ + 1
(both outside U). For a block edge (y_i, y_{i+1}), i = 1..ℓ−1: **σ^i_s := s{y_i, y_{i+1}, s, s+1}**.
L_j := {y_1, …, y_{j−1}}, R_j := {y_{j+1}, …, y_ℓ}. c := ⌈(ℓ−2)/2⌉. inner_j := (ℓ−j−2)⁺ + (j−3)⁺.
**Fold sequence:** a sequence of slot values in which any two consecutive nonzero values have opposite signs.

## 1. Statements
**Theorem B.** Let **E := 4c + 3k(ℓ−2) + ℓ² − (ℓ−2)n − 6**. If 4⌊h(V−2−h)/2⌋ ≥ 2h(V−2−h) − 3 + E (at odd V this
reads **E ≤ 3**), then for every map **|S(U)| ≤ h(V−2−h)/2**.
Sufficient: **V ≥ 3k + ℓ + 8** (because (ℓ−2)(ℓ+4) ≥ ℓ² − 9 + 4c, as 4c ≤ 2ℓ − 2).
**Corollary B.** V odd, E ≤ 3: if a half-space set of C has this shape, then |deg C| ≤ f_b(h), the depth law.

Precisely, the proof gives **4S ≤ 4n + 4c + 8 − 4ℓ − 4k + Σ_{j=2}^{ℓ−1} I_j + 2k(n+1−k) − 2k =: F**, where
I_j = n + 1 − k − inner_j if k ≥ 1, and I_j = 2⌈(n − inner_j)/2⌉ if k = 0. E is F − 2h(V−2−h) with I_j replaced by
n + 1 − k − inner_j (an upper bound also for k = 0); Σ_j inner_j = (ℓ−3)(ℓ−4).

## 2. Proof
**Step 0 (identity).** Apply (A1) to (K↑, Z), (K↓, Z) and their reverses, where K↑ = (y_1, …, y_ℓ), K↓ = (y_ℓ, …, y_1) and Z
is in the order z_1, …, z_k. The predecessors of y_j are L_j, R_j, Z ∪ R_j and Z ∪ L_j. The predecessors of z_i are
K ∪ {z_1..z_{i−1}} (twice) and {z_{i+1}..z_k} (twice). So
 **4S = Σ_j Q_j + 2 Σ_z B_z**, Q_j := Σ_{c∈{0,1}} [w_{y_j}(C^(Z^c ∪ L_j)) + w_{y_j}(C^(Z^c ∪ R_j))],
 B_{z_i} := w_{z_i}(M) + w_{z_i}(M^(U∖z_i)), M := C^(z_{i+1}..z_k).

**L1 (end vertex y_1).** Q_1 ≤ 2c + 2(n − ℓ + 2 − 2k) + 2k − e_1, with e_1 := #{z : σ^1_{z−1} = σ^1_z}.
The fan of y_1 has apex y_0 ∉ U and direction −C_{y_2}. Its p_s = s{y_0, y_1, s, s+1}, q_s = σ^1_s, and
τ_k = [y_0, y_1, k, y_2]. Its path is y_3, …, y_ℓ, y_ℓ+1, …, y_1−2. The two maps per c are N = Z^c (A = +1) and
N = Z^c ∪ R_1 (A = −1); in the second, y_2 (the direction vertex) and y_3..y_ℓ (path vertices) are negated. Put
Γ := (−1)^c. Slots:
- (a) s = y_i, 3 ≤ i ≤ ℓ−1 (both ends in R_1): p ↦ p, q ↦ qA, τ_{s+1}, τ_s unchanged. It covers iff
  p = qA = τ_{s+1} = −τ_s, for the one A = pq and both c, so it contributes **2τ_{s+1}·[p = τ_{s+1} = −τ_s]**.
- (b) s = y_ℓ: p ↦ pA, q ↦ q, τ_{s+1} ↦ τ_{s+1}A, τ_s unchanged. It covers iff pA = q = τ_{s+1}A = −τ_s, so it
  contributes **−2τ_s·[q = −τ_s, p = τ_{s+1}]**.
  Consecutive covering slots among (a), (b) have opposite values: (a) at s gives 2τ_{s+1}; the next slot (a) gives
  2τ_{s+2} = −2τ_{s+1}, and (b) at s+1 gives −2τ_{s+1}. So these ℓ − 2 slots form a fold sequence with values in
  {0, ±2}: their sum is ≤ 2⌈(ℓ−2)/2⌉ = 2c (maximal runs sum to 0 or ±2, and there are ≤ ⌈m/2⌉ runs among m slots).
- (c) Free slots (no vertex in U): they cover iff p = qA = τ_{s+1}A = −τ_sA, for at most one A and then both c: ≤ 2 each.
  There are n − (ℓ−2) − 2k of them.
- (d) At each z, both slots are on the path (z−1 ≥ y_ℓ+2 and z+1 ≤ y_1−2), exactly as in Theorem Q.
  - (z−1, z): pΓ = σ^1_{z−1}AΓ = τ_zAΓ = −τ_{z−1}A. This needs σ^1_{z−1} = τ_z and fixes (A, Γ): ≤ 1.
  - (z, z+1): pΓ = σ^1_zAΓ = τ_{z+1}A = −τ_zAΓ. This needs σ^1_z = −τ_z: ≤ 1.
  - Both slots covering needs σ^1_{z−1} = −σ^1_z, so together they contribute ≤ 2 − [σ^1_{z−1} = σ^1_z].
Adding up gives L1. ∎

**L1′ (end vertex y_ℓ).** Q_ℓ ≤ 2c + 2(n − ℓ + 2 − 2k) + 2k − e_ℓ, with e_ℓ := #{z : σ^{ℓ−1}_{z−1} = σ^{ℓ−1}_z}.
This fan is not the mirror image of y_1's. Its apex is y_{ℓ−1} ∈ K and its direction is −C_{y_ℓ+1} with y_ℓ+1 ∉ U.
p_s = σ^{ℓ−1}_s, q_s = ρ_s := s{y_ℓ, y_ℓ+1, s, s+1} and τ′_k = [y_{ℓ−1}, y_ℓ, k, y_ℓ+1]. Its path is y_ℓ+2, …, y_1−1,
y_1, …, y_{ℓ−2}. The maps are N = Z^c ∪ L_ℓ (A = −1: the apex and y_1..y_{ℓ−2} negated) and N = Z^c (A = +1). Twists:
p ↦ pAε_sε_{s+1}, q ↦ qε_sε_{s+1}, τ′_k ↦ τ′_kAε_k.
- (a′) s = y_i, 1 ≤ i ≤ ℓ−3: covers iff pA = q = τ′_{s+1} = −τ′_s; contributes **2τ′_{s+1}·[q = τ′_{s+1} = −τ′_s]**.
- (b′) s = y_1−1 = y_0: covers iff pA = qA = τ′_{s+1} = −τ′_sA, i.e. p = q = −τ′_s; contributes **2τ′_{s+1}**.
  (b′) at y_0 gives 2τ′_{y_1}; the next slot (a′) at y_1 needs τ′_{y_1} = −τ′_{y_2} and gives 2τ′_{y_2}. Consecutive
  (a′) slots alternate likewise. So these ℓ − 2 slots form a fold sequence: ≤ 2c.
- (c′) Free slots: ≤ 2 each.
- (d′) (z−1, z) needs σ^{ℓ−1}_{z−1} = τ′_z; (z, z+1) needs σ^{ℓ−1}_z = −τ′_z. Each is ≤ 1, together ≤ 2 − e.
Adding up gives L1′. ∎

**L2 (interior vertex y_j, 2 ≤ j ≤ ℓ−1).** Q_j ≤ n + 1 − k − inner_j if k ≥ 1; Q_j ≤ 2⌈(n − inner_j)/2⌉ if k = 0.
The apex is y_{j−1} and the direction is −C_{y_{j+1}}; both are in K. p_s = σ^{j−1}_s, q_s = σ^j_s,
τ_k = [y_{j−1}, y_j, k, y_{j+1}]. The path is y_{j+2}, …, y_ℓ, y_ℓ+1, …, y_1−1, y_1, …, y_{j−2}.
- L-type maps (N = Z^c ∪ L_j): ε_apex = −1, ε_dir = +1, y_1..y_{j−2} negated.
- R-type maps (N = Z^c ∪ R_j): ε_apex = +1, ε_dir = −1, y_{j+2}..y_ℓ negated.
In both, ε_apex·ε_dir = −1, so the covering condition reads
 p ε_a ε_s ε_{s+1} = q ε_d ε_s ε_{s+1} = −τ_{s+1} ε_{s+1} = τ_s ε_s.
It forces **p_s = −q_s (σ^{j−1}_s = −σ^j_s)**, and the contribution is −τ_{s+1}ε_{s+1}. Slot by slot:
- free: covers (one type, both c) iff p = −q and τ_s = −τ_{s+1}; total **−2τ_{s+1}**.
- right boundary (y_ℓ, y_ℓ+1), j ≤ ℓ−2: both types need p = τ_{s+1}; L needs τ_s = −τ_{s+1}, R needs τ_s = τ_{s+1}; total
  **−2τ_{s+1}**.
- left boundary (y_0, y_1), j ≥ 3: both types need p = τ_s; exactly one covers; total **2τ_s**.
- right inner (both ends in {y_{j+2}..y_ℓ}) and left inner (both in {y_1..y_{j−2}}): L and R cover under the same
  conditions with opposite contributions: **net 0**.
- Z slots: (z−1, z) covers in exactly one (type, c) iff p = −q, contributing **τ_{z−1}**; (z, z+1) likewise
  contributes **−τ_{z+1}**.
Consecutive covering non-inner slots have opposite values, except across the two slots of the same z:
- free→free: −2τ_{s+1}, then −2τ_{s+2} = 2τ_{s+1}.
- right boundary→free: the same.
- free→(z−1, z): −2τ_{z−1}, then τ_{z−1}.
- (z, z+1)→free: −τ_{z+1}, then 2τ_{z+1}.
- free→left boundary: −2τ_{y_0}, then 2τ_{y_0}.
- (z, z+1)→(z′−1, z′) for z′ = z + 2: −τ_{z+1}, then τ_{z+1}.
Cut the non-inner slots (n − inner_j of them) between (z−1, z) and (z, z+1) for every z. This gives k + 1 segments.
Within a segment every run of covering slots has |sum| ≤ its largest weight: weight-1 slots occur only at segment
ends, so a run alternates over weights 2, …, 2 with possibly a 1 at an end. Hence a segment contributes at most the
maximum weight of an independent set of its slots:
- 2⌈m/2⌉ for weights [2, …, 2];
- m for [2, …, 2, 1] or [1, 2, …, 2];
- m − 1 for [1, 2, …, 2, 1] (also for [1, 1]).
The first segment starts with a free or boundary slot: z ≥ y_ℓ+3, so the first path slot is not a Z slot. Summing
gives (n − inner_j) − (k − 1) for k ≥ 1, and 2⌈(n − inner_j)/2⌉ for k = 0. ∎

**L3 (far vertex z).** B_z ≤ V − 3 − k − d_z, with d_z := #{i : σ^i_{z−1} ≠ σ^i_z}.
X := U ∖ z avoids {z−1, z, z+1} and has k blocks: K and the other k − 1 vertices of Z. Lemma B gives ≤ V − 3 − k, and
its only slots with both vertices in X are the ℓ − 1 block edges (y_i, y_{i+1}), all on z's path (distance ≥ 3).
In both maps of B_z, y_i and y_{i+1} are negated together or not at all, so for that slot p = s{z−1, z, y_i, y_{i+1}} = σ^i_{z−1}
and q = σ^i_z. By Lemma M it covers in neither map if they differ. ∎

**Coupling at each z.** Let E_z be the set of block edges i with σ^i_{z−1} = σ^i_z. Relative to the bounds without the
e's and d's, the loss in 4S at z is [1 ∈ E_z] (Q_1) + [ℓ−1 ∈ E_z] (Q_ℓ) + 2·(ℓ − 1 − |E_z|) (2B_z). This is ≥ 2:
- if E_z contains all edges, the first two terms give 2;
- otherwise the last term is ≥ 2.
(For ℓ = 2 this is Theorem Q's "4S loses 2 per z".)

**Conclusion.** 4S ≤ 2[2c + 2(n−ℓ+2−2k) + 2k] + Σ_{j=2}^{ℓ−1} I_j + 2k(n+1−k) − 2k = F. Under the hypothesis
F ≤ 4⌊h(V−2−h)/2⌋ + 3, so S ≤ ⌊h(V−2−h)/2⌋. The lower bound is the mirror image, which changes all signs and keeps
every condition. The closed form of E is F − 2h(V−2−h) with I_j = n + 1 − k − inner_j (checked symbolically,
`reach.py`). ∎
Parity of V is not used. The corollary uses (A2) at odd V, where h(V−2−h)/2 = f_b(h) is an integer.

## 3. Reach and what is NOT proved
- Cases at odd V with h ≤ b + 1 (`reach.py`; the counts include ℓ = 2, which is Theorem Q): unproved are 1 of 4 at
  V = 9, 2 of 8 at V = 11, 3 of 13 at V = 13 and 5 of 19 at V = 15. The unproved ones have h near b with k ≥ 1, or are long pure blocks at V ≤ 9:
  V = 9: (ℓ,k) = (4,0); V = 11: (4,1), (5,0); V = 13: (3,2), (4,2), (5,1); V = 15: (3,3), (4,2), (4,3), (5,2), (6,1).
  For those the four-ordering sum still works at pattern level (`log_grid.txt`), but needs the coupling between
  consecutive block vertices that this proof does not use. For the pure block of length 3, the solver shows the joint
  maximum of Q_1 + Q_2 + Q_3 is 4n, against 5n + 1 for the separate maxima.
- Which cases the covering route needs is in the scoping record. The V = 13 gap shape (block of 4 plus one far
  vertex, (ℓ,k) = (4,1)) is proved here.

## 4. Checks (all logs in the bundle)
1. **Each lemma at pattern level** (`lemB.py`, `log_lemB.txt`): V = 9, 11, 13, all ℓ = 3..5 and k ≤ 2 with
   h ≤ b + 1, two random admissible placements of Z each. L1 and L1′ are checked for every subset of Z with σ-equality
   imposed, L2 for every interior j, L3 for every equality pattern of the block edges. **307 checks, 0 violations; all
   155 L1/L2 bounds are attained (SAT at the bound).** V = 15 (`log_lemB15.txt`): 276 more checks, 0 violations, all
   108 L1/L2 bounds attained.
2. **The four-ordering sum** (`grid.py`, `log_grid.txt`): its pattern maximum is ≤ the target on the whole grid (V ≤ 13
   complete, V = 15 partial). This includes the cases Theorem B does not prove.
3. **Real maps, exact** (`realB.py`): 320 random maps (half of them lifted point configurations), 8 shapes, V = 9..13.
   The identity of Step 0 and L1, L1′, L2, L3 hold, in absolute value, with no failure. Random maps are far from
   equality, so this mainly tests the identity and the sign conventions.
