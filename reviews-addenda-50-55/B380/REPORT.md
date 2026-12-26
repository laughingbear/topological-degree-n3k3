# B380 on P860 v2
- **(a), (c), (d), (e), (f): CORRECT.** (e) needs uniform directions.
- **(b) CORRECT AFTER REPAIR.** The 8 choices, 2·H_D and 4·H_D hold. D < 5 is not covered: add "N_D grows with D, so N_D ≤ N_5".
- **Fact A: accepted for complete fans.** Add the proof: around each face s the tetrahedra fill all directions modulo s, so exactly one T ⊇ s has c > 0 at all corners outside s. Hence f_(j−1) = Σ_k n_k·C(4−k, j−k), which defines the h-numbers.
- **(g) CORRECT AFTER REPAIR.** u, threshold order, gap bounds, W/2 and constants hold, except the last: 0.32/0.055 = 5.82 > 5.8; write 5.9. a0 = 0 or P ≡ 0 is harmless (that r is 0; impossible for a real cone).
- **(h) CORRECT AFTER REPAIR.** The page has no sketch. Proof: the dual shape is simple, so two consecutive edges of the walk span a 2-face G. The walk's plane meets the dual shape only in G, so the walk is G's boundary, the ring of one edge.
- **(i) Item 1: WRONG as worded.** "A fifth of all directions" comes from the special spread. Uniform directions give 0.5%, 2.3%, 1.3% (m = 4, 6, 8). Correct section 0 item 3 and ledger line (3) too. "Only visible effect" is too strong: mean stay and T_8/F also differ.
- **Item 2: CORRECT AFTER REPAIR.** "Every line has a top" and m ≤ V − 2 + R_h are only tested on P822 (m ≤ 12, sampled directions), not proved. The natural rule was taken from mixed, not uniform, directions, so it is not Lemma A's rule.
- **Item 3: CORRECT AFTER REPAIR.** "0.85 to 0.9" holds only for m ≥ 8; m = 4, 6 give 2.00, 1.24.
- **Section 5: follows**, with these limits. Section 0's "ρ ≤ 0.62·μ" is a search result, not a bound.

**Part 2 (exact; 400 directions of each kind)**
| shape | T_8 | N_8 | H_8 | beta | cycles uniform | cycles spread |
|---|---|---|---|---|---|---|
| m=4 | 78 | 39 | 0 | 36 | 2 | 29 |
| m=6 | 105 | 77 | 8 | 70 | 9 | 39 |
| m=8 | 124 | 126 | 18 | 112 | 5 | 60 |
| V=24 | 47 | 84 | 36 | 195 | 0 | – |

All agree with the page. No failure of Fact A, up/down disagreement, the inequalities, or Lemma 2 (first-pair, random, natural rules).

Lemma A (i): largest gap 0.0012 (8 sets, 10^6 directions). 2,228 climbs: best 0.6095 on fresh directions. The regular position gives 0.6164, but is only a limit of real cones (dependent directions).

**Not checked:** L13, L19, (NB) equivalence, P822's theorem, P665; rows m = 10, 12, V ≥ 30; shortest walks, mean stay.
