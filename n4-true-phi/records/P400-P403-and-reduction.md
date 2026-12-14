# P400–P403 and the "overshoot ≤ 1" reduction (2026-12-11 23:25 – 2026-12-12 07:59 PT, Opus 5.5) — package record

**Status: UNREVIEWED.** These steps have no separate project records; the prereg entries (`prereg11-P398-P405.txt`, P400–P403) are the primary
source, and this file collects them. Code and logs are under `tree/p401`, `tree/p402`, `tree/p403`.

## P400 (search; evidence only; code not shipped)
Adversarial search for high exact game at k = 9, 10, 11 with the batch-14 referee's `search.py` (4 × 1,800 s). k = 9: max exact game +1
(174,654 steps, no +2). k = 10: one game-+1 hit (seed 902), but the process was killed for lack of memory and its coordinates were lost.
k = 11: max −1. (Archive in math-lab `p400/p400_code_logs.tar.xz`; not in this package.)

## P401 (search with immediate saving; shipped: `p401/`)
`search401.py` = P400's search with hits appended at once to `OUT.json.hits.jsonl`, a 300 s checkpoint and a cache cap. Four runs overnight
(no restarts): s911, s912 (k = 10), s913 (k = 11, 14,400 s), s914 (k = 11, seeded from the k = 10 hits). Each saved one state with exact
game 1 (reviewed game_dp on exact signs, `verify401.py` → `p401/out/verify401.log`); parity LP (float) k² + 1. No game ≥ 2 in about 7.5 M
steps in total. (Batch-15 note: P404 later built game-2 and game-3 paths by construction; undirected search never found them.)

## P402 (descriptive; shipped: `p402/`)
`wind402.py` on the four P401 paths, the P398 k = 6 kill and the batch-14 k = 9 cert 0: U = number of crossing pairs, winding w = −Σι,
U − k², game, parity LP. |w| ≤ k on all (|w| ≤ 2); U − k² odd on all six (log `p402/out/wind402.log`).

## The reduction (reading check at 07:55, sources confirmed in P403 at 07:57)
**Claim.** Let V = 2k + 3 be odd and C a generic map on C(V,4). If x_v ≤ k² + 1 at some vertex v, then deg(C) ≤ D(V) = k(k+1)/2 (and
|deg| by the mirror map).
*Proof.* (1) 2·deg = x_v + w_v at every vertex: Addendum 28, Lemma 28.7 (reviewed, Add-28 batch 3). (2) |w_v| ≤ ⌈(V−4)/2⌉ = k: Addendum 28,
Lemma 28.8 (= Lemma W), batch 3. (3) So 2·deg ≤ k² + k + 1; 2·deg and k² + k are even, so 2·deg ≤ k² + k. ∎ Sharp on Theorem C maps
(x_v = k², w_v = k). Corollary 28.10(a)–(b) of Addendum 28 is the k² version.
**Chain used to apply it:** x_v ≤ Φ_true(path at v) (2D model / Gale dictionary, reviewed in batches 4–5) ≤ Φ_P (LP relaxation) ≤ k² + game
(Proposition R, batch 10). At 07:55 this made "game ≤ 1" the target. **P404 has since refuted game ≤ 1 and Φ_P ≤ k² + 1 (record 3); the
reduction itself is still claimed, now with the hypothesis Φ_true ≤ k² + 1.**

## P403 (exact certificates; shipped: `p403/`)
(a) The four P401 paths, coordinates as exact binary Fractions of the stored floats (`p403/out/p401_certs.json`, made by
`cert403.py lpin`): the referee's `lp_cert.py` gives an exact feasible η with objective 101, 101, 122, 122 = k² + 1
(`p403/out/lpcert403_p401.log`). With Proposition R and exact game 1 this gives Φ_P = k² + 1 exactly.
(b) The k = 6 kill: `cert403.py gordan` finds an exact Gordan certificate (support 11 crossing pairs, λ > 0 rational, Σλ = 1,
Σ λ_p ι_p α_p = 0 in ℚ^N) that the all-ι sign pattern is unrealisable. X(h) has U = 37 terms ±1, so it is odd, and X(h) = U is impossible:
Φ_true ≤ 35 < 36 = k² (`p403/out/gordan403_k6.log`). A first run printed U as Σι by a label slip (fixed and rerun; certificate unchanged).
