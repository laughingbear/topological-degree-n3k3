# Batch 61 cold review: P558 (Fable round 3, stick-link bound) and P559 (quick tests)

Referee: independent. All code is my own (`work/lk.py`, `work/lam.py` and the item scripts). Linking numbers reported as exact use `fractions.Fraction`. Each one was computed three ways: the crossing count in 4 projections (identity plus 3 random rational linear maps with det > 0), giving both the A-over sum and the B-over sum; the signed intersection with a fan/cone (exact); and the Klenin–Langowski Gauss integral (float). Total compute was about 60 min on 2 CPUs.

## Headline

**Fable's conjecture H\* is false.** I found an exact, embedded counterexample at (5,9): |lk| = 9, but H\*(5,9) = 8. It does not violate (B), since 45/4 = 11.25. The session's λ test is blind to this kind of violation (E2).

Coordinates are in `work/counterexample_Hstar_5_9.json`; they are rationals with denominator 100.

- A (pentagon): (−14/25, 33/100, 37/100), (−3/20, −27/50, 23/100), (−11/20, 33/100, −1), (−3/50, −3/50, −4/25), (−69/100, −33/100, 43/100)
- B (9-gon): (−1/100, 53/100, −11/10), (−21/100, −23/50, 11/25), (−59/100, 39/100, −29/100), (−7/50, −11/20, −1/25), (−18/25, −1/20, 23/50), (−2/25, 7/25, 11/100), (−19/50, −7/20, −29/50), (9/20, −73/100, 269/100), (−4/5, 0, −31/50)

Checks on this pair:
- Both polygons are simple and they are disjoint (exact segment tests).
- lk = 9 by all 8 projection over-sums, by the fan count and by the Gauss integral (9.0000).
- 4 random perturbations of size 1e-6 also give 9.
- Three independent climbs found such pentagons.

Sampled per-length maxima for these pentagons, from max-plus powers with N ≈ 500:

| k | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| sampled max lk | 2 | 4 | 4 | 6 | 6 | 8 | **9** | 10 | **11** | 12 | **13** |
| H\*(5,k) | 2 | 4 | 4 | 6 | 6 | 8 | 8 | 10 | 10 | 12 | 12 |

So (5,n) = n looks likely for odd n ≥ 9. Only k = 9 was checked exactly; 11 and 13 come from sampled cycles, which are exact for the cycle sums but not re-verified one by one. At (5,7) the climbs reached only 6.

## Verdict table

| Item | Claim | Verdict |
|---|---|---|
| 1a | Fable's (4,4) pair, \|lk\| = 3 | CONFIRMED. Exact −3 for ε = 0 and ε = 1/100. Simple and disjoint at ε = 1/100. Perturbations keep 3. The z-projection cross-check (B1B2 and B3B4 each cross 3 edges of A, all 6 crossings the same sign) is also confirmed. |
| 1b | (6,6) from E_6, \|lk\| = 8 | CONFIRMED. The axis crossings match Fable's numbers. Raw polygons are planar and self-crossing; perturbations of size 1e-4 are embedded and keep 8. |
| 2 | structured_pairs.json: 8, 9, 12, 15 at (6,6), (7,7), (7,8), (8,8) | CONFIRMED. A lies in z = 0 and B in y = 0. All methods agree. Perturbations of size 1e-3 and 1e-5 are embedded, disjoint and keep lk. The raw pairs are not embedded (E11). The values equal H\* at those sizes. |
| 2 | Fit to H\* | Fits at these 4 sizes, and at (4,5), (4,6), (4,7) by sampling. But H\* is **REFUTED** at (5,9) (E1). |
| 3 | Symmetrised-cone identity | CONFIRMED WITH FIXES. Exact on 400 random trials, segment by segment, but only in the ray convention (E4). |
| 3 | Planar A ⇒ P2 certificate | CONFIRMED WITH FIXES. S_p = (w − w(p)/2)·plane matched exactly on 600 points. The norm bound alone gives n⌊m/2⌋/2; P2 also needs the parity step (E5). |
| 3 | m = 4 parallelogram proof | CONFIRMED (proved). The projected diagonals bisect each other, so the image is a parallelogram, a segment crosses ≤ 2 edges, and \|S_u·σ\| ≤ 1. The degenerate planar case falls under P2. The S³ extension works the same way (sketch). |
| 3 | No-full-winding lemma | CONFIRMED (proved). The angle around ℓ passes 0, π, 0, … monotonically, giving a total of nπ, but each edge subtends < π. |
| 3 | Wedge × wedge sup = 3/2 | Value CONFIRMED numerically; proof has a GAP (E8). Two optimisers with 80 starts reach 1.50000, with pair terms (½, ½, ½, 0). Fable's argument only rules out the all-four-½ limit; it does not prove ≤ 3/2. |
| 3 | Star counterexample to "closed A × wedge ≤ m/2" | CONFIRMED WITH FIXES. The integral tends to 3k/2: {5/2} gives 2.998 > 2.5; {7/3}, {8/3}, {9/4} and E_8, E_10 also work. The claim "for m ≥ 5" fails at m = 6, and the regular star fails at m = 10 (E6). |
| 3 | "Local block schemes cannot give 1/4" | GAP. Shown for blocks of length 1 and 2. The zigzag extension handles fixed length ℓ < m − 1 and so suffices for fixed ℓ as m → ∞, but it is not written. "A potential V is unavoidable" is rhetoric (E7). |
| 3 | S³ remarks; "antipodal map adds nothing" | CONFIRMED, but trivial: −c′ is again a short-arc L′-gon, so (B) ⇔ \|lk(c,d)\| ≤ LL′/4 for all such pairs. The 2L/3 lapping count is right. Hemisphere-splitting costs are heuristic, not proved. |
| 3 | "No stability" | UNCHECKED, and unproved. It is listed under "what I can prove" (E9). Near-planar seeds in my climbs never beat H\* at k ≤ 9 for m = 6, 7. |
| 4a | Ratchet: v1 invalid, v2 never beats H\* | CONFIRMED. v1's claims (7,8) 17, (8,8) 19, (6,6) 10, (6,7) 13 are exactly 7, 0, 2, −1, so v1 must not be cited. v2's claims of 8, 12, 15, 8, 9 are exact. |
| 4b | λ(A) formula (fan F_ij plus Karp) | CONFIRMED. F cycle sums equal the exact lk in 200/200 random cycles, and F is antisymmetric. Fan orientation is right; 1- and 2-cycles have mean 0; closed walks are fine. |
| 4b | "H\* sup" comparison values | Values CORRECT (⌊m/2⌋/2 for odd m, m/4 for even m), but the test is structurally weak (E2). |
| 4c | λ ≤ 1.0, 1.43, 1.5, 1.83 | REPRODUCED in substance on the session's own A's, with my own sample: 1.0, 1.4167, 1.5, 1.9. These are sample lower bounds, not "at most" (E3). Per-length maxima for those A's equal H\* exactly for k = 3..10. |
| 4 | Adversarial search at (5,6), (6,6), (6,7), (7,8) | No counterexample to H\* or (B) at these sizes. About 50 climbs over m = 5–8, k ≤ 9–11. Seeds: random, near-planar stars and E_m, crowns, and the session's A's; samples were enriched near A's closest edge pairs ("gaps"). Off-target sizes: (5,9) counterexample to H\* (E1). No (B) violation anywhere. |

## Errors

- **E1 (major): H\* is false.** The exact embedded (5,9) pair above has |lk| = 9 > 8. Consequences:
  - Fable's "H\* … tight up to an additive 1" framing and the prediction table are unsupported beyond the checked sizes.
  - Any write-up must drop H\* as stated. A replacement must allow (5,n) ≥ n for odd n ≥ 9, which is sampled.
  - (B) is not affected.
  - Test for the SAT encoder: (5,9) K9 must come back SAT. An UNSAT there would expose an encoder bug.
- **E2 (major, method): the λ-versus-H\*-sup test cannot see most H\* violations.**
  - For even m, sup_k H\*(m,k)/k = m/4, so λ > H\*-sup means a violation of (B) itself. The test never detects an H\* violation.
  - For odd m ≥ 5, an excess of 1 at odd k stays below ⌊m/2⌋/2 and is invisible.
  - The (5,9) counterexample has λ = 1.0, exactly the H\* sup. So "m = 5 always 1.0" was not evidence for H\*.
  - Fix: compare per length, using max diag(F^{⊗k}) against H\*(m,k), as I did.
- **E3 (minor): λ is reported as "at most".** A sampled λ is a lower bound on λ(A) and depends on the sample. On the same m = 8 polygon I get 1.9 = 19/10, against the session's 1.83; both are below m/4 = 2. For even m, λ only tends to m/4 through long cycles, so values below m/4 say nothing.
- **E4 (minor): the "complementary far cone" is ambiguous.** The identity S_p·σ = ½Σχ and the planar formula w − w(p)/2 hold for S_p = ½(near cone + beyond-ray part), with "seen from p" meaning rays from p (the S² sense). The same holds for the S³ suspension ½(cone_p + cone_{−p}).
  - With the full RP³ complement (behind-p sheet included), the identity holds with projective sight lines instead, and then the planar S_p = w, not w − w(p)/2.
  - The two chains differ by a closed cone, which has zero intersection with closed curves but changes segment norms. The convention must be stated.
- **E5 (minor): the planar certificate as stated gives n⌊m/2⌋/2.** Recovering ⌊m/2⌋⌊n/2⌋ needs one more step: only edges crossing the plane contribute, and there are an even number of them, at most 2⌊n/2⌋. Also, w(p) = w_max + w_min is attainable only because w is 0 at infinity and changes by ±1 across each edge. Both steps are easy, but they should be written.
- **E6 (minor): the star counterexample's range is overstated.** "Exceeds m/2 for m ≥ 5" fails at m = 6: a planar hexagon has winding at most 2, giving 3 = m/2. The regular star also fails at m = 10, where {10/3} gives 4.5 < 5; use E_10, which gives 6.
- **E7 (minor):** "No fixed-block scheme can give 1/4" is shown only for ℓ ≤ 2. The general fixed-ℓ version needs the zigzag argument written out.
- **E8 (minor, gap):** wedge × wedge ≤ 3/2 is not proved; it is only numerically supported, by my runs.
- **E9 (minor):** "No stability" is listed under "What I can prove" with no proof and no example.
- **E10 (info):** The first ratchet's values (17, 19, 10, 13) are artefacts, with exact values 7, 0, 2, −1. Make sure `ratchet3d.pkl` is never quoted.
- **E11 (minor wording):** The structured pairs and Fable's pairs are planar and self-intersecting as stored. "Embedded" holds only after perturbation; I checked that it holds at 1e-3 and 1e-5. The "exact rational coordinates" are the stored floats read exactly.

## Over-claims

- **Fable:**
  - "Conjecture H\* … max |lk| = …" is false (E1).
  - "If H\* is right, (B) is true and tight up to an additive 1" is moot.
  - "No stability" (E9), the m ≥ 5 range (E6) and "a potential V is unavoidable" (E7) are stated more strongly than shown.
  - "This is exactly the P3 certificate behind P2" needs the parity step (E5).
- **Session record:**
  - "Ratchet: nothing above H\*" is true only for the sizes run; H\* fails at (5,9).
  - "λ … at most …" should read "sampled lower bounds" (E3).
  - Reading λ as evidence for H\* is invalid (E2).
  - "Short climbs, weak evidence" is fair for (B). For H\* the evidence was weaker than stated, and it is now refuted.
  - The pending SAT at K = H\*+1 tests a refuted conjecture at its sizes; it remains useful for (5,6), (5,7), (6,6) and (6,7).

## Not checked

- The pending SAT runs.
- The DRAT proofs.
- Exact verification of the sampled (5,11) and (5,13) values.
- The hemisphere-splitting cost estimates in (b).
- A proof of wedge × wedge ≤ 3/2.

## Files

All in `/home/claude/review61/work/`:
- `lk.py`: exact lk and embeddedness checks.
- `lam.py`: fan F, Karp, max-plus powers.
- `item1.py`, `item2.py`: items 1–2.
- `item3a.py`, `item3b.py`, `item3d.py`, `item3c.py`, `wedge2.py`: item 3.
- `ratchk.py`: pkl re-checks.
- `lam_test.py`, `adv.py`, `campA.log`, `campB.log`, `m5K11.log`, `m7K10.log`, `profile.py`: item 4.
- `cand_5_9_*.pkl`, `counterexample_Hstar_5_9.json`, `verify_cand.py`, `clean59.py`: the counterexample.
